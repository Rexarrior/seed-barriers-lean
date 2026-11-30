import GTAll.PhysicalHaltFromPast
namespace GTAll.ClockQueue
open MeasureTheory Finset Set GTAll.Clocks

/-- Sum of the individual physical stage rates on their left-open,
right-closed service intervals. After the last actual pairing the sum is zero. -/
noncomputable def serviceRateBands {E : Type*} (w : E → ℝ) (x : ℝ) :
    ℝ → ℝ → List (E × E) → ℝ
  | _,_,[] => 0
  | start,b,e::tail => (if start<x ∧ x≤w e.2 then b else 0)+
      serviceRateBands w x (w e.2) (b-2) tail

private theorem finish_above_start {E : Type*} (w : E → ℝ) (p : List (E × E)) (u : ℝ)
    (future : ∀ e∈p,u≤w e.2) : u≤finish w u p := by
  induction p generalizing u with
  | nil => rfl
  | cons e p ih =>
    cases p with
    | nil => exact future e List.mem_cons_self
    | cons a more =>
      have last (v : ℝ) (l : List (E × E)) : finish w v (a::l)=finish w u (a::l) := rfl
      change u≤finish w (w e.2) (a::more)
      rw [last]
      exact ih u (fun q h => future q (List.mem_cons_of_mem _ h))

theorem physical_stage_rate_indicator {E : Type*} (w : E → ℝ) (p : List (E × E))
    (start b x : ℝ) (future : ∀ e∈p,start≤w e.2)
    (order : p.Pairwise (fun a c => w a.2≤w c.2)) :
    serviceRateBands w x start b p=
      if start<x ∧ x≤finish w start p then b-2*ringsBefore w p x else 0 := by
  induction p generalizing start b with
  | nil => simp [serviceRateBands,finish,ringsBefore,show ¬(start<x ∧ x≤start) from fun h => (not_le_of_gt h.1) h.2]
  | cons e p ih =>
    have first := future e List.mem_cons_self
    obtain ⟨next,rest⟩ := List.pairwise_cons.mp order
    have last := finish_above_start w p (w e.2) next
    have tail := ih (w e.2) (b-2) next rest
    change (if start<x ∧ x≤w e.2 then b else 0)+serviceRateBands w x (w e.2) (b-2) p=
      if start<x ∧ x≤finish w (w e.2) p then b-2*ringsBefore w (e::p) x else 0
    rw [tail]
    by_cases late : w e.2<x
    · have began := first.trans_lt late
      by_cases ended : x≤finish w (w e.2) p <;>
        simp [late,began,ended,not_le_of_gt late,ringsBefore]
      all_goals ring
    · have xt := le_of_not_gt late
      have zero : ringsBefore w p x=0 := by
        have filt : p.filter (fun a => decide (w a.2<x))=[] :=
          List.filter_eq_nil_iff.mpr (fun a ins => by simp [not_lt_of_ge (xt.trans (next a ins))])
        simp [ringsBefore,filt]
      have cnt : ringsBefore w (e::p) x=0 := by simpa [ringsBefore,late] using zero
      simp [late,xt,xt.trans last,cnt]

theorem original_stopped_rate_bands {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k) :
    ∀ᵐ w ∂clockProduct n,∀ x : ℝ,
      let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))
      serviceRateBands w x 0 ((n:ℝ)-1) p=
        if 0<x ∧ x≤haltTime owner R seed k w then (n:ℝ)-1-2*ringsBefore w p x else 0 := by
  filter_upwards [stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n] with w run pos inj
  obtain ⟨τ,c,d,p,path,_,same,_⟩ := run
  have ord := strictly_ordered_rings owner R seed w pos inj path ClockTrace.start
  intro x
  dsimp only [haltTime]
  rw [←same]
  exact physical_stage_rate_indicator w p 0 _ x (fun e _ => (pos e.2).le) (ord.imp (fun h => h.le))
end GTAll.ClockQueue
