import GTAll.RaceTrace
import GTAll.StoppedIntegral
import GTAll.StoppingBounds
import GTAll.ClockBootstrap

namespace GTAll.ClockQueue

open MeasureTheory GTAll.Clocks Finset Set

theorem left_count_le_right {E : Type*} (time : E → ℝ) (p : List (E × E)) (s : ℝ) :
    ringsBefore time p s≤ringsBy time p s := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    by_cases h : time e.2<s
    · simpa [ringsBefore,ringsBy,h,h.le] using ih
    · by_cases eq : time e.2≤s
      · simpa [ringsBefore,ringsBy,h,eq] using Nat.le_succ_of_le ih
      · simpa [ringsBefore,ringsBy,h,eq] using ih

theorem left_weight_integrable {E : Type*} (time : E → ℝ) (p : List (E × E)) (b t : ℝ)
    (f : ℝ → ℝ) (cf : Continuous f) :
    IntervalIntegrable (fun s => f s*(b-2*ringsBefore time p s)) volume 0 t := by
  induction p with
  | nil => simpa [ringsBefore] using (cf.mul continuous_const).intervalIntegrable 0 t
  | cons a p ih =>
    have eq (s : ℝ) : f s*(b-2*ringsBefore time (a::p) s)=
        f s*(b-2*ringsBefore time p s)-2*(Ioi (time a.2)).indicator f s := by
      by_cases h : time a.2<s <;> simp [ringsBefore,Set.indicator_apply,h]
      ring
    simp_rw [eq]
    exact ih.sub ((intervalIntegrable_iff.mpr ((cf.intervalIntegrable 0 t).def'.indicator measurableSet_Ioi)).const_mul 2)

/-- On the actual stopped greedy trajectory, the signed terminal W participates
    in the exact integrating-factor identity. The bracket uses the positive
    left-limit intensities on the open integration interval. -/
theorem physical_integral_bounds {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [Nonempty (Fin n)]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k) (incident : ∃ e,owner e∈seed) :
    ∀ᵐ time ∂clockProduct n,
      let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort time))
      let τ := haltTime owner R seed k time
      let W := fun s => (n:ℝ)-1-2*ringsBefore time p s
      ∀ r≥0, let u := min r τ
        Real.exp (2*u)*((n:ℝ)-1-2*ringsBy time p u)-((n:ℝ)-1)=
          (∫ s in (0:ℝ)..u,2*Real.exp (2*s)*W s)-2*jumpWeight time u p ∧
        (∫ s in (0:ℝ)..u,(2*Real.exp (2*s))^2*W s)≤4*Real.exp (4*r)*n*r := by
  filter_upwards [physical_queue owner R seed k even incident,clocks_positive n] with time path pos
  obtain ⟨_,tau,live,_,_⟩ := path
  dsimp only
  intro r hr
  let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort time))
  let τ := haltTime owner R seed k time
  let u := min r τ
  have u0 : 0≤u := le_min hr tau.le
  refine ⟨stopped_integration_by_parts time _ p (fun e _ => (pos e.2).le) u0,?_⟩
  apply (stopped_bracket_bound (fun s => (n:ℝ)-1-2*ringsBefore time p s) u0 (min_le_left _ _) (Nat.cast_nonneg n) ?_
    (left_weight_integrable time p _ u (fun s => (2*Real.exp (2*s))^2) (by fun_prop))).2
  intro s hs
  have queue := live s hs.1.le (hs.2.trans_le (min_le_right _ _))
  have cnt := left_count_le_right time p s
  have non : 0≤(n:ℤ)-1-2*(ringsBefore time p s:ℤ) := by
    change 0≤(n:ℤ)-1-2*(ringsBy time p s:ℤ)-(inactive owner R seed (expiredSet time s):ℤ) at queue
    omega
  have nb : 1+2*ringsBefore time p s≤n := by omega
  have rb : (1:ℝ)+2*(ringsBefore time p s:ℝ)≤n := by exact_mod_cast nb
  change (n:ℝ)-1-2*(ringsBefore time p s:ℝ)∈Icc 0 (n:ℝ)
  exact ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) (ringsBefore time p s)]⟩

end GTAll.ClockQueue
