import GTAll.PhysicalStoppedObservedPrefix
namespace GTAll.ClockQueue
open GTAll.Clocks GTAll.Pairing MeasureTheory Finset Set
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- Stop test after consuming precisely the visible marks, from initial
remaining and already-hit sets. No future clock value enters the test. -/
def haltAfterMarks (owner : E → V) (R : V → ℕ) (seed : Finset V) :
    Finset E → Finset E → List (E × E) → Prop
  | s,b,[] => ∀ e∈s,owner e∉active owner R seed b
  | s,b,(a,v)::tail => haltAfterMarks owner R seed ((s.erase a).erase v) (insert v b) tail

theorem journey_halt_decided_by_past (owner : E → V) (R : V → ℕ) (seed : Finset V)
    (w : E → ℝ) (positive : ∀ e,0<w e) (distinct : Function.Injective w)
    {u s b τ c d p} (path : Journey owner R seed w u s b τ c d p)
    (tr : ClockTrace owner R seed w u s b) (t : ℝ) (ut : u≤t) :
    τ≤t ↔ haltAfterMarks owner R seed s b (p.takeWhile (fun e => decide (w e.2≤t))) := by
  induction path generalizing t with
  | stop done => exact ⟨fun _ => done,fun _ => ut⟩
  | @ring u s b a v τ c d ps ha act hv fst tail ih =>
    have next := ClockTrace.ring tr ha act hv fst
    by_cases already : w v≤t
    · simpa only [List.takeWhile_cons,decide_eq_true_eq,if_pos already,haltAfterMarks] using ih next t already
    · have late : ¬τ≤t := fun h => already ((journey_times owner R seed w positive distinct tail next).1.trans h)
      simp only [List.takeWhile_cons,decide_eq_true_eq,if_neg already,haltAfterMarks]
      exact iff_of_false late (fun h => h a ha act)

theorem physical_halt_decided_by_marked_prefix {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V)
    (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k) :
    ∀ᵐ w ∂clockProduct n,∀ t≥(0:ℝ),
      let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))
      haltTime owner R seed k w≤t ↔ haltAfterMarks owner R seed univ ∅
        (p.takeWhile (fun e => decide (w e.2≤t))) := by
  filter_upwards [stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n] with w run pos inj
  obtain ⟨τ,c,d,p,path,_,same,_⟩ := run
  intro t ht
  have obs := journey_halt_decided_by_past owner R seed w pos inj path ClockTrace.start t ht
  have finish := journey_finish path
  simpa only [haltTime,←same,finish] using obs
end GTAll.ClockQueue
