import GTAll.PhysicalIntegratedServiceBands
namespace GTAll.ClockQueue
open MeasureTheory Set intervalIntegral Finset GTAll.Clocks
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- Compute the entire predictable exposure at time t using only the oriented
pairs and the reported interarrival times. The unfinished interval is charged
exactly when the visible state still contains an active free end. -/
noncomputable def observedExposure (owner : E → V) (R : V → ℕ) (seed : Finset V)
    (f : ℝ → ℝ) (t : ℝ) :
    Finset E → Finset E → ℝ → ℝ → List ((E × E) × ℝ) → ℝ
  | s,b,u,rate,[] => if ∀ e∈s,owner e∉active owner R seed b then 0 else rate*(∫ z in u..t,f z)
  | s,b,u,rate,((a,v),g)::rest =>
    rate*(∫ z in u..(u+g),f z)+observedExposure owner R seed f t ((s.erase a).erase v)
      (insert v b) (u+g) (rate-2) rest

omit [Fintype E] [DecidableEq E] in
private theorem unstarted_stage_cost (w : E → ℝ) (f : ℝ → ℝ) (p : List (E × E))
    (t u rate : ℝ) (before : t≤u) (future : ∀ e∈p,u≤w e.2)
    (order : p.Pairwise (fun a b => w a.2≤w b.2)) :
    stageExposureSum w f t u rate p=0 := by
  induction p generalizing u rate with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨next,ord⟩ := List.pairwise_cons.mp order
    have ahead := before.trans (future e List.mem_cons_self)
    simp [stageExposureSum,min_eq_left before,min_eq_left ahead,ih _ _ ahead next ord]

theorem journey_exposure_from_past (owner : E → V) (R : V → ℕ) (seed : Finset V) (f : ℝ → ℝ)
    (w : E → ℝ) (positive : ∀ e,0<w e) (distinct : Function.Injective w)
    {u s b τ c d p} (path : Journey owner R seed w u s b τ c d p) (tr : ClockTrace owner R seed w u s b)
    (t rate : ℝ) (past : u≤t) :
    stageExposureSum w f t u rate p=
      observedExposure owner R seed f t s b u rate (withGaps w u (p.takeWhile (fun e => decide (w e.2≤t)))) := by
  induction path generalizing t rate with
  | stop done =>
    simp only [stageExposureSum,List.takeWhile_nil,withGaps,observedExposure,if_pos done]
  | @ring u s b a v τ c d ps ha act hv fst tail ih =>
    have next := ClockTrace.ring tr ha act hv fst
    have future := (journey_times owner R seed w positive distinct tail next).2.1
    by_cases done : w v≤t
    · simp [stageExposureSum,List.takeWhile_cons,done,withGaps,observedExposure,min_eq_right past,
        min_eq_right done,ih next t (rate-2) done]
    · have tv := le_of_not_ge done
      have ord := strictly_ordered_rings owner R seed w positive distinct tail next
      have rest := unstarted_stage_cost w f ps t (w v) (rate-2) tv (fun e h => (future e h).1.le) (ord.imp (fun h => h.le))
      have live : ¬∀ e∈s,owner e∉active owner R seed b := fun h => h a ha act
      simp [stageExposureSum,min_eq_right past,min_eq_left tv,rest,withGaps,observedExposure,done,live]

/-- Simultaneous identity for *all* continuous weights and nonnegative
horizons of the original clock trajectory. In particular the bracket integral
and the compensator integral are functions of the same physical past. -/
theorem original_exposure_computable_from_history {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V)
    (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k) :
    ∀ᵐ w ∂clockProduct n,∀ (f : ℝ → ℝ),Continuous f → ∀ t≥(0:ℝ),
      let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))
      (∫ x in (0:ℝ)..min t (haltTime owner R seed k w),f x*((n:ℝ)-1-2*ringsBefore w p x))=
        observedExposure owner R seed f t univ ∅ 0 ((n:ℝ)-1)
          (withGaps w 0 (p.takeWhile (fun e => decide (w e.2≤t)))) := by
  filter_upwards [original_stopped_weighted_exposure owner R seed k even,
    stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n] with w eq run pos inj
  obtain ⟨τ,c,d,p,path,_,same,_⟩ := run
  intro f cf t ht
  exact (eq f cf t ht).trans (same ▸ journey_exposure_from_past owner R seed f w pos inj path
    ClockTrace.start t ((n:ℝ)-1) ht)
end GTAll.ClockQueue
