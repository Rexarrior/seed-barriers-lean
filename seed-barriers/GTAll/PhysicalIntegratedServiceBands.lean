import GTAll.PhysicalStageRateIdentity
namespace GTAll.ClockQueue
open MeasureTheory Set intervalIntegral GTAll.Clocks

private theorem clipped_interval {u v t : ℝ} (un : 0≤u) (uv : u≤v) :
    Ioc 0 t ∩ Ioc u v=Ioc (min t u) (min t v) := by
  ext x
  by_cases h : u≤t
  · simp only [mem_inter_iff,Set.mem_Ioc,min_eq_right h,le_min_iff]
    constructor
    · rintro ⟨⟨_,xt⟩,xu,xv⟩;exact ⟨xu,xt,xv⟩
    · rintro ⟨xu,xt,xv⟩;exact ⟨⟨un.trans_lt xu,xt⟩,xu,xv⟩
  · have tv := (le_of_not_ge h).trans uv
    simp only [mem_inter_iff,Set.mem_Ioc,min_eq_left (le_of_not_ge h),min_eq_left tv]
    constructor <;> intro z <;> rcases z with ⟨a,b⟩
    · exact False.elim ((not_lt_of_ge a.2) ((le_of_not_ge h).trans_lt b.1))
    · exact False.elim ((not_lt_of_ge b) a)

noncomputable def stageExposureSum {E : Type*} (w : E → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ℝ → ℝ → List (E × E) → ℝ
  | _,_,[] => 0
  | u,b,e::tail => b*(∫ x in min t u..min t (w e.2),f x)+stageExposureSum w f t (w e.2) (b-2) tail

theorem integrated_service_bands {E : Type*} (w : E → ℝ) (f : ℝ → ℝ) (cf : Continuous f)
    (p : List (E × E)) (t start b : ℝ) (tn : 0≤t) (sn : 0≤start)
    (future : ∀ e∈p,start≤w e.2) (order : p.Pairwise (fun a c => w a.2≤w c.2)) :
    IntervalIntegrable (fun x => f x*serviceRateBands w x start b p) volume 0 t ∧
    (∫ x in (0:ℝ)..t,f x*serviceRateBands w x start b p)=stageExposureSum w f t start b p := by
  induction p generalizing start b with
  | nil => simp [serviceRateBands,stageExposureSum,_root_.intervalIntegrable_const]
  | cons e p ih =>
    have first := future e List.mem_cons_self
    obtain ⟨next,ord⟩ := List.pairwise_cons.mp order
    obtain ⟨tail,eqtail⟩ := ih (w e.2) (b-2) (sn.trans first) next ord
    let A := Ioc start (w e.2)
    have id : (fun x => f x*serviceRateBands w x start b (e::p))=
        (fun x => b*A.indicator f x+f x*serviceRateBands w x (w e.2) (b-2) p) := by
      funext x
      by_cases mem : start<x ∧ x≤w e.2 <;> simp [serviceRateBands,A,Set.indicator_apply,mem,mul_add,mul_comm]
    have ind : IntervalIntegrable (A.indicator f) volume 0 t :=
      intervalIntegrable_iff.mpr ((cf.intervalIntegrable 0 t).def'.indicator measurableSet_Ioc)
    rw [id]
    refine ⟨(ind.const_mul _).add tail,?_⟩
    rw [intervalIntegral.integral_add (ind.const_mul _) tail,intervalIntegral.integral_const_mul,eqtail,stageExposureSum]
    congr 2
    rw [intervalIntegral.integral_of_le tn,setIntegral_indicator measurableSet_Ioc,
      clipped_interval sn first,intervalIntegral.integral_of_le (min_le_min_left _ first)]

/-- Exact integral of a continuous weight against the manuscript's stopped
left-limit intensity, in finite calendar stages, on the original clock array.
Use f=1 for the compensator candidate and f=4 exp(4·) for the bracket. -/
theorem original_stopped_weighted_exposure {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k) :
    ∀ᵐ w ∂clockProduct n,∀ (f : ℝ → ℝ),Continuous f → ∀ t≥(0:ℝ),
      let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))
      (∫ x in (0:ℝ)..min t (haltTime owner R seed k w),f x*((n:ℝ)-1-2*ringsBefore w p x))=
        stageExposureSum w f t 0 ((n:ℝ)-1) p := by
  filter_upwards [stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n,
    original_stopped_rate_bands owner R seed k even] with w run pos inj bands
  obtain ⟨τ,c,d,p,path,_,same,_⟩ := run
  have times := journey_times owner R seed w pos inj path ClockTrace.start
  have stop : haltTime owner R seed k w=τ := by rw [haltTime,←same,journey_finish path]
  have ord := strictly_ordered_rings owner R seed w pos inj path ClockTrace.start
  intro f cf t tn
  dsimp only;rw [←same,stop]
  rw [←(integrated_service_bands w f cf p t 0 ((n:ℝ)-1) tn le_rfl (fun e _ => (pos e.2).le)
    (ord.imp (fun h => h.le))).2]
  let g := fun x => f x*((n:ℝ)-1-2*ringsBefore w p x)
  have eq : (fun x => f x*serviceRateBands w x 0 ((n:ℝ)-1) p)=(Ioc 0 τ).indicator g := by
    funext x
    have bx := bands x
    dsimp only at bx
    rw [←same,stop] at bx
    by_cases hit : 0<x ∧ x≤τ <;> simp [bx,hit,Set.indicator_apply,g]
  rw [eq,intervalIntegral.integral_of_le (le_min tn times.1),intervalIntegral.integral_of_le tn,
    setIntegral_indicator measurableSet_Ioc,clipped_interval le_rfl times.1,min_eq_right tn]
end GTAll.ClockQueue
