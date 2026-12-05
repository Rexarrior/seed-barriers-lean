import GTAll.BrownianExponentialNatural
namespace GTAll.Prescribed
open Set MeasureTheory ProbabilityTheory Filter Real Topology

theorem unlimited_martingale_barrier {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal m) (X : NNReal → Ω → ℝ) (mart : Martingale X F P)
    (nonneg : ∀ t w,0≤X t w) (mean : ∀ t,(∫ w,X t w ∂P)=1)
    (rc : ∀ᵐ w ∂P,∀ t : NNReal,ContinuousWithinAt (fun v => X v w) (Ici t) t)
    {a : ℝ} (ap : 0<a) : P.real {w | ∃ t,a≤X t w}≤1/a := by
  let H := {w | ∃ t,a≤X t w}
  change P.real H≤1/a
  by_contra! bad
  have hp : 0<P.real H := (one_div_pos.mpr ap).trans bad
  have gap : 1/P.real H<a := (div_lt_iff₀ hp).mpr (by simpa [mul_comm] using (div_lt_iff₀ ap).mp bad)
  obtain ⟨u,lo,hi⟩ := exists_between gap
  have up : 0<u := (one_div_pos.mpr hp).trans lo
  let E (k : ℕ) := {w | ∃ t≤(k:NNReal),u<X t w}
  have mono : Monotone E := by
    intro k l kl w hw
    obtain ⟨t,ht,hx⟩ := hw
    exact ⟨t,ht.trans (by exact_mod_cast kl),hx⟩
  have incl : H⊆⋃ k,E k := by
    rintro w ⟨t,ht⟩
    obtain ⟨k,hk⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨k,t,hk,hi.trans_le ht⟩
  have conv := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop mono)
  have bound : P.real (⋃ k,E k)≤1/u := by
    apply le_of_tendsto' conv
    intro k
    exact (GTAll.Clocks.calendar_submartingale_ville P F X mart.submartingale nonneg k up rc).trans_eq (by rw [mean])
  have price := (measureReal_mono (μ:=P) incl).trans bound
  have small := (le_div_iff₀ up).mp price
  have large := (div_lt_iff₀ hp).mp lo
  linarith only [small,large,mul_comm u (P.real H)]

theorem brownian_drift_future_hit {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : NNReal → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (law : ∀ t,P.map (B t)=gaussianReal 0 t)
    (gauss : ∀ s t : NNReal,s≤t → P.map (fun w => B t w-B s w)=gaussianReal 0 (t-s))
    (future : ∀ s t : NNReal,s≤t → ∀ (E : Finset (Iic s)),
      IndepFun (fun w (i : E) => B i.val.val w) (fun w => B t w-B s w) P)
    (paths : ∀ᵐ w ∂P,Continuous (fun t => B t w)) {μ : ℝ} (mp : 0<μ) (x : ℝ) :
    P.real {w | ∃ t : NNReal,B t w+μ*t≤-x/2}≤exp (-μ*x) := by
  let θ := -2*μ
  let X := fun (t : NNReal) w => exp (θ*B t w-t*θ^2/2)
  have mart := gaussian_exponential_natural_martingale P B bm law gauss future θ
  have rc : ∀ᵐ w ∂P,∀ t : NNReal,ContinuousWithinAt (fun v => X v w) (Ici t) t := by
    filter_upwards [paths] with w hw
    have cont : Continuous (fun v => X v w) :=
      continuous_exp.comp ((continuous_const.mul hw).sub ((NNReal.continuous_coe.mul continuous_const).div_const _))
    exact fun _ => cont.continuousAt.continuousWithinAt
  have paid := unlimited_martingale_barrier P _ X mart (fun _ _ => (exp_pos _).le)
    (fun t => (normalized_gaussian_tilt P (B t) t (law t) θ).2) rc (exp_pos (μ*x))
  have incl : {w | ∃ t : NNReal,B t w+μ*t≤-x/2} ⊆ {w | ∃ t,exp (μ*x)≤X t w} := by
    rintro w ⟨t,h⟩
    refine ⟨t,exp_le_exp.mpr ?_⟩
    dsimp only [θ]
    nlinarith only [mul_nonneg (show 0≤ -x/2-(B t w+μ*t) by linarith only [h]) mp.le]
  exact (measureReal_mono (μ:=P) incl).trans (paid.trans_eq (by rw [neg_mul,exp_neg,one_div]))
end GTAll.Prescribed
