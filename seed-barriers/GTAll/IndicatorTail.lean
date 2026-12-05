import GTAll.IndicatorMGF
import GTAll.RankBounds

set_option autoImplicit false

namespace GTAll.Endpoints
open MeasureTheory Finset GTAll.HitTimes

variable {I : Type*} [Fintype I] [Nonempty I]

noncomputable def boolScore (p : ℝ) (x : Bool) : ℝ := (if x then 1 else 0)-p

/-- Sharp scalar Hoeffding exponent for a finite independent, heterogeneous
    family of indicators. All probabilities and weights are explicit. -/
theorem indicator_upper (μ : I → Measure Bool) [∀ i,IsProbabilityMeasure (μ i)] {e : ℝ} (ep : 0<e) :
    (Measure.pi μ).real {w | e≤∑ i,boolScore ((μ i).real {true}) (w i)}≤
      Real.exp (-2*e^2/(Fintype.card I:ℝ)) := by
  classical
  let p := fun i => (μ i).real {true}
  let N := (Fintype.card I:ℝ)
  let tilt := 4*e/N
  let W := fun w : I → Bool => ∏ i,(μ i).real {w i}
  let Z := fun w : I → Bool => ∑ i,boolScore (p i) (w i)
  let A := univ.filter (fun w : I → Bool => e≤Z w)
  have Np : 0<N := by dsimp [N]; positivity
  have lp : 0<tilt := by dsimp [tilt]; positivity
  have atoms (w : I → Bool) : (Measure.pi μ).real {w}=W w := by
    change ((Measure.pi μ) {w}).toReal=_
    rw [←Set.univ_pi_singleton,Measure.pi_pi,ENNReal.toReal_prod]; rfl
  have measureA : (Measure.pi μ).real {w | e≤Z w}=∑ w∈A,W w := by
    change (Measure.pi μ).real {w | e≤Z w}=_
    have seteq : {w | e≤Z w}=(A:Set _) := by ext; simp [A]
    rw [seteq,←sum_measureReal_singleton]; simp_rw [atoms]
  have prob (i) : p i∈Set.Icc 0 1 := ⟨measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one⟩
  have factor (i) : (∑ x : Bool,(μ i).real {x}*Real.exp (tilt*boolScore (p i) x))≤Real.exp (tilt^2/8) := by
    have falseMass : (μ i).real {false}=1-p i := by
      have flip : ({false}:Set Bool)=({true}:Set Bool)ᶜ := by ext b; cases b <;> simp
      rw [flip,measureReal_compl (measurableSet_singleton true),measureReal_univ_eq_one]
    simpa [Fintype.sum_bool,boolScore,falseMass,p,add_comm] using indicator_mgf (prob i) lp.le
  have prod (w : I → Bool) : W w*Real.exp (tilt*Z w)=∏ i,(μ i).real {w i}*Real.exp (tilt*boolScore (p i) (w i)) := by
    simp [W,Z,Finset.mul_sum,Real.exp_sum,Finset.prod_mul_distrib]
  have mgf : (∑ w,W w*Real.exp (tilt*Z w))≤Real.exp (N*tilt^2/8) := by
    simp_rw [prod]; rw [←Fintype.prod_sum (fun i (x : Bool) => (μ i).real {x}*Real.exp (tilt*boolScore (p i) x))]
    apply (prod_le_prod (fun i _ => sum_nonneg (fun x _ => mul_nonneg measureReal_nonneg (Real.exp_pos _).le)) (fun i _ => factor i)).trans_eq
    rw [←Real.exp_sum]; apply congrArg Real.exp; simp [N]; ring
  have point (w) (hw : w∈A) : W w*Real.exp (tilt*e)≤W w*Real.exp (tilt*Z w) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hw).2 lp.le))
      (prod_nonneg (fun _ _ => measureReal_nonneg))
  have tail : (∑ w∈A,W w)*Real.exp (tilt*e)≤Real.exp (N*tilt^2/8) := by
    rw [sum_mul]
    exact (sum_le_sum point).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      mul_nonneg (prod_nonneg (fun _ _ => measureReal_nonneg)) (Real.exp_pos _).le)).trans mgf)
  rw [measureA]
  apply ((le_div_iff₀ (Real.exp_pos _)).mpr tail).trans_eq
  rw [←Real.exp_sub]; congr 1
  dsimp [tilt]; field_simp [Np.ne']; ring

end GTAll.Endpoints
