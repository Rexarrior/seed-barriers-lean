import GTAll.ComplexFourier

namespace GTAll.Revealment

open MeasureTheory Finset
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Revealment after averaging over an arbitrary independent private input, and
    the low-degree error/high-degree energy bound for any complex L² observable. -/
theorem private_revealment (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (T : Ω → Tree ι ℂ) (jm : ∀ b A, MeasurableSet {v | ((T v).run b).1=A})
    (om : ∀ b,AEStronglyMeasurable (fun v => ((T v).run b).2) μ)
    (bounded : ∀ b,∀ᵐ v ∂μ,‖((T v).run b).2‖≤1) :
    let ψ := fun b v => ((T v).run b).2
    let y := fun b => ∫ v,ψ b v ∂μ
    let avg := meanC p y
    let D := revealment p μ T
    (∀ j : ℕ,0<j →
      expect p (fun x => ‖projection p j y x‖^2)≤j*D*joint p μ (fun b v => ‖ψ b v-avg‖^2) ∧
      j*D*joint p μ (fun b v => ‖ψ b v-avg‖^2)≤j*D) ∧
    ∀ φ : Bits ι → Ω → ℂ,(∀ b,MemLp (φ b) 2 μ) → ∀ m : ℕ,0<m →
      let z := fun b => ∫ v,φ b v ∂μ
      varianceC p z≤m*(m+1:ℝ)*D+2*joint p μ (fun b v => ‖φ b v-ψ b v‖^2)+dirichlet p z/(m+1) := by
  let ψ := fun (b : Bits ι) v => ((T v).run b).2
  let y := fun b => ∫ v,ψ b v ∂μ
  let D := revealment p μ T
  let vr := joint p μ (fun b v => ((ψ b v).re-(meanC p y).re)^2)
  let vi := joint p μ (fun b v => ((ψ b v).im-(meanC p y).im)^2)
  have lp (b : Bits ι) : MemLp (ψ b) 2 μ := MemLp.of_bound (om b) 1 (bounded b)
  have rr (b : Bits ι) : (∫ v,(ψ b v).re ∂μ)=(y b).re := integral_re ((lp b).integrable one_le_two)
  have ii (b : Bits ι) : (∫ v,(ψ b v).im ∂μ)=(y b).im := integral_im ((lp b).integrable one_le_two)
  have mr : joint p μ (fun b v => (ψ b v).re)=(meanC p y).re := by simp only [joint,rr,meanC]
  have mi : joint p μ (fun b v => (ψ b v).im)=(meanC p y).im := by simp only [joint,ii,meanC]
  have lr (j : ℕ) (hj : 0<j) : layerWeight p j (fun b => (y b).re)≤j*D*vr := by
    have q := private_layer_real hj p hp T jm Complex.re (fun b => (memLp_coordinates (lp b)).1)
    change layerWeight p j (fun b => ∫ v,(ψ b v).re ∂μ)≤j*D*joint p μ
      (fun b v => ((ψ b v).re-joint p μ (fun b v => (ψ b v).re))^2) at q
    simpa only [rr,mr,vr] using q
  have li (j : ℕ) (hj : 0<j) : layerWeight p j (fun b => (y b).im)≤j*D*vi := by
    have q := private_layer_real hj p hp T jm Complex.im (fun b => (memLp_coordinates (lp b)).2)
    change layerWeight p j (fun b => ∫ v,(ψ b v).im ∂μ)≤j*D*joint p μ
      (fun b v => ((ψ b v).im-joint p μ (fun b v => (ψ b v).im))^2) at q
    simpa only [ii,mi,vi] using q
  have vs : joint p μ (fun b v => ‖ψ b v-meanC p y‖^2)=vr+vi :=
    joint_norm p (fun b v => ψ b v-meanC p y) (fun b => (lp b).sub (memLp_const _))
  have bound : vr+vi≤1 := by
    have r := joint_center_le p hp (fun b v => (ψ b v).re) (fun b => (memLp_coordinates (lp b)).1)
    have i := joint_center_le p hp (fun b v => (ψ b v).im) (fun b => (memLp_coordinates (lp b)).2)
    rw [mr] at r; rw [mi] at i
    have combine := (add_le_add r i).trans_eq (joint_norm p ψ lp).symm
    have point (b : Bits ι) : (∫ v,‖ψ b v‖^2 ∂μ)≤1 := by
      calc
        _ ≤ ∫ _v : Ω,(1:ℝ) ∂μ := integral_mono_ae ((memLp_two_iff_integrable_sq_norm (lp b).1).mp (lp b)) (integrable_const _)
          ((bounded b).mono (fun v h => by simpa using pow_le_pow_left₀ (norm_nonneg _) h 2))
        _ = _ := by simp
    exact combine.trans ((expect_mono p hp point).trans_eq (expectation_one p hp))
  have dpos := revealment_nonneg p μ T
  constructor
  · intro j hj
    change expect p (fun x => ‖projection p j y x‖^2)≤j*D*joint p μ (fun b v => ‖ψ b v-meanC p y‖^2) ∧ _
    rw [projection_norm p hp,vs]
    refine ⟨by linarith only [lr j hj,li j hj],?_⟩
    exact (mul_le_mul_of_nonneg_left bound (mul_nonneg (Nat.cast_nonneg _) dpos)).trans_eq (mul_one _)
  · intro φ f m _
    let z := fun b => ∫ v,φ b v ∂μ
    let diff := fun b v => φ b v-ψ b v
    have dl (b : Bits ι) : MemLp (diff b) 2 μ := (f b).sub (lp b)
    have dd (b : Bits ι) : ∫ v,diff b v ∂μ=z b-y b := integral_sub ((f b).integrable one_le_two) ((lp b).integrable one_le_two)
    have er := private_jensen p (fun b v => (diff b v).re) (fun b => (memLp_coordinates (dl b)).1) (mass_nonnegative p hp)
    have ei := private_jensen p (fun b v => (diff b v).im) (fun b => (memLp_coordinates (dl b)).2) (mass_nonnegative p hp)
    have ir (b : Bits ι) : (∫ v,(diff b v).re ∂μ)=(z b).re-(y b).re := by
      rw [← Complex.sub_re,← dd]; exact integral_re ((dl b).integrable one_le_two)
    have iv (b : Bits ι) : (∫ v,(diff b v).im ∂μ)=(z b).im-(y b).im := by
      rw [← Complex.sub_im,← dd]; exact integral_im ((dl b).integrable one_le_two)
    simp_rw [ir] at er; simp_rw [iv] at ei
    have error := (add_le_add er ei).trans_eq (joint_norm p diff dl).symm
    have r := band_estimate p hp (fun b => (z b).re) (fun b => (y b).re) m (D*vr)
      (fun j hj => (lr j hj).trans_eq (mul_assoc ..))
    have i := band_estimate p hp (fun b => (z b).im) (fun b => (y b).im) m (D*vi)
      (fun j hj => (li j hj).trans_eq (mul_assoc ..))
    have bd := mul_le_mul_of_nonneg_left bound (mul_nonneg (mul_nonneg (Nat.cast_nonneg m)
      (by positivity : (0:ℝ)≤m+1)) dpos)
    change varianceC p z≤m*(m+1:ℝ)*D+2*joint p μ (fun b v => ‖diff b v‖^2)+dirichlet p z/(m+1)
    rw [variance_split,complex_energy p hp,add_div]
    linarith only [r,i,error,bd]

end GTAll.Revealment
