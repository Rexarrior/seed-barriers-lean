import GTAll.PrescribedWindowRowMeanLoss

namespace GTAll.Clocks
open MeasureTheory Finset GTAll.ERCenter

/-- Uniform seed-composition bound for every exact seed set, using the original
row means for the empirical list. Neither graphicality nor parity is required. -/
theorem deterministic_seed_profile {V : Type*} [Fintype V] [DecidableEq V]
    (j : V → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (zero : ν.real {0}=0)
    (S : Finset V) {d B r : ℝ} (dp : 0<d) (rn : 0≤r)
    (cap : ∀ i,(j i:ℝ)≤2*d) (width : ∀ i,|(j i:ℝ)-d|≤B)
    (thin : ν.real {1}*d≤1) :
    ∀ u∈Set.Icc 0 r,|inactiveProfile j (fun _ => ν) S u-meanProfile j (fun _ => ν) S.card u|
      ≤2*S.card*(B+6*d*r+4*d^3*r^2) := by
  classical
  intro u hu
  let K := B+6*d*r+4*d^3*r^2
  let θ := S.card/(Fintype.card V:ℝ)
  let Y := rowMean j (fun _ => ν) u
  have θn : 0≤θ := by dsimp [θ]; positivity
  let z := hitProb u
  have zn : 0≤z := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1))
  have zr : z≤r := (by simpa [z,hitProb] using parameter_lipschitz (le_refl (0:ℝ)) hu.1 : z≤u).trans hu.2
  have each (i : V) : |Y i-d|≤K := by
    have loss := physical_row_mean_loss (j i) ν zero hu.1
    let q := ν.real {1}
    have qn : 0≤q := measureReal_nonneg
    have jn : 0≤(j i:ℝ) := Nat.cast_nonneg _
    have price : q*(j i:ℝ)^2*z ≤ 4*d*r := by
      have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ jn (cap i) 2) qn
      have k : q*(2*d)^2≤4*d := by nlinarith only [mul_le_mul_of_nonneg_left thin dp.le]
      exact mul_le_mul (t.trans k) zr zn (by positivity)
    have lin := mul_le_mul (cap i) zr zn (by positivity : 0≤2*d)
    have cub := mul_le_mul (pow_le_pow_left₀ jn (cap i) 3) (pow_le_pow_left₀ zn zr 2) (sq_nonneg _) (by positivity)
    have diff : (j i:ℝ)-Y i≤6*d*r+4*d^3*r^2 := by
      change (j i:ℝ)-Y i≤q*(j i:ℝ)^2*z+j i*z+(j i:ℝ)^3*z^2/2 at loss
      nlinarith only [price,lin,cub,loss]
    have non := (row_mean_range j (fun _ => ν) u i).2
    change Y i≤j i at non
    obtain ⟨left,right⟩ := abs_le.mp (width i)
    dsimp only [K]
    exact abs_le.mpr ⟨by linarith only [left,diff],by nlinarith only [right,non,mul_nonneg dp.le rn,mul_nonneg (pow_nonneg dp.le 3) (sq_nonneg r)]⟩
  have group (T : Finset V) : |∑ i∈T,(Y i-d)|≤(T.card:ℝ)*K :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i (_ : i∈T) => each i)).trans_eq (by simp [nsmul_eq_mul]))
  have reset : θ*(Fintype.card V:ℝ)=(S.card:ℝ) := by
    by_cases n : Fintype.card V=0
    · have h := card_le_univ S
      have sz : S.card=0 := by omega
      simp [θ,n,sz]
    · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n)
  have eq : inactiveProfile j (fun _ => ν) S u-meanProfile j (fun _ => ν) S.card u =
        θ*(∑ i,(Y i-d))-(∑ i∈S,(Y i-d)) := by
    rw [complement_profile]
    change ((∑ i,Y i)-∑ i∈S,Y i)-(1-θ)*(∑ i,Y i)=_
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    linear_combination d*reset
  rw [eq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg θn]
  have h := mul_le_mul_of_nonneg_left (group univ) θn
  rw [card_univ,←mul_assoc,reset] at h
  change _≤2*(S.card:ℝ)*K
  linarith only [h,group S]

end GTAll.Clocks
