import GTAll.OrdinaryCountThird
import GTAll.OrdinaryCountedVariance
import GTAll.OrdinaryCountedPowers
import GTAll.CountedSusceptibility

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform finite forms of all four central count-conditioned moment bounds
and all fixed power-sum bounds in Lemma model-components. One lower comparison
constant for the true slack suffices. -/
theorem original_count_scales (N m : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ] (happens : 0<(Measure.pi (fun _ : V => ν)).real {R | Fintype.card (Ordinary R)=m})
    {n d a : ℝ} (np : 0<n) (dp : 0<d) (ap : 0<a) (edge : μ.real {true}=d/n)
    (gap : a/d≤1-(m:ℝ)*μ.real {true}) (small : d^4≤a^3*n) :
    let P := (Measure.pi (fun _ : V => ν)).prod (Measure.pi (fun _ : Address N V => μ))
    let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
    let G (x : (V → ℕ) × (Address N V → Bool)) := (graph x.2).induce {v | x.1 v=1}
    let E (k) := ∫ x,ordinaryPower (G x) k ∂cond P (A ×ˢ Set.univ)
    let Z (k) := variance (fun x => ordinaryPower (G x) k) (cond P (A ×ˢ Set.univ))
    let δ := 1-(m:ℝ)*μ.real {true}
    (m:ℝ)/δ-E 2∈Set.Icc 0 (2/a^4*d^4) ∧
    (m:ℝ)-δ^3*E 3∈Set.Icc 0 (3461*m*(d^4/(a^3*n))) ∧
    Z 2≤(192/a^5)*n*d^4 ∧ Z 3≤(61440/a^9)*n*d^8 ∧
    ∀ j : ℕ,E (j+2)≤((j+1).factorial:ℝ)*4^(j+1)/(2*a^(2*j+1))*n*d^(2*j) := by
  let δ := 1-(m:ℝ)*μ.real {true}
  have low : 0<δ := (div_pos ap dp).trans_le gap
  have sub : (m:ℝ)*μ.real {true}<1 := sub_pos.mp low
  have size : (m:ℝ)≤n/d := by
    rw [le_div_iff₀ dp]
    rw [edge,←mul_div_assoc] at sub
    exact ((div_lt_one np).mp sub).le
  have pay : μ.real {true}/δ^3≤d^4/(a^3*n) := by
    rw [edge]
    calc
      _ ≤ (d/n)/(a/d)^3 := div_le_div_of_nonneg_left (div_nonneg dp.le np.le)
        (pow_pos (div_pos ap dp) _) (pow_le_pow_left₀ (div_nonneg ap.le dp.le) gap _)
      _ = _ := by field_simp; ring
  have tiny : μ.real {true}≤δ^3 := (div_le_one (pow_pos low _)).mp (pay.trans ((div_le_one (by positivity)).mpr small))
  have two := (counted_susceptibility N m ν μ happens sub).1
  have three := counted_third_relative N m ν μ happens sub tiny
  have upper2 : 2/δ^4≤2/a^4*d^4 := by
    calc
      _ ≤ 2/(a/d)^4 := div_le_div_of_nonneg_left (by norm_num) (pow_pos (div_pos ap dp) _)
        (pow_le_pow_left₀ (div_nonneg ap.le dp.le) gap _)
      _ = _ := by field_simp
  dsimp only
  refine ⟨⟨two.1,two.2.trans upper2⟩,⟨three.1,three.2.trans (mul_le_mul_of_nonneg_left pay (by positivity))⟩,?_,?_,?_⟩
  · have raw := counted_variance_moment_upper N m 1 ν μ happens sub
    have h := count_moment_scale 2 dp ap np.le size gap raw
    norm_num [Nat.factorial] at h ⊢
    convert h using 1
    ring
  · have raw := counted_variance_moment_upper N m 2 ν μ happens sub
    have h := count_moment_scale 4 dp ap np.le size gap raw
    norm_num [Nat.factorial] at h ⊢
    convert h using 1
    ring
  · intro j
    exact count_moment_scale j dp ap np.le size gap (counted_power_moment_upper N m (j+1) ν μ happens sub (by omega))

end GTAll.Quenched
