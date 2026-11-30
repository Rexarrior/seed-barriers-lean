import GTAll.OutsideSeedCount
import GTAll.PathCopies

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory Real GTAll.Clocks GTAll.Path
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
local instance queueSeedAbsoluteSpace : MeasurableSpace (Finset V) := ⊤
local instance queueSeedAbsoluteDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- On the uniform exact seed sample the expected absolute deviation of the
outside count pays only for the small complementary ordinary population. -/
theorem outside_seed_absolute_moment (k : ℕ) (hk : k≤Fintype.card V) (L : Finset V) :
    (∫ S : Finset V,|((L∩S).card:ℝ)-k*(L.card:ℝ)/Fintype.card V| ∂seeds k hk)≤
      sqrt ((k/(Fintype.card V:ℝ))*Lᶜ.card) := by
  let μ := seeds (V:=V) k hk
  let x (S : Finset V) : ℝ := (L∩S).card
  let m : ℝ := k*(L.card:ℝ)/Fintype.card V
  have mean : (∫ S,x S ∂μ)=m := by
    simpa only [x,μ,m,inter_comm,mul_div_right_comm] using seed_class_mean k hk L
  have same : (fun S : Finset V => ((S \ Lᶜ).card:ℝ))=x := by
    funext S
    have eq : S \ Lᶜ=L∩S := by ext v; simp [and_comm]
    rw [eq]
  have var := outside_seed_variance k hk Lᶜ
  rw [same,variance_eq_integral (measurable_of_countable x).aemeasurable,mean] at var
  let g (S : Finset V) := |x S-m|
  have lp : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr Integrable.of_finite
  apply (le_sqrt (integral_nonneg (fun _ => abs_nonneg _)) (by positivity)).mpr
  exact (square_integral g lp).trans (by simpa only [g,sq_abs] using var)

end GTAll.Quenched
