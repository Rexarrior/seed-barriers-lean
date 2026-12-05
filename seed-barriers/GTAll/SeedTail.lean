import GTAll.SeedSubsetMGF
import GTAll.ClockMixture

namespace GTAll.SeedDraw

open MeasureTheory Finset
open scoped Classical

/-- Uniform average of an indicator is its exact mass under the finite seed law. -/
theorem seed_mass {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace (Finset I)]
    [DiscreteMeasurableSpace (Finset I)] (a : ℕ) (ha : a≤Fintype.card I) (E : Set (Finset I)) :
    (GTAll.Clocks.seeds a ha).real E=avg ((univ:Finset I).powersetCard a) (fun T => if T∈E then 1 else 0) := by
  classical
  rw [measureReal_def,GTAll.Clocks.seeds,PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete]
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,avg,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem sampled_signed {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace (Finset I)]
    [DiscreteMeasurableSpace (Finset I)] (g : I → ℝ) {D e : ℝ} (hD : 0<D) (he : 0<e)
    (hg : ∀ i,g i∈Set.Icc 0 D) {a : ℕ} (ha0 : 0<a) (ha : a≤Fintype.card I) (s : ℝ) (sign : s^2=1) :
    (GTAll.Clocks.seeds a ha).real {T | e≤s*((∑ i∈T,g i)-a*avg univ g)}≤
    Real.exp (-(e^2)/(2*a*D^2)) := by
  classical
  let t := e/(a*D^2)
  let X := fun T : Finset I => (∑ i∈T,g i)-a*avg univ g
  let A := (univ:Finset I).powersetCard a
  have t0 : 0<t := by dsimp [t]; positivity
  have cap := subset_mgf g hD (t*s) a univ (by simpa using ha) (fun i _ => hg i)
  have point (T : Finset I) : (if e≤s*X T then 1 else (0:ℝ))*Real.exp (t*e)≤Real.exp (t*s*X T) := by
    split_ifs with h
    · simp only [one_mul]; rw [mul_assoc]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h t0.le)
    · simpa using (Real.exp_pos (t*s*X T)).le
  rw [seed_mass]
  change avg A (fun T => if e≤s*X T then 1 else 0)≤_
  have b : avg A (fun T => if e≤s*X T then 1 else 0)*Real.exp (t*e)≤Real.exp (a*((t*s*D)^2/2)) := by
    apply le_trans _ cap
    unfold avg
    rw [div_mul_eq_mul_div,Finset.sum_mul]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun T _ => point T)) (Nat.cast_nonneg _)
  apply ((le_div_iff₀ (Real.exp_pos _)).mpr b).trans_eq
  rw [←Real.exp_sub]; congr 1; dsimp [t]
  have az : (a:ℝ)≠0 := by positivity
  field_simp [az,hD.ne']; ring_nf; simp [sign]; ring

theorem sample_azuma {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace (Finset I)]
    [DiscreteMeasurableSpace (Finset I)] (g : I → ℝ) {D e : ℝ} (hD : 0<D) (he : 0<e)
    (hg : ∀ i,g i∈Set.Icc 0 D) {a : ℕ} (ha0 : 0<a) (ha : a≤Fintype.card I) :
    (GTAll.Clocks.seeds a ha).real {T | e≤|(∑ i∈T,g i)-a*avg univ g|}≤
    2*Real.exp (-(e^2)/(2*a*D^2)) := by
  classical
  let X := fun T : Finset I => (∑ i∈T,g i)-a*avg univ g
  have inc : {T | e≤|X T|}⊆{T | e≤1*X T}∪{T | e≤(-1)*X T} := by
    intro T h; simpa [le_abs] using h
  apply (measureReal_mono (μ:=GTAll.Clocks.seeds a ha) inc).trans ((measureReal_union_le _ _).trans ?_)
  have left := sampled_signed g hD he hg ha0 ha 1 (by norm_num)
  have right := sampled_signed g hD he hg ha0 ha (-1) (by norm_num)
  exact (add_le_add left right).trans_eq (by ring)

end GTAll.SeedDraw
