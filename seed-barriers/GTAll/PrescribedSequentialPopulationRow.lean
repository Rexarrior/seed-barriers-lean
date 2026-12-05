import GTAll.PrescribedGaussianDegreeList
import GTAll.PrescribedBrownianUnits
import GTAll.PrescribedSequentialSubsequenceReduction
namespace GTAll.Prescribed
open Filter Topology Real Set MeasureTheory GTAll.ERCenter
open Classical

/-- A single original prescribed-model population, including a witness of
graphicity and a probability distribution on thresholds. -/
structure WindowPopulation (n : ℕ) where
  degree : Fin n → ℕ
  graphic : listGraphical degree
  d : ℝ
  law : ProbabilityMeasure ℕ

def WindowPopulation.valid {n : ℕ} (r : WindowPopulation n) (c C q : ℝ) : Prop :=
  (∀ i,0<r.degree i) ∧ mean (fun i => (r.degree i:ℝ))=r.d ∧
  (∀ i,|(r.degree i:ℝ)-r.d|≤C*sqrt r.d) ∧
  (r.law : Measure ℕ).real {0}=0 ∧ (r.law : Measure ℕ).real {1}=(1-c/r.d)/r.d ∧ q≤(r.law : Measure ℕ).real {2}

noncomputable def WindowPopulation.slope {n : ℕ} (r : WindowPopulation n) :=
  let g := thresholdCDF (r.law:Measure ℕ)
  b r.degree r.d g * brownianSeedUnit n (K r.degree r.d g)

theorem widen_population_envelope {n : ℕ} (r : WindowPopulation n) {c q C D : ℝ} (le : C≤D) (v : r.valid c C q) :
    r.valid c D q := ⟨v.1,v.2.1,(fun i => (v.2.2.1 i).trans (mul_le_mul_of_nonneg_right le (sqrt_nonneg _))),v.2.2.2⟩

/-- Supply missing population sizes with an actual model at the desired
slope. On the retained sizes the graph, threshold law and all observables
are identically the original ones. Both constants are absorbed in one
envelope, fixed independently of the index and legal budgets. -/
theorem paste_prescribed_populations (φ : ℕ → ℕ) (inc : StrictMono φ) (r f : ∀ n,WindowPopulation n)
    (c C D q : ℝ) (L : Filter ℝ)
    (rg : Tendsto (fun n => (r n).d) atTop atTop) (fg : Tendsto (fun n => (f n).d) atTop atTop)
    (rs : Tendsto (fun n : ℕ => (r n).d^4/n) atTop (𝓝 0)) (fs : Tendsto (fun n : ℕ => (f n).d^4/n) atTop (𝓝 0))
    (rv : ∀ᶠ n in atTop,(r n).valid c C q) (fv : ∀ᶠ n in atTop,(f n).valid c D q)
    (rl : Tendsto (fun i => (r (φ i)).slope) atTop L) (fl : Tendsto (fun n => (f n).slope) atTop L) :
    ∃ p : (∀ n,WindowPopulation n),(∀ i,p (φ i)=r (φ i)) ∧
      Tendsto (fun n => (p n).d) atTop atTop ∧ Tendsto (fun n : ℕ => (p n).d^4/n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,(p n).valid c (max C D) q) ∧ Tendsto (fun n => (p n).slope) atTop L := by
  classical
  let p (n : ℕ) := if n∈range φ then r n else f n
  have combine (X : ∀ n,WindowPopulation n → ℝ) (F : Filter ℝ)
      (keep : Tendsto (fun i => X (φ i) (r (φ i))) atTop F) (fill : Tendsto (fun n => X n (f n)) atTop F) :
      Tendsto (fun n => X n (p n)) atTop F := by
    apply (pasted_population_limit F φ inc (fun n => X n (r n)) (fun n => X n (f n)) keep fill).congr
    intro n
    by_cases h : n∈range φ <;> simp only [p,h,if_true,if_false]
  refine ⟨p,(fun i => if_pos (mem_range_self i)),combine (fun _ row => row.d) _ (rg.comp inc.tendsto_atTop) fg,
    combine (fun n row => row.d^4/n) _ (rs.comp inc.tendsto_atTop) fs,?_,combine (fun _ row => row.slope) _ rl fl⟩
  filter_upwards [rv,fv] with n good fill
  by_cases h : n∈range φ
  · simpa only [p,if_pos h] using widen_population_envelope (r n) (le_max_left C D) good
  · simpa only [p,if_neg h] using widen_population_envelope (f n) (le_max_right C D) fill
end GTAll.Prescribed
