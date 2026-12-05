import GTAll.SeedMeanError
import GTAll.PathCopies

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks GTAll.Path
open Classical
private theorem finite_absolute_deviation {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) :
    (∫ x,|f x-(∫ y,f y ∂P)| ∂P)≤Real.sqrt (variance f P) := by
  let g (x : Ω) := |f x-(∫ y,f y ∂P)|
  have lp : MemLp g 2 P :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr Integrable.of_finite
  apply (Real.le_sqrt (integral_nonneg (fun _ => abs_nonneg _)) (variance_nonneg f P)).mpr
  rw [variance_eq_integral (measurable_of_countable f).aemeasurable]
  simpa only [g,sq_abs] using GTAll.Path.square_integral g lp

private theorem profile_triangle (x e z a b c f r R l t : ℝ)
    (poly : |a-b+c|≤l+t) (bias : 0≤z-e) (nn : 0≤r) (rank : r≤R)
    (value : f=x+a-r) : |f-b+c-z|≤|x-e|+(z-e)+R+l+t := by
  obtain ⟨low,high⟩ := abs_le.mp poly
  apply abs_le.mpr
  constructor <;> linarith only [low,high,neg_abs_le (x-e),le_abs_self (x-e),rank,nn,bias,value]

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
local instance conditionalProfileFinsetSpace : MeasurableSpace (Finset V) := ⊤
local instance conditionalProfileFinsetDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

noncomputable def componentMean (A : C → Finset V) (p : ℝ) (s : Finset V) (h : ℕ) :=
  ∑ c,if s∈seedHit (A c) then ((A c).card:ℝ) else (A c).card*(1-(1-p)^(h*(A c).card))

noncomputable def profileError (A : C → Finset V) (p γ : ℝ) (s : Finset V) (h : ℕ) :=
  componentMean A p s h-(p*h*∑ c,((A c).card:ℝ)^2)+
    (p*h)^2*(∑ c,((A c).card:ℝ)^3)/2-γ*∑ c,((A c).card:ℝ)^2

/-- A uniform-in-rank finite bound conditional on the actual component
    family. The remaining S4 moment is explicit before averaging the
    environment on the manuscript's good event. -/
theorem fixed_environment_profile (k : ℕ) (hk : k≤Fintype.card V) (A : C → Finset V)
    (off : ∀ c d,c≠d → Disjoint (A c) (A d)) (H : ℕ) {p : ℝ} (hp : 0≤p) (one : p≤1) :
    let μ := seeds k hk
    let γ : ℝ := k/(Fintype.card V:ℝ)
    let S (j : ℕ) := ∑ c : C,((A c).card:ℝ)^j
    (∫ x,running (profileError A p γ x) H ∂μ) ≤
      Real.sqrt (γ*S 3)+γ^2*S 3/2+γ*p*H*S 3+p^2*H*S 2/2+(p*H)^3*S 4/6 := by
  let μ := seeds k hk
  let γ : ℝ := k/(Fintype.card V:ℝ)
  let S (j : ℕ) := ∑ c : C,((A c).card:ℝ)^j
  let F (s : Finset V) := ∑ c,seedContribution (A c) s
  let U (h : ℕ) := ∑ c : C,((A c).card:ℝ)*(1-(1-p)^(h*(A c).card))
  let R (h : ℕ) (s : Finset V) := ∑ c,seedContribution (A c) s*(1-(1-p)^(h*(A c).card))
  let E := ∫ x,F x ∂μ
  have bias := seeded_mean_bias k hk A
  have dev := seeded_mass_variance k hk A off
  have rem := removed_contact_mass k hk A H hp one
  have decomp (s h) : componentMean A p s h = F s+U h-R h s := by
    simp only [componentMean,F,U,R,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl; intro c _; by_cases hit : s∈seedHit (A c) <;> simp [hit,seedContribution]
  have fluct : (∫ x,|F x-E| ∂μ) ≤ Real.sqrt (γ*S 3) :=
    (finite_absolute_deviation μ F).trans (Real.sqrt_le_sqrt dev)
  have pay : ∀ s,(running (profileError A p γ s) H) ≤ |F s-E|+(γ*S 2-E)+R H s+
      p^2*H*S 2/2+(p*H)^3*S 4/6 := by
    intro s
    obtain ⟨h,inH,atH⟩ := running_attained (profileError A p γ s) H
    have poly := unseeded_mean_error (fun c => (A c).card) h H inH hp one
    have nn (h) : 0≤R h s := sum_nonneg (fun c _ => mul_nonneg (by dsimp [seedContribution]; split <;> positivity)
      (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr one) (by linarith))))
    have ranks : R h s ≤ R H s := by
      apply sum_le_sum; intro c _
      apply mul_le_mul_of_nonneg_left _ (by dsimp [seedContribution]; split <;> positivity)
      exact sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.mpr one) (by linarith) (Nat.mul_le_mul_right _ inH)) 1
    rw [atH]
    exact profile_triangle (F s) E (γ*S 2) (U h) (p*h*S 2) ((p*h)^2*S 3/2)
      (componentMean A p s h) (R h s) (R H s) _ _ poly bias.1 (nn h) ranks (decomp s h)
  have all := integral_mono (μ:=μ) Integrable.of_finite Integrable.of_finite pay
  simp only [integral_add Integrable.of_finite Integrable.of_finite,integral_const,measureReal_univ_eq_one,one_smul] at all
  change _≤Real.sqrt (γ*S 3)+γ^2*S 3/2+γ*p*H*S 3+p^2*H*S 2/2+(p*H)^3*S 4/6
  change 0≤γ*S 2-E ∧ γ*S 2-E≤γ^2*S 3/2 at bias
  change (∫ s,R H s ∂μ)≤γ*p*H*S 3 at rem
  exact all.trans (add_le_add_right (add_le_add_right (add_le_add (add_le_add fluct bias.2) rem) _) _)

end GTAll.Quenched
