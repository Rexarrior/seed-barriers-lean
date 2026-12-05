import GTAll.ERScale
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

namespace GTAll.ERCenter

open Set

/-- A continuous scalar formula of bounded real coefficients has a common bound. -/
theorem compact_formula {ι : Type*} (R : ℝ) (F : (ι → ℝ) → ℝ) (hf : Continuous F) :
    ∃ E : ℝ, 1≤E ∧ ∀ p, (∀ i,|p i|≤R) → |F p|≤E := by
  let W : Set (ι → ℝ) := Set.univ.pi (fun _ => Icc (-R) R)
  have hw : IsCompact W := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨K,hK⟩ := (hw.image hf.norm).bddAbove
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro p hp
  exact (hK (mem_image_of_mem (fun p => ‖F p‖) (show p∈W from fun i _ => abs_le.mp (hp i)))).trans (le_max_right _ _)

/-- Named coordinates separate the reciprocal curvature, whose uniform bound
    uses the positive lower bound on the quadratic threshold mass. -/
inductive Coordinate
  | v | c | s | invS | r | u | e | f
  deriving DecidableEq, Fintype

abbrev Coeff := Coordinate → ℝ

noncomputable def coefficientData (v c s r u e f : ℝ) : Coeff
  | .v => v | .c => c | .s => s | .invS => 1/s | .r => r | .u => u | .e => e | .f => f

/-- Leading location and its two displacements after dividing z by v³. -/
noncomputable def leading (p : Coeff) := p .c*p .invS
noncomputable def quadraticShift (p : Coeff) := -(p .r)*(leading p)^2*(p .invS)/2
noncomputable def cubicShift (p : Coeff) := (leading p)^2/2
noncomputable def displacement (p : Coeff) := quadraticShift p+p .v*cubicShift p
noncomputable def location (p : Coeff) := leading p+(p .v)^2*displacement p
noncomputable def leadingHeight (p : Coeff) := p .c*leading p/2
noncomputable def sixth (p : Coeff) := -(p .r)*(leading p)^3/6
noncomputable def seventh (p : Coeff) := leadingHeight p*leading p
noncomputable def eighthNum (p : Coeff) := -(p .s)*(quadraticShift p)^2/2-
  p .r*(leading p)^2*quadraticShift p/2-p .u*(leading p)^4/24
noncomputable def eighth (p : Coeff) := eighthNum p-(leadingHeight p)^2
noncomputable def highTerms (p : Coeff) := sixth p+p .v*seventh p+(p .v)^2*eighth p
noncomputable def target (p : Coeff) := (p .v)^4*(leadingHeight p+(p .v)^2*highTerms p)
noncomputable def numTail (p : Coeff) := -(p .s)*(p .v)^2*(displacement p)^2/2-
  p .r*(location p)^3/6-p .u*(p .v)^2*(location p)^4/24-p .e*(p .v)^4*(location p)^5

noncomputable def stationarityError (p : Coeff) :=
  (-(p .r)/2+p .s*p .v/2)*displacement p*(location p+leading p)-
  p .u*(location p)^3/6-p .f*(p .v)^2*(location p)^4+
  p .r/3*p .v*(location p)^3+p .u/8*(p .v)^3*(location p)^4+
  (p .f-p .e)*(p .v)^5*(location p)^5

noncomputable def numeratorError (p : Coeff) :=
  -(p .s)*cubicShift p*(displacement p+quadraticShift p)/2-
  p .r*(leading p)^2*cubicShift p/2-p .r/6*p .v*(displacement p)^2*(location p+2*leading p)-
  p .u/24*p .v*displacement p*(location p+leading p)*((location p)^2+(leading p)^2)-
  p .e*p .v*(location p)^5

noncomputable def heightError (p : Coeff) := numeratorError p+
  leadingHeight p*displacement p+highTerms p*location p-
  p .v*(leadingHeight p*numTail p+highTerms p*(leadingHeight p+(p .v)^2*numTail p))

theorem trial_uniform (R : ℝ) : ∃ E : ℝ,1≤E ∧ ∀ p : Coeff,(∀ i,|p i|≤R) →
    |displacement p|≤E ∧ |stationarityError p|≤E ∧ |heightError p|≤E := by
  let F (p : Coeff) := max |displacement p| (max |stationarityError p| |heightError p|)
  have hF : Continuous F := by
    unfold F heightError numeratorError stationarityError numTail highTerms eighth eighthNum seventh sixth
      leadingHeight location displacement cubicShift quadraticShift leading
    fun_prop
  obtain ⟨E,hE,bd⟩ := compact_formula R F hF
  refine ⟨E,hE,fun p hp => ?_⟩
  have low : |displacement p| ≤ F p := le_max_left _ _
  have non := (abs_nonneg _).trans low
  have bound := bd p hp
  rw [abs_of_nonneg non] at bound
  exact ⟨low.trans bound,((le_max_left _ _).trans (le_max_right _ _)).trans bound,
    ((le_max_right _ _).trans (le_max_right _ _)).trans bound⟩

end GTAll.ERCenter
