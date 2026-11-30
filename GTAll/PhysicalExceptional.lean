import GTAll.ForcedEdgeLaw
import GTAll.ServiceCoordinates
import GTAll.CubeProbability
import Mathlib.Data.Sym.Card

namespace GTAll.Energy

open Finset MeasureTheory GTAll.Revealment GTAll.Service
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Probability of failure on the joint original edge and delay space, with
    the seed set and the entire initial environment fixed. -/
theorem cap_slices {p : ℝ} (hp : 0<p) (h1 : p<1) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (failure : Set (Bits ι × Ω)) (meas : MeasurableSet failure) :
    ((cube (fun _ => p) (fun _ => ⟨hp,h1⟩)).prod μ).real failure =
      GTAll.Revealment.expect (fun _ => p) (fun b => μ.real {z | (b,z)∈failure}) := by
  rw [←cube_integral (fun _ => p) (fun _ => ⟨hp,h1⟩),measureReal_def,Measure.prod_apply meas]
  symm
  exact integral_toReal (measurable_of_countable _).aemeasurable (.of_forall fun b => measure_lt_top _ _)

/-- Summing the contribution lost at upper cap failure, after integration in
    the actual delay vector, requires only the joint physical cap bound. -/
theorem joint_cap_cost {p η : ℝ} (hp : 0<p) (h1 : p<1) (n : ℕ) (edges : Finset ι)
    (count : 2*(edges.card:ℝ)≤(n:ℝ)^2) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (failure : Set (Bits ι × Ω)) (meas : MeasurableSet failure)
    (cap : ((cube (fun _ => p) (fun _ => ⟨hp,h1⟩)).prod μ).real failure ≤ η) :
    (∑ i ∈ edges,4*(p*(1-p))*GTAll.Revealment.expect (fun _ => p)
      (fun b => μ.real {z | (Function.update b i true,z)∈failure})) ≤ 2*(n:ℝ)^2*η := by
  let f (b : Bits ι) := μ.real {z | (b,z)∈failure}
  have budget : GTAll.Revealment.expect (fun _ => p) f ≤ η := (cap_slices hp h1 μ failure meas).symm.le.trans cap
  exact forced_exceptional_cost hp h1 n edges count f (fun _ => measureReal_nonneg) budget

theorem original_edge_count {V : Type*} [Fintype V] [LinearOrder V] (slow : Finset V) :
    2*((randomEdges slow).card:ℝ) ≤ (Fintype.card V:ℝ)^2 := by
  classical
  let f : {e // e∈randomEdges slow} ↪ {e : Sym2 V // ¬e.IsDiag} :=
    ⟨fun e => ⟨e.1,(mem_filter.mp e.2).2.1⟩,fun u v h => Subtype.ext (congrArg (fun x : {e : Sym2 V // ¬e.IsDiag} => x.val) h)⟩
  have cards := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_coe,Sym2.card_subtype_not_diag] at cards
  have pair : 2*(Fintype.card V).choose 2 ≤ (Fintype.card V)^2 := by
    cases Fintype.card V with
    | zero => simp
    | succ n =>
      have eq := Nat.succ_mul_choose_eq n 1
      simp only [Nat.choose_one_right] at eq
      nlinarith
  exact_mod_cast (Nat.mul_le_mul_left 2 cards).trans pair

/-- The exceptional estimate directly on the manuscript's coordinate type,
    with an arbitrary independent distribution for the numerical delays.
    The failure event and its joint physical probability are fixed at this
    exact seed set. -/
theorem original_joint_cap_cost {V : Type*} [Fintype V] [LinearOrder V] (slow : Finset V)
    {p η : ℝ} (hp : 0<p) (h1 : p<1) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (failure : Set (Bits {e // e∈randomEdges slow} × Ω)) (meas : MeasurableSet failure)
    (cap : ((cube (fun _ => p) (fun _ => ⟨hp,h1⟩)).prod μ).real failure≤η) :
    (∑ i : {e // e∈randomEdges slow},4*(p*(1-p))*GTAll.Revealment.expect (fun _ => p)
      (fun b => μ.real {z | (Function.update b i true,z)∈failure})) ≤
      2*(Fintype.card V:ℝ)^2*η := by
  apply joint_cap_cost hp h1 (Fintype.card V) univ _ μ failure meas cap
  simpa using original_edge_count slow

end GTAll.Energy
