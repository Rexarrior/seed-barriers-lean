import GTAll.EnumerationTwoSidedSimplicity
import GTAll.EnumerationUniformPhysicalMass
namespace GTAll.Enumeration
open Finset Filter MeasureTheory Real GTAll.Pairing GTAll.Clocks GTAll.ClockQueue GTAll.GraphPorts
open scoped Classical Topology
set_option maxHeartbeats 1500000

private theorem uniform_mass_card_ratio {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (A : Set α) :
    (PMF.uniformOfFintype α).toMeasure.real A=(Nat.card A:ℝ)/Nat.card α := by
  classical
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply A MeasurableSet.of_discrete,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast,Nat.card_eq_fintype_card]

private theorem physical_log_bound_by_port_card {E V : Type*} [Fintype E] [LinearOrder E]
    [Fintype V] [LinearOrder V] [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) {Δ : ℕ} (one : 1≤Δ)
    (maximum : ∀ v,Nat.card (Port owner v)≤Δ) (sparse : 2560*Δ^2≤Fintype.card E) :
    let L := (Fintype.card E:ℝ)
    let ν := (∑ v : V,((Nat.card (Port owner v)).descFactorial 2:ℝ))/L
    let p := (Nat.card {f : Perfect E // SimpleEnds owner f.val}:ℝ)/Nat.card (Perfect E)
    0<p ∧ |log p+ν/2+ν^2/4|≤2022*(Δ:ℝ)^4/L := by
  have dv (v : V) : Fintype.card (Port owner v)=Nat.card (Port owner v) := Nat.card_eq_fintype_card.symm
  simpa only [dv,uniform_mass_card_ratio] using original_pairing_two_sided_log_error owner one
    (fun v => (dv v).trans_le (maximum v)) sparse

/-- The physical normalization of the finite uniform perfect matching,
including the actual factorial denominator of the labelled residual list. -/
theorem uniform_original_simplicity_log_bound (D : PairingInstance) (one : 1≤D.maximum)
    (sparse : 2560*D.maximum^2≤2*D.pairs) :
    let ν := D.factorialSum 2/D.total
    0<D.simpleMass ∧ |log D.simpleMass+ν/2+ν^2/4|≤2022*(D.maximum:ℝ)^4/D.total := by
  intro ν
  let E := Fin (2*D.pairs)
  have sq := Nat.one_le_pow 2 _ one
  have k : 0<D.pairs := by omega
  haveI : Nonempty E := ⟨⟨0,by omega⟩⟩
  haveI : Nonempty (Perfect E) := ⟨⟨_,(output_is_pairing D.owner (fun _ => 1) ∅ D.pairs rfl (fun _ => 1)).1⟩⟩
  letI : MeasurableSpace (Perfect E) := ⊤
  haveI : DiscreteMeasurableSpace (Perfect E) := ⟨fun _ => trivial⟩
  let A := {f : Perfect E | SimpleEnds D.owner f.val}
  have mass : (PMF.uniformOfFintype (Perfect E)).toMeasure.real A=D.simpleMass :=
    uniform_pairing_mass_is_labelled_count D k
  have dv (v : Fin D.vertices) : Nat.card (Port D.owner v)=D.degree v := by
    simp only [PairingInstance.degree,←Nat.card_eq_fintype_card]
  have raw := physical_log_bound_by_port_card D.owner one
    (fun v => (dv v).trans_le (le_sup (mem_univ v))) (by simpa using sparse)
  rw [uniform_mass_card_ratio] at mass
  change (Nat.card {f : Perfect (Fin (2*D.pairs)) // SimpleEnds D.owner f.val}:ℝ) /
    Nat.card (Perfect (Fin (2*D.pairs)))=D.simpleMass at mass
  rw [←mass]
  simpa only [ν,PairingInstance.factorialSum,dv,PairingInstance.total,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] using raw

/-- Lemma on the uniform residual pairing, for every sequence with Δ≥1
and Δ³=o(L). Both leading terms and the O(Δ⁴/L) error are derived
without a separate enumeration-expansion hypothesis. -/
theorem original_residual_simplicity_logarithm (D : ℕ → PairingInstance) (mx : ∀ᶠ i in atTop,1≤(D i).maximum)
    (growth : Tendsto (fun i => ((D i).maximum:ℝ)^3/(D i).total) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      let d := D i
      let ν := d.factorialSum 2/d.total
      0<d.simpleMass ∧ |log d.simpleMass+ν/2+ν^2/4|≤2022*(d.maximum:ℝ)^4/d.total := by
  have lim := growth.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2560))
  filter_upwards [enumeration_regime D mx growth,lim] with i band gap
  let a := D i
  have h := (div_lt_iff₀ band.1).mp gap
  have m : 1≤(a.maximum:ℝ) := by exact_mod_cast band.2.1
  have cmp := pow_le_pow_right₀ m (by decide : 2≤3)
  change (a.maximum:ℝ)^3<1/2560*a.total at h
  have size : 2560*(a.maximum:ℝ)^2≤a.total := by linarith only [cmp,h]
  apply uniform_original_simplicity_log_bound a band.2.1
  unfold PairingInstance.total at size
  exact_mod_cast size
end GTAll.Enumeration
