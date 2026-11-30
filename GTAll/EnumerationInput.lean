import GTAll.DegreeOne

namespace GTAll.Enumeration

open Finset Filter MeasureTheory GTAll.Pairing GTAll.Clocks GTAll.GraphPorts

/-- Labelled finite degree instance. A pairing always has an even number
    of ends, and vertices with no ends are included. -/
structure PairingInstance where
  vertices : ℕ
  pairs : ℕ
  owner : Fin (2*pairs) → Fin vertices

namespace PairingInstance

def degree (d : PairingInstance) (i : Fin d.vertices) := Fintype.card (Port d.owner i)
def maximum (d : PairingInstance) := univ.sup d.degree
noncomputable def total (d : PairingInstance) : ℝ := 2*d.pairs
noncomputable def factorialSum (d : PairingInstance) (j : ℕ) : ℝ := ∑ i,((d.degree i).descFactorial j:ℝ)
noncomputable def simpleMass (d : PairingInstance) : ℝ :=
  (simpleMates d.owner).card*((Nat.doubleFactorial (2*d.pairs):ℝ)/(2*d.pairs).factorial)

end PairingInstance
open PairingInstance

theorem mass_is_probability (d : PairingInstance) {H : Type*}
    (reserve : H → Finset (Fin (2*d.pairs)) → Fin (2*d.pairs))
    (update : H → Fin (2*d.pairs) → Fin (2*d.pairs) → H)
    (valid : ∀ h S,S.Nonempty → reserve h S∈S) (h : H) :
    (clockProduct (2*d.pairs)).real (⋃ f∈simpleMates d.owner,
      {w | ∀ e∈schedule reserve update d.pairs h (priorityList (Tuple.sort w)),f e.1=e.2})=d.simpleMass := by
  classical
  exact matching_event_probability reserve update valid _ h _ rfl (fun f hf => ((mem_filter.mp hf).2).1)

theorem factorial_sum_range (d : PairingInstance) (j : ℕ) :
    d.factorialSum (j+1)∈Set.Icc 0 (d.total*(d.maximum:ℝ)^j) := by
  have total : (∑ i,d.degree i)=2*d.pairs := by
    simpa [degree] using Fintype.card_congr (Equiv.sigmaFiberEquiv d.owner)
  have bound := descending_sum d.degree d.maximum j (fun i => le_sup (mem_univ i))
  rw [total] at bound
  constructor
  · unfold factorialSum; positivity
  · unfold factorialSum PairingInstance.total; exact_mod_cast bound

/-- External McKay–Wormald Lemma 5.1 on a sequence of concrete pairing spaces. -/
def Expanded (D : ℕ → PairingInstance) : Prop := ∃ C : ℝ,0≤C ∧ ∀ᶠ i in atTop,
    ∃ ε : ℝ,|ε|≤C*((D i).maximum:ℝ)^3/(D i).total ∧
    (D i).simpleMass=Real.exp (mwExponent (D i).total ((D i).factorialSum 2) ((D i).factorialSum 3)+ε)

/-- Complete source statement of the external input, recorded as an unproved
    predicate. A proof of this proposition would remove the enumeration dependency. -/
def McKayWormald51 : Prop := ∀ (D : ℕ → PairingInstance),
    (∀ᶠ i in atTop,1≤(D i).maximum) →
    Tendsto (fun i => ((D i).maximum:ℝ)^3/(D i).total) atTop (nhds 0) → Expanded D

/-- Asymptotic implication on the true probability of a simple pairing.
    The external premise is named in the theorem type. -/
theorem simplicity_from_expansion (D : ℕ → PairingInstance)
    (positive : ∀ᶠ i in atTop,0<(D i).total ∧ 1≤(D i).maximum) (external : Expanded D) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ i in atTop,
      let d := D i
      let ν := d.factorialSum 2/d.total
      |Real.log d.simpleMass+ν/2+ν^2/4|≤C*(d.maximum:ℝ)^4/d.total := by
  obtain ⟨C,hC,exp⟩ := external
  refine ⟨C+11/12,by linarith,?_⟩
  filter_upwards [positive,exp] with i hp hi
  obtain ⟨ε,err,formula⟩ := hi
  have h := expanded_log_error hp.1 (show (1:ℝ)≤(D i).maximum by exact_mod_cast hp.2)
    (by simpa only [pow_one] using factorial_sum_range (D i) 1) (factorial_sum_range (D i) 2)
    hC (by simpa only [mul_div_assoc] using err) formula
  simpa only [mul_div_assoc] using h

end GTAll.Enumeration
