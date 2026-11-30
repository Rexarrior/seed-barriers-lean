import GTAll.ModelCountScales
import GTAll.ConvergeBandMeans
import GTAll.ConvergeCountMixture

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def componentBias₂ (n d a b c : ℝ) := 2/a^4*(d^4/n)+2*c/(d*a)+b/(a*c)
noncomputable def componentBias₃ (n d a b c : ℝ) := 3461/a^6*(d^4/n)+2*c/(d*a^3)+7*c^2*b/(a^3*c^3)

/-- A single count atom pays the two normalized deviations jointly, with an
explicit variance charge of order d⁴/n. -/
theorem count_atom_both_tails (N m : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ] (happens : 0<(Measure.pi (fun _ : V => ν)).real {R | Fintype.card (Ordinary R)=m})
    {n d a b c t : ℝ} (np : 0<n) (dp : 0<d) (ap : 0<a) (cp : 0<c) (tp : 0<t)
    (edge : μ.real {true}=d/n) (small : d^4≤a^3*n)
    (low : a≤d*(1-(m:ℝ)*μ.real {true})) (high : d*(1-(m:ℝ)*μ.real {true})≤2*c)
    (band : |d*(1-(m:ℝ)*μ.real {true})-c|≤b) :
    let P := (Measure.pi (fun _ : V => ν)).prod (Measure.pi (fun _ : Address N V => μ))
    let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
    let X (j : ℕ) (z : (V → ℕ) × (Address N V → Bool)) := ordinaryPower ((graph z.2).induce {v | z.1 v=1}) j
    (cond P (A ×ˢ Set.univ)).real {z | componentBias₂ n d a b c+t≤|X 2 z/n-1/c| ∨
      componentBias₃ n d a b c+t≤|X 3 z/(n*d^2)-1/c^3|}≤(192/a^5+61440/a^9)*(d^4/n)/t^2 := by
  let P := (Measure.pi (fun _ : V => ν)).prod (Measure.pi (fun _ : Address N V => μ))
  let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
  let Q := cond P (A ×ˢ Set.univ)
  let X (j : ℕ) (z : (V → ℕ) × (Address N V → Bool)) := ordinaryPower ((graph z.2).induce {v | z.1 v=1}) j
  let δ := 1-(m:ℝ)*μ.real {true}
  have gap : a/d≤δ := (div_le_iff₀' dp).mpr low
  have posδ : 0<δ := (div_pos ap dp).trans_le gap
  have h := original_count_scales N m ν μ happens np dp ap edge gap small
  have means := conditional_band_centers np dp cp ap posδ (Nat.cast_nonneg m) (by rw [←edge]) low high band h.1 h.2.1
  have bounds (j : ℕ) : MemLp (X (j+1)) 2 Q := by
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable ((Fintype.card V:ℝ)^(j+1))
    apply Filter.Eventually.of_forall
    intro z
    have r := ordinary_power_range ((graph z.2).induce {v | z.1 v=1}) j
    rw [Real.norm_eq_abs,abs_of_nonneg r.1]
    exact r.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_subtype_le (fun v => z.1 v=1)) _)
  have v₂ : variance (X 2) Q≤(192/a^5*(d^4/n))*n^2 := h.2.2.1.trans_eq (by field_simp; ring)
  have v₃ : variance (X 3) Q≤(61440/a^9*(d^4/n))*(n*d^2)^2 := h.2.2.2.1.trans_eq (by field_simp; ring)
  have tail₂ := scaled_count_chebyshev Q (X 2) (bounds 1) np tp means.1 v₂
  have tail₃ := scaled_count_chebyshev Q (X 3) (bounds 2) (mul_pos np (pow_pos dp _)) tp means.2 v₃
  let L := {z | componentBias₂ n d a b c+t≤|X 2 z/n-1/c|}
  let H := {z | componentBias₃ n d a b c+t≤|X 3 z/(n*d^2)-1/c^3|}
  change Q.real (L∪H)≤_
  exact (measureReal_union_le L H).trans ((add_le_add tail₂ tail₃).trans_eq (by ring))

end GTAll.Quenched
