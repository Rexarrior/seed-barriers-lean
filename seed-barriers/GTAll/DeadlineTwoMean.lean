import GTAll.DeadlineMarkRows
import GTAll.TwoBirthApprox

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks GTAll.Revealment Set
open Classical

/-- The centering in the Bernstein estimate is precisely the number
of unseeded threshold-two rows times the manuscript's finite binomial
tail P₂(r), including the first two ranks. -/
theorem deadline_two_mean {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (L seed : Finset V) (q : V → ℕ) (two : ∀ v∈L \ seed,q v=2)
    (r : ℕ) (room : r≤n) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let ν := cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩)
    let P := Measure.pi (fun _ : V => ν)
    (∫ x,((bornOutside L seed q n x r).card:ℝ) ∂P)=((L \ seed).card:ℝ)*twoBirth p r := by
  let T := L \ seed
  let μ := coin p h1.le
  let ν := cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩)
  let P := Measure.pi (fun _ : V => ν)
  let E (v : V) := {x : V → Bits (Fin n) | 2≤rowCount r (x v)}
  have prob (v : V) : P.real (E v)=twoBirth p r := by
    have coord := GTAll.Clocks.coordinate_law (fun _ : V => ν) v
    have eq : P.map (Function.eval v)=ν := coord.map_eq
    have mapped : P.map (fun x => rowCount r (x v))=binomLaw (Fin r) μ := by
      rw [show (fun x : V → Bits (Fin n) => rowCount r (x v))=rowCount r ∘ Function.eval v from rfl,
        ←Measure.map_map (measurable_of_countable _) coord.measurable,eq]
      exact row_count_law μ r room
    change P.real ((fun x : V → Bits (Fin n) => rowCount r (x v)) ⁻¹' {a : ℕ | 2≤a})=_
    rw [←map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,mapped,two_birth_law]
    have atom : μ.real {true}=p := coin_atom p hp.le h1.le true
    rw [atom]
  have count (x : V → Bits (Fin n)) : ((bornOutside L seed q n x r).card:ℝ)=
      ∑ v∈T,(E v).indicator (fun _ => (1:ℝ)) x := by
    calc
      _ = ((T.filter (fun v => x∈E v)).card:ℝ) := by
        apply congrArg (fun s : Finset V => (s.card:ℝ))
        apply Finset.filter_congr
        intro v mem
        rw [two v mem]; rfl
      _ = ∑ v∈T,if x∈E v then (1:ℝ) else 0 := natCast_card_filter _ _
      _ = _ := by apply sum_congr rfl; intro v _; by_cases hx : x∈E v <;> simp [Set.indicator_apply,hx]
  change (∫ x,((bornOutside L seed q n x r).card:ℝ) ∂P)=(T.card:ℝ)*twoBirth p r
  simp_rw [count]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  simp only [integral_indicator MeasurableSet.of_discrete,setIntegral_const,smul_eq_mul,mul_one,prob,
    sum_const,nsmul_eq_mul]

end GTAll.Quenched
