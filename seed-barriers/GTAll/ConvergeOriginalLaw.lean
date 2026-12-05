import GTAll.ConvergeConditionalBoth
import GTAll.OrdinarySlackScale

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical

/-- On the original independent threshold and ordinary-edge product, both
normalized power sums concentrate without conditioning. The first payment is
the probability of the count band. Uniform conditional errors pay the second. -/
theorem original_component_tails (n N : ℕ) (nz : 0<n)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (μ : Measure Bool) [IsProbabilityMeasure μ]
    {d b c t : ℝ} (cp : 0<c) (dp : 0<d) (bp : 0<b) (band : b≤c/2) (tp : 0<t)
    (edge : μ.real {true}=d/n) (label : ν.real {1}=(1-c/d)/d) (small : d^4≤(c/2)^3*n) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
    let X (j : ℕ) (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) := ordinaryPower ((graph z.2).induce {v | z.1 v=1}) j
    P.real {z | componentBias₂ n d (c/2) b c+t≤|X 2 z/n-1/c| ∨
      componentBias₃ n d (c/2) b c+t≤|X 3 z/(n*d^2)-1/c^3|}≤
      (d^3/n)/b^2+(192/(c/2)^5+61440/(c/2)^9)*(d^4/n)/t^2 := by
  let T := Measure.pi (fun _ : Fin n => ν)
  let Q := Measure.pi (fun _ : Address N (Fin n) => μ)
  let P := T.prod Q
  let Ω := (Fin n → ℕ) × (Address N (Fin n) → Bool)
  let X (j : ℕ) (z : Ω) := ordinaryPower ((graph z.2).induce {v | z.1 v=1}) j
  let D := {z : Ω | componentBias₂ n d (c/2) b c+t≤|X 2 z/n-1/c| ∨
    componentBias₃ n d (c/2) b c+t≤|X 3 z/(n*d^2)-1/c^3|}
  let m (R : Fin n → ℕ) := Fintype.card (Ordinary R)
  let index (z : Ω) : Fin (n+1) := ⟨m z.1,Nat.lt_succ_of_le (by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => z.1 i=1))⟩
  let pass (j : Fin (n+1)) := |d*(1-(j.val:ℝ)*μ.real {true})-c|≤b
  let A (j : Fin (n+1)) := {R : Fin n → ℕ | m R=j.val}
  let B := {R : Fin n → ℕ | ¬(|d*(1-(m R:ℝ)*μ.real {true})-c|≤b)}
  let v := d^3/(n:ℝ)
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have vp : 0<v := div_pos (pow_pos dp _) np
  have sp : 0<Real.sqrt v := Real.sqrt_pos.mpr vp
  have s := ordinary_slack_scale n nz ν cp.le dp (div_pos bp sp) label
  have actual (R : Fin n → ℕ) : m R=(univ.filter (fun i => R i=1)).card := Fintype.card_subtype _
  have bandP : T.real B≤v/b^2 := by
    have incl : B⊆{R | b/Real.sqrt v*Real.sqrt v≤|d*(1-((univ.filter (fun i : Fin n => R i=1)).card:ℝ)*(d/n))-c|} := by
      intro R outside
      change ¬(|d*(1-(m R:ℝ)*μ.real {true})-c|≤b) at outside
      rw [actual,edge] at outside
      simpa only [div_mul_cancel₀ _ sp.ne'] using (lt_of_not_ge outside).le
    apply ((measureReal_mono (μ:=T) incl).trans s).trans_eq
    rw [div_pow,one_div_div,Real.sq_sqrt vp.le]
  have ident (j) : index ⁻¹' {j}=A j ×ˢ (Set.univ : Set (Address N (Fin n) → Bool)) := by
    ext z
    change index z=j ↔ m z.1=j.val ∧ True
    simp only [and_true]; exact Fin.ext_iff
  have out : P.real {z | ¬pass (index z)}=T.real B := by
    have sets : {z | ¬pass (index z)}=B ×ˢ (Set.univ : Set (Address N (Fin n) → Bool)) := by
      ext z; exact ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
    rw [sets,show P=T.prod Q from rfl,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
  have each (j) (ok : pass j) (positive : 0<P.real (index ⁻¹' {j})) := by
    rw [ident,show P=T.prod Q from rfl,measureReal_prod_prod,measureReal_univ_eq_one,mul_one] at positive
    have low := (abs_le.mp ok).1
    have high := (abs_le.mp ok).2
    have h := count_atom_both_tails N j.val ν μ positive np dp (half_pos cp) cp tp edge small
      (by linarith) (by linarith) ok
    change (cond P (A j ×ˢ Set.univ)).real D≤_ at h
    rw [←ident] at h
    exact h
  have transfer := finite_count_mixture P index (fun _ => MeasurableSet.of_discrete) pass D
    (v:=(192/(c/2)^5+61440/(c/2)^9)*(d^4/n)/t^2) (by positivity) each
  rw [out] at transfer
  exact transfer.trans (add_le_add_right bandP _)

end GTAll.Quenched
