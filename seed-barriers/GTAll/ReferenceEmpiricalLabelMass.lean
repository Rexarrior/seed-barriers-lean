import GTAll.OrdinaryBandBernstein
import GTAll.ConvergeBothPowers

namespace GTAll.Quenched
open MeasureTheory Finset Filter Topology GTAll.Marks
open scoped Classical

/-- Concentration of any specified threshold atom in the original graph
environment. Thresholds may have unbounded support and the atom may vary. -/
theorem original_atom_relative_tail (n N a : ℕ) (nz : 0<n)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (μ : Measure Bool) [IsProbabilityMeasure μ]
    {ε : ℝ} (ep : 0<ε) (mass : 0<ν.real {a}) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
    let q := ν.real {a}
    P.real {z | ε≤|((univ.filter (fun i : Fin n => z.1 i=a)).card:ℝ)/(n*q)-1|}≤
      2*Real.exp (-(ε^2/(2*(1+ε/3)))*(n*q)) := by
  intro P q
  let g (r : ℕ) : ℕ := if r=a then 1 else 0
  let ν' := ν.map g
  have mg := measurable_of_countable g
  letI : IsProbabilityMeasure ν' := isProbabilityMeasure_map mg.aemeasurable
  let law := measurePreserving_pi (fun _ : Fin n => ν) (fun _ => ν') (f:=fun _ => g) (fun _ => ⟨mg,rfl⟩)
  have price : ν'.real {1}=q := by
    dsimp only [ν']
    rw [map_measureReal_apply mg (measurableSet_singleton _)]
    congr 1
    ext x; by_cases h : x=a <;> simp [g,h]
  let e := ε*(n*q)
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have nq : 0<(n:ℝ)*q := mul_pos np mass
  have ep' : 0<e := mul_pos ep nq
  let E := {R : Fin n → ℕ | e≤|((univ.filter (fun i => R i=1)).card:ℝ)-n*q|}
  let D := {R : Fin n → ℕ | ε≤|((univ.filter (fun i => R i=a)).card:ℝ)/(n*q)-1|}
  have pre : (fun R : Fin n → ℕ => fun i => g (R i)) ⁻¹' E=D := by
    ext R
    have id : univ.filter (fun i => g (R i)=1)=univ.filter (fun i => R i=a) := by ext i; simp [g]
    change e≤|((univ.filter (fun i => g (R i)=1)).card:ℝ)-n*q| ↔ _
    rw [id]
    change _ ↔ ε≤|(_ : ℝ)/(n*q)-1|
    rw [show ∀ x : ℝ,x/(n*q)-1=(x-n*q)/(n*q) by intro x; field_simp,abs_div,abs_of_pos nq,le_div_iff₀ nq]
  have product : {z : (Fin n → ℕ) × (Address N (Fin n) → Bool) | ε≤|((univ.filter (fun i => z.1 i=a)).card:ℝ)/(n*q)-1|}=
      D ×ˢ Set.univ := by ext z; simp [D]
  rw [product,show P=(Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ)) from rfl,measureReal_prod_prod,measureReal_univ_eq_one,mul_one,←pre]
  rw [show (Measure.pi (fun _ : Fin n => ν)).real ((fun R => fun i => g (R i)) ⁻¹' E)=
      (Measure.pi (fun _ : Fin n => ν')).real E from congrArg ENNReal.toReal (law.measure_preimage E.to_countable.measurableSet.nullMeasurableSet)]
  have b := ordinary_count_bernstein n ν' ep'
  rw [price] at b
  apply b.trans_eq
  congr 2
  dsimp only [e]
  field_simp [nq.ne',show 2*(1+ε/3)≠0 by positivity,show 2*((n:ℝ)*q+ε*(n*q)/3)≠0 by positivity]
  ring

end GTAll.Quenched
