import GTAll.OrdinarySharpThird
import GTAll.OrdinaryCountPowerLaw

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform third susceptibility on the original count atom. Multiplication
by δ³ avoids dividing by m, so the empty-ordinary-set case is included. -/
theorem counted_third_relative (N m : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ]
    (happens : 0<(Measure.pi (fun _ : V => ν)).real {R | Fintype.card (Ordinary R)=m})
    (sub : (m:ℝ)*μ.real {true}<1) (tiny : μ.real {true}≤(1-(m:ℝ)*μ.real {true})^3) :
    let P := Measure.pi (fun _ : V => ν)
    let Q := Measure.pi (fun _ : Address N V => μ)
    let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
    let p := μ.real {true}
    let δ := 1-(m:ℝ)*p
    let E := ∫ z,ordinaryPower ((graph z.2).induce {v | z.1 v=1}) 3 ∂cond (P.prod Q) (A ×ˢ Set.univ)
    0≤m-δ^3*E ∧ m-δ^3*E≤3461*m*(p/δ^3) := by
  let p := μ.real {true}
  let δ := 1-(m:ℝ)*p
  let R := Measure.pi (fun _ : Address m (Fin m) => μ)
  let T (u : Fin m) := ∫ y,(ordinaryRootSize (graph y) u:ℝ)^2 ∂R
  let M := (Fintype.card V:ℝ)^3
  have law := counted_graph_power_payoff N m 2 ν μ happens id M
    (fun t ht => by simpa only [id_eq,abs_of_nonneg ht.1] using ht.2)
  simp only [id_eq] at law
  have rhs : (∫ y,ordinaryPower (graph y) 3 ∂R)=∑ u : Fin m,T u := by
    simp_rw [show (3:ℕ)=2+1 from rfl,ordinary_power_roots]
    exact integral_finset_sum _ (fun _ _ => Integrable.of_finite)
  have bound (u : Fin m) : 0≤1-δ^3*T u ∧ 1-δ^3*T u≤3461*(p/δ^3) := by
    simpa only [Fintype.card_fin,p,δ,T,R] using sharp_original_root_square u (n:=m) (by simp) μ
      (by simpa using sub) (by simpa using tiny)
  have ident : (∑ u : Fin m,(1-δ^3*T u))=(m:ℝ)-δ^3*∑ u,T u := by simp [sum_sub_distrib,mul_sum]
  have low := sum_nonneg (s:=(univ : Finset (Fin m))) (fun u _ => (bound u).1)
  have high := sum_le_sum (s:=(univ : Finset (Fin m))) (fun u _ => (bound u).2)
  dsimp only
  rw [law,rhs,←ident]
  exact ⟨low,high.trans_eq (by simp [nsmul_eq_mul]; ring)⟩

end GTAll.Quenched
