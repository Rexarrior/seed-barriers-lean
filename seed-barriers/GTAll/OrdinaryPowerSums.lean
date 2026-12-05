import GTAll.CountMomentTransfer
import GTAll.CountExpectation

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical

noncomputable def ordinaryPower {W : Type*} [Fintype W] (G : SimpleGraph W) (j : ℕ) : ℝ := by
  classical
  exact ∑ c : G.ConnectedComponent,((univ.filter (fun v => G.connectedComponentMk v=c)).card:ℝ)^j

/-- All component power sums are rooted without selecting representatives,
    including the one-vertex and empty induced graphs. -/
theorem ordinary_power_roots {W : Type*} [Fintype W] (G : SimpleGraph W) (j : ℕ) :
    ordinaryPower G (j+1)=∑ v : W,(ordinaryRootSize G v:ℝ)^j := by
  classical
  let group := G.connectedComponentMk
  let B (c : G.ConnectedComponent) := univ.filter (fun v => group v=c)
  let z (c : G.ConnectedComponent) : ℝ := (B c).card
  have eq (v : W) : z (group v)=(ordinaryRootSize G v:ℝ) := by
    have groupEq : B (group v)=univ.filter (fun w => G.Reachable v w) := by
      ext w; simp only [B,group,mem_filter,mem_univ,true_and,SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.reachable_comm
    exact congrArg (fun s : Finset W => (s.card:ℝ)) groupEq
  have partition : (∑ c : G.ConnectedComponent,∑ v∈B c,(z (group v))^j)=∑ v : W,(z (group v))^j :=
    sum_fiberwise_of_maps_to (fun u (_ : u∈(univ : Finset W)) => mem_univ (group u)) _
  calc
    _ = ∑ c : G.ConnectedComponent,∑ v∈B c,(z (group v))^j := by
      unfold ordinaryPower
      apply sum_congr rfl
      intro c _
      have same : (∑ v∈B c,(z (group v))^j)=∑ _v∈B c,(z c)^j :=
        sum_congr rfl (fun _ hv => by rw [(mem_filter.mp hv).2])
      rw [same,sum_const,nsmul_eq_mul,pow_succ']
    _ = _ := partition.trans (sum_congr rfl (fun v _ => congrArg (fun r : ℝ => r^j) (eq v)))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform finite conditional susceptibility estimates at fixed label
    set, proved by stopped physical exploration. In particular the
    absolute error in the second power sum is at most 2/delta^4. -/
theorem frozen_susceptibility_sums (N : ℕ) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (subcrit : Fintype.card (Ordinary R)*μ.real {true}<1) :
    let m : ℝ := Fintype.card (Ordinary R)
    let p := μ.real {true}
    let δ := 1-m*p
    let G (b : Address N V → Bool) := (graph b).induce {v | R v=1}
    let E (j) := ∫ b,ordinaryPower (G b) j ∂Measure.pi (fun _ : Address N V => μ)
    m/δ-E 2∈Set.Icc 0 (2/δ^4) ∧ E 3≤2*m/δ^3 := by
  let m : ℝ := Fintype.card (Ordinary R)
  let p := μ.real {true}
  let δ := 1-m*p
  let P := Measure.pi (fun _ : Address N V => μ)
  let G (b : Address N V → Bool) := (graph b).induce {v | R v=1}
  let T (u : Ordinary R) (b : Address N V → Bool) : ℝ := ordinaryRootSize (G b) u
  have per (u : Ordinary R) := induced_root_gap N R u μ subcrit
  have root (k : ℕ) : (∫ b,ordinaryPower (G b) (k+1) ∂P)=∑ u : Ordinary R,∫ b,(T u b)^k ∂P := by
    simp_rw [ordinary_power_roots]
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    rfl
  have at2 := root 1
  have at3 := root 2
  simp only [pow_one] at at2
  have diff : m/δ-(∫ b,ordinaryPower (G b) 2 ∂P)=∑ u : Ordinary R,(1/δ-(∫ b,T u b ∂P)) := by
    rw [at2,sum_sub_distrib]; simp [m,div_eq_mul_inv,nsmul_eq_mul]
  have pos : 0<δ := sub_pos.mpr subcrit
  change m/δ-(∫ b,ordinaryPower (G b) 2 ∂P)∈Set.Icc 0 _ ∧ (∫ b,ordinaryPower (G b) 3 ∂P)≤_
  rw [diff,at3]
  refine ⟨⟨sum_nonneg (fun u _ => (per u).1),?_⟩,?_⟩
  · calc
      _ ≤ ∑ _u : Ordinary R,2*p/δ^4 := sum_le_sum (fun u _ => (per u).2.1)
      _ = 2*(m*p)/δ^4 := by simp [nsmul_eq_mul,m]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [subcrit.le] : 2*(m*p)≤2) (pow_nonneg pos.le _)
  · exact (sum_le_sum (fun u _ => (per u).2.2)).trans_eq (by simp [nsmul_eq_mul,m]; ring)

end GTAll.Quenched
