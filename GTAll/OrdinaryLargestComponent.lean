import GTAll.InducedGraphEvents
import GTAll.OrdinaryComponentTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def ordinaryRootSize {W : Type*} [Fintype W] (G : SimpleGraph W) (u : W) : ℕ := by
  classical
  exact (univ.filter (fun v => G.Reachable u v)).card

private theorem size_eq {W : Type*} [Fintype W] (G : SimpleGraph W) (u : W) [DecidablePred (G.Reachable u)] :
    ordinaryRootSize G u=(univ.filter (fun v => G.Reachable u v)).card := by
  unfold ordinaryRootSize
  apply congrArg Finset.card
  ext v; simp only [mem_filter,mem_univ,true_and]

/-- Uniform over frozen label sets, finite n and subcritical edge
    probabilities. A union bound over actual ordinary roots gives the
    threshold for the largest component without a tree assumption. -/
theorem largest_ordinary_tail (j k : ℕ) (hk : 0<k) (R : V → ℕ)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (subcrit : Fintype.card (Ordinary R)*μ.real {true}<1) :
    let m := Fintype.card (Ordinary R)
    let G (b : Address j V → Bool) := (graph b).induce {v | R v=1}
    (Measure.pi (fun _ : Address j V => μ)).real {b | ∃ u : Ordinary R,k<ordinaryRootSize (G b) u}≤
      2*m*Real.exp (-((k:ℝ)*(1-m*μ.real {true})^2/2)) := by
  let m := Fintype.card (Ordinary R)
  let event (G : SimpleGraph (Ordinary R)) := ∃ u : Ordinary R,k<ordinaryRootSize G u
  let Q := Measure.pi (fun _ : Address m (Ordinary R) => μ)
  have law := induced_event_law j m R μ event
  have union : {b : Address m (Ordinary R) → Bool | event (graph b)}=
      ⋃ u : Ordinary R,{b | k<ordinaryRootSize (graph b) u} := by
    ext b; simp only [Set.mem_iUnion,Set.mem_setOf_eq,event]
  change (Measure.pi (fun _ : Address j V => μ)).real {b | event ((graph b).induce {v | R v=1})}≤_
  rw [law,union]
  apply (measureReal_iUnion_fintype_le _).trans
  by_cases h : k≤m
  · have tail (u : Ordinary R) : Q.real {b | k<ordinaryRootSize (graph b) u}≤
          2*Real.exp (-((k:ℝ)*(1-m*μ.real {true})^2/2)) := by
      have eq : {b : Address m (Ordinary R) → Bool | k<ordinaryRootSize (graph b) u}=
          {b | k<(univ.filter (fun v => (graph b).Reachable u v)).card} := by
        ext b; exact Iff.of_eq (congrArg (fun z => k<z) (size_eq (graph b) u))
      rw [eq]; exact root_component_tail m k le_rfl h hk u μ subcrit
    exact (sum_le_sum (fun u _ => tail u)).trans_eq
      (by simp [m,nsmul_eq_mul]; ring)
  · have empty (u : Ordinary R) : {b : Address m (Ordinary R) → Bool | k<ordinaryRootSize (graph b) u}=∅ := by
      ext b; simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      rw [size_eq]
      exact not_lt_of_ge (le_trans (card_le_univ _) (le_of_not_ge h))
    simp only [empty,measureReal_empty,sum_const_zero]
    positivity

/-- An explicit size cutoff for the polynomial tail n^(-A), uniform for
    every frozen environment having 1-mp ≥ a/d. The factor n covers the
    choice of the root. -/
theorem ordinary_size_log_tail (j k n : ℕ) (hk : 0<k) (hn : 1≤n) (R : V → ℕ)
    (μ : Measure Bool) [IsProbabilityMeasure μ] {A a d : ℝ}
    (ap : 0<a) (dp : 0<d) (count : Fintype.card (Ordinary R)≤n)
    (gap : a/d≤1-Fintype.card (Ordinary R)*μ.real {true})
    (cutoff : 2*(A+1)*Real.log n≤(k:ℝ)*(a/d)^2) :
    let G (b : Address j V → Bool) := (graph b).induce {v | R v=1}
    (Measure.pi (fun _ : Address j V => μ)).real {b | ∃ u : Ordinary R,k<ordinaryRootSize (G b) u}≤
      2*(n:ℝ)^(-A) := by
  let m : ℝ := Fintype.card (Ordinary R)
  let δ := 1-m*μ.real {true}
  have pos : 0<δ := (div_pos ap dp).trans_le gap
  have c : m*μ.real {true}<1 := sub_pos.mp pos
  have major := largest_ordinary_tail j k hk R μ c
  have kpos : 0≤(k:ℝ) := Nat.cast_nonneg _
  have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ap.le dp.le) gap 2) kpos
  have exponent : -((k:ℝ)*δ^2/2)≤-(A+1)*Real.log n := by linarith
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have bound : m≤(n:ℝ) := by dsimp only [m]; exact_mod_cast count
  apply major.trans
  calc
    _ ≤ 2*(n:ℝ)*Real.exp (-(A+1)*Real.log n) := mul_le_mul
      (by linarith only [bound]) (Real.exp_le_exp.mpr exponent) (Real.exp_pos _).le (by positivity)
    _ = 2*(n:ℝ)^(-A) := by
      rw [mul_comm (-(A+1)),←Real.rpow_def_of_pos np,mul_assoc]
      congr 1
      calc
        _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(A+1)) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add np]; ring_nf

end GTAll.Quenched
