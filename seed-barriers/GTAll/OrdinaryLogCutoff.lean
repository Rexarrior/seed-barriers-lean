import GTAll.OrdinaryLargestComponent

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exact real-valued manuscript cutoff, with the floor absorbed
    uniformly once the cutoff exceeds two. No assumption on the fourth
    moment, susceptibility expansion or maximal component is used. -/
theorem ordinary_log_cutoff (j n : ℕ) (hn : 1≤n) (R : V → ℕ)
    (μ : Measure Bool) [IsProbabilityMeasure μ] {A a d : ℝ}
    (ap : 0<a) (dp : 0<d) (count : Fintype.card (Ordinary R)≤n)
    (gap : a/d≤1-Fintype.card (Ordinary R)*μ.real {true})
    (enough : 2≤(4*(A+1)/a^2)*d^2*Real.log n) :
    let G (b : Address j V → Bool) := (graph b).induce {v | R v=1}
    let cap := (4*(A+1)/a^2)*d^2*Real.log n
    (Measure.pi (fun _ : Address j V => μ)).real {b | ∃ u : Ordinary R,
      cap<(ordinaryRootSize (G b) u:ℝ)}≤2*(n:ℝ)^(-A) := by
  let cap := (4*(A+1)/a^2)*d^2*Real.log n
  let k := ⌊cap⌋₊
  have above : cap<(k:ℝ)+1 := Nat.lt_floor_add_one cap
  have floor : (k:ℝ)≤cap := Nat.floor_le (by dsimp [cap]; linarith only [enough])
  have cap2 : 2≤cap := enough
  have hk : 0<k := by
    by_contra! zero
    have cast : (k:ℝ)=0 := by exact_mod_cast (Nat.le_zero.mp zero)
    linarith
  have scale : 2*(A+1)*Real.log n=cap/2*(a/d)^2 := by dsimp [cap]; field_simp; ring
  have cut : 2*(A+1)*Real.log n≤k*(a/d)^2 := by
    rw [scale]; exact mul_le_mul_of_nonneg_right (by linarith only [above,cap2]) (sq_nonneg _)
  have result := ordinary_size_log_tail j k n hk hn R μ ap dp count gap cut
  apply le_trans _ result
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro b ⟨u,large⟩
  refine ⟨u,?_⟩
  have strict := floor.trans_lt large
  exact_mod_cast strict

end GTAll.Quenched
