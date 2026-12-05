import GTAll.WeightedRecordTower

namespace GTAll.Energy
open Finset GTAll.Revealment
open Classical

/-- The physical Bernoulli cube gives positive probability to every
    attained trace event, including when a coordinate is forced by the
    simulator and never read. -/
theorem attained_trace_mass {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
    {p : ℝ} (hp : 0<p) (h1 : p<1) (tag : Bits ι → τ) (x : Bits ι) :
    0<GTAll.Revealment.expect (fun _ => p) (fun y => if tag y=tag x then (1:ℝ) else 0) := by
  have pos (y : Bits ι) : 0<mass (fun _ => p) y := by
    apply prod_pos; intro i _
    cases h : y i <;> simp [weight,hp,sub_pos.mpr h1]
  have part : ∀ y : Bits ι,0≤mass (fun _ => p) y*(if tag y=tag x then (1:ℝ) else 0) := by
    intro y; split <;> simp [(pos y).le]
  apply lt_of_lt_of_le (pos x)
  simpa [GTAll.Revealment.expect] using single_le_sum (fun y _ => part y) (mem_univ x)

/-- For an equality test the event quotient used in the physical
    isometry is exactly the explicit expectation on that trace fiber. -/
theorem event_mean_on_atom {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
    (p : ℝ) (tag : Bits ι → τ) (f : Bits ι → ℝ) (t : τ) :
    GTAll.Revealment.expect (fun _ => p) (fun x => if tag x=t then f x else 0) /
      GTAll.Revealment.expect (fun _ => p) (fun x => if tag x=t then (1:ℝ) else 0)=
      weightedFiber tag (mass (fun _ => p)) f t := by
  unfold GTAll.Revealment.expect weightedFiber
  simp only [Finset.sum_filter, mul_ite,mul_zero,mul_one]

end GTAll.Energy
