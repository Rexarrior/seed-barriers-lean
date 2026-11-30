import GTAll.AnnealedFirstMaximizer

namespace GTAll.ERCenter
open Finset

/-- Pathwise reduction of the early minimum to the noise at one physical
rank. The two deterministic errors are the shifted-budget error and the
local oscillation. The outer interval only uses a global noise envelope. -/
theorem early_minimum_sandwich (H k : ℕ) (strip : ℕ → Prop)
    (mean shift noise : ℕ → ℝ) (target D E G : ℝ) (hk : k≤H)
    (center : mean k=0) (non : ∀ t≤H,0≤mean t) (ep : 0≤E)
    (shifted : ∀ t≤H,|shift t-target|≤D)
    (global : ∀ t≤H,|noise t|≤G)
    (localOsc : ∀ t≤H,strip t → |noise t-noise k|≤E)
    (outer : ∀ t≤H,¬strip t → 2*G≤mean t) :
    let f t := mean t+shift t+noise t
    ∃ j≤H,(∀ t≤H,f j≤f t) ∧ |f j-(target+noise k)|≤D+E := by
  intro f
  obtain ⟨j,hj,best⟩ := (range (H+1)).exists_min_image f ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  have jh := Nat.le_of_lt_succ (mem_range.mp hj)
  have le (t) (ht : t≤H) : f j≤f t := best t (mem_range.mpr (Nat.lt_succ_of_le ht))
  refine ⟨j,jh,le,abs_le.mpr ⟨?_,?_⟩⟩
  · have sh := (abs_le.mp (shifted j jh)).1
    by_cases inside : strip j
    · dsimp only [f]
      linarith only [sh,non j jh,(abs_le.mp (localOsc j jh inside)).1]
    · have lo := (abs_le.mp (global j jh)).1
      have hi := (abs_le.mp (global k hk)).2
      dsimp only [f]
      linarith only [lo,hi,outer j jh inside,sh,ep]
  · have bound := le k hk
    dsimp only [f] at bound ⊢
    rw [center,zero_add] at bound
    linarith only [bound,(abs_le.mp (shifted k hk)).2,ep]

/-- The exact floor error in the mean shift whenever the manuscript's
shifted real budget is nonnegative. -/
theorem actual_mean_shift_error {C w x Q : ℝ} (budget : 0≤C+x*w) (q0 : 0≤Q) (q1 : Q≤1) :
    |((⌊C+x*w⌋₊:ℝ)-C)*(1-Q)-x*w|≤1+|x*w| *Q := by
  let a : ℝ := ⌊C+x*w⌋₊
  have upper : a≤C+x*w := Nat.floor_le budget
  have lower : C+x*w<a+1 := Nat.lt_floor_add_one _
  have err : |a-(C+x*w)|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  change |(a-C)*(1-Q)-x*w|≤_
  rw [show (a-C)*(1-Q)-x*w=(a-(C+x*w))*(1-Q)-x*w*Q by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr q1),abs_mul,abs_of_nonneg q0]
  exact add_le_add_right ((mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ q0)).trans err) _

end GTAll.ERCenter
