import GTAll.PhysicalSigns

namespace GTAll.ClockMargins
open Finset Set GTAll.Clocks
set_option autoImplicit false

structure Window where
  zone : Zone
  base : ℝ
  left : ℝ
  right : ℝ

noncomputable def startWindow (x : ℝ) : Window := ⟨.early,0,0,clockTime x⟩
noncomputable def lastWindow (x β : ℝ) : Window := ⟨.late,0,clockTime x,clockTime β⟩
noncomputable def middleWindow (x b : ℝ) (j : ℕ) : Window :=
  let s := x*2^j
  ⟨.middle,s,clockTime (min s b),clockTime (min (2*s) b)⟩

/-- Every clock time up to the common horizon belongs to one deterministic tile
    whose lower endpoint in exposure coordinates is no larger than the test.
    The last middle interval may be truncated. -/
theorem window_cover {x b β : ℝ} (xp : 0<x) (xb : x≤b) (bb : b≤β) (b1 : β<1) :
    let J := ⌊Real.log (β/x)/Real.log 2⌋₊+1
    ∀ u∈Set.Icc 0 (clockTime β),
      (u∈Set.Icc (startWindow x).left (startWindow x).right ∧ hitProb u≤x) ∨
      (∃ j : Fin J,u∈Set.Icc (middleWindow x b j).left (middleWindow x b j).right ∧
        (middleWindow x b j).base≤hitProb u ∧ x≤hitProb u ∧ hitProb u≤b) ∨
      (u∈Set.Icc (lastWindow b β).left (lastWindow b β).right ∧ b≤hitProb u) := by
  dsimp only
  intro u hu
  have time := clock_time_hit hu.1
  have h : hitProb u≤β := by
    by_contra! q
    have lt := neg_lt_neg (Real.log_lt_log (sub_pos.mpr time.1.2) (sub_lt_sub_left q 1))
    change clockTime β<clockTime (hitProb u) at lt
    rw [time.2] at lt
    exact (not_lt_of_ge hu.2) lt
  by_cases early : hitProb u≤x
  · exact Or.inl ⟨⟨hu.1,time.2 ▸ clock_mono early (xb.trans_lt (bb.trans_lt b1))⟩,early⟩
  by_cases late : b≤hitProb u
  · exact Or.inr (Or.inr ⟨⟨time.2 ▸ clock_mono late time.1.2,hu.2⟩,late⟩)
  have zx := (lt_of_not_ge early).le
  have zb := (lt_of_not_ge late).le
  obtain ⟨j,hj,lo,hi⟩ := dyadic_rank_cap xp (β:=β) (hitProb u) ⟨zx,h⟩
  have high : hitProb u≤2*(x*2^j) := by rw [pow_succ] at hi; linarith
  have low := clock_mono ((min_le_left _ b).trans lo) time.1.2
  have both := clock_mono (le_min high zb) ((min_le_right _ _).trans_lt (bb.trans_lt b1))
  exact Or.inr (Or.inl ⟨⟨j,hj⟩,⟨time.2 ▸ low,time.2 ▸ both⟩,lo,zx,zb⟩)

theorem window_tile {L β d ε n : ℝ} (lp : 0<L) (dp : 0<d) (ep : 0<ε)
    (xb : L/d^3≤ε/d) (bb : ε/d≤β) (b1 : β<1) :
    let x := L/d^3
    let b := ε/d
    (let w := startWindow x; Tile w.zone L β n d w.base w.left w.right) ∧
    (let w := lastWindow b β; Tile w.zone L β n d w.base w.left w.right) ∧
    ∀ j,let w := middleWindow x b j; Tile w.zone L β n d w.base w.left w.right := by
  let x := L/d^3
  let b := ε/d
  have xp : 0<x := by dsimp [x]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have start := clock_inverse xp.le (xb.trans bb) b1
  have endpt := clock_inverse bp.le bb b1
  have mo := clock_mono bb b1
  dsimp only; refine ⟨⟨le_rfl,start.1,clock_mono (xb.trans bb) b1,rfl,start.2.1.le⟩,⟨endpt.1,mo,le_rfl,True.intro⟩,?_⟩
  intro j
  let s := x*2^j
  have sp : 0<s := by dsimp [s]; positivity
  have lo : 0≤min s b := le_min sp.le bp.le
  have hi : 0≤min (2*s) b := le_min (by positivity) bp.le
  have last : min (2*s) b≤β := (min_le_right _ _).trans bb
  have low := clock_inverse lo ((min_le_right _ _).trans bb) b1
  have high := clock_inverse hi last b1
  have order := clock_mono (min_le_min_right b (by linarith : s≤2*s)) (last.trans_lt b1)
  refine ⟨low.1,order,clock_mono last b1,?_,high.2.1.le.trans (min_le_left _ _)⟩
  exact le_mul_of_one_le_right xp.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))

end GTAll.ClockMargins
