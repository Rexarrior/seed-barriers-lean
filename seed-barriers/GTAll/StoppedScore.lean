import GTAll.SegmentTilt

namespace GTAll.Clocks

open Set

noncomputable def stoppedPoint (stop : ℕ → Set ℝ) (deadline : ℕ → ℝ → ℝ) : (k : ℕ) → ℝ → TimeTrace k → ℕ × ℝ
  | 0,t,_ => (0,t)
  | k+1,t,path => by
    classical
    let s := path.2.1
    exact if t∈stop (k+1) then (k+1,t) else if s∈Ioc 0 (deadline k t) then
      stoppedPoint stop deadline k (t+s) path.2.2 else (k+1,t+deadline k t)

noncomputable def queueScore (M : ℝ) (k : ℕ) (t : ℝ) :=
  Real.exp (2*t)*((endCount k:ℝ)-1)-(M-1)

theorem stop_time_bounds (stop : ℕ → Set ℝ) (deadline : ℕ → ℝ → ℝ) {r : ℝ}
    (nonneg : ∀ k t,0≤deadline k t) (cap : ∀ k t,t≤r → t+deadline k t≤r)
    (k : ℕ) {t : ℝ} (tr : t≤r) (path : TimeTrace k) :
    (stoppedPoint stop deadline k t path).2∈Icc t r := by
  classical
  induction k generalizing t with
  | zero => exact ⟨le_rfl,tr⟩
  | succ k ih =>
    by_cases done : t∈stop (k+1)
    · simpa [stoppedPoint,done] using tr
    by_cases hit : path.2.1∈Ioc 0 (deadline k t)
    · have htr : t+path.2.1≤r := (add_le_add_left hit.2 t).trans (cap k t tr)
      have rec := ih htr path.2.2
      simp only [stoppedPoint,done,if_false,hit,if_true]
      exact ⟨(le_add_of_nonneg_right hit.1.le).trans rec.1,rec.2⟩
    · simp only [stoppedPoint,done,hit,if_false]
      exact ⟨le_add_of_nonneg_right (nonneg k t),cap k t tr⟩

/-- At any such deadline the stopped fair wealth dominates the signed
    integrating-factor score with the manuscript's complete exponential correction. -/
theorem stopped_score_lower (stop : ℕ → Set ℝ) (deadline : ℕ → ℝ → ℝ) {r M θ sign : ℝ}
    (nonneg : ∀ k t,0≤deadline k t) (cap : ∀ k t,t≤r → t+deadline k t≤r)
    (t0 : 0≤θ) (hsign : |sign|=1) (small : θ*(2*Real.exp (2*r))<3) (k : ℕ)
    (count : (endCount k:ℝ)≤M) {t : ℝ} (tr : t≤r) (path : TimeTrace k) :
    let f := physicalTilt θ sign
    let K := budgetRate θ (2*Real.exp (2*r)) M
    let z := stoppedPoint stop deadline k t path
    ENNReal.ofReal (Real.exp (sign*θ*(queueScore M z.1 z.2-queueScore M k t)-K*(z.2-t)))≤
      stoppedWealth f stop deadline k t path := by
  classical
  let f := physicalTilt θ sign
  let K := budgetRate θ (2*Real.exp (2*r)) M
  induction k generalizing t with
  | zero => simp [stoppedPoint,stoppedWealth]
  | succ k ih =>
    let s := path.2.1
    let h := deadline k t
    let w := (endCount k:ℝ)+1
    have eq : (endCount (k+1):ℝ)-1=w := by dsimp [w,endCount]; push_cast; ring
    have drop : (endCount k:ℝ)-1=w-2 := by dsimp [w]; ring
    have bounds : w∈Icc 0 M := by
      constructor
      · dsimp [w]; positivity
      · rw [←eq]; linarith
    have subcount : (endCount k:ℝ)≤M := by dsimp [w] at bounds; linarith [bounds.2]
    have quietID (v : ℝ) : queueScore M (k+1) (t+v)-queueScore M (k+1) t=
        w*Real.exp (2*(t+v))-w*Real.exp (2*t) := by simp only [queueScore,eq]; ring
    have ringID : queueScore M k (t+s)-queueScore M (k+1) t=
        (w-2)*Real.exp (2*(t+s))-w*Real.exp (2*t) := by simp only [queueScore,eq,drop]; ring
    by_cases done : t∈stop (k+1)
    · simp [stoppedPoint,stoppedWealth,done]
    by_cases hit : s∈Ioc 0 h
    · have htr : t+s≤r := (add_le_add_left hit.2 t).trans (cap k t tr)
      have ringB := (segment_wealth hit.1.le htr bounds t0 hsign small).2
      rw [←ringID] at ringB
      have tail := ih subcount htr path.2.2
      let z := stoppedPoint stop deadline k (t+s) path.2.2
      simp only [stoppedPoint,stoppedWealth,done,if_false,show path.2.1∈Ioc 0 (deadline k t) from hit,if_true]
      apply le_trans _ (mul_le_mul' (ENNReal.ofReal_le_ofReal ringB) tail)
      rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
      apply le_of_eq; congr 2; ring
    · have seg := (segment_wealth (nonneg k t) (cap k t tr) bounds t0 hsign small).1
      rw [←quietID] at seg
      simp only [stoppedPoint,stoppedWealth,done,if_false,show path.2.1∉Ioc 0 (deadline k t) from hit,add_sub_cancel_left]
      exact ENNReal.ofReal_le_ofReal seg

end GTAll.Clocks
