import GTAll.ThresholdDeadline

namespace GTAll.Clocks

open MeasureTheory Set

noncomputable def observedScore (M : ℝ) : (k : ℕ) → ℝ → ℝ → TimeTrace k → ℝ
  | 0,t,_,_ => queueScore M 0 t
  | k+1,t,u,p => if t+p.2.1≤u then observedScore M k (t+p.2.1) u p.2.2 else queueScore M (k+1) u

def positiveTrace : (k : ℕ) → TimeTrace k → Prop
  | 0,_ => True
  | k+1,p => 0<p.2.1 ∧ positiveTrace k p.2.2

theorem maximal_hit {M e r : ℝ} (pos : 0<M-1+e) (b : Bool) (k : ℕ) {t u : ℝ} (tu : t≤u) (ur : u≤r)
    (p : TimeTrace k) (good : positiveTrace k p) (hit : e<direction b*observedScore M k t u p) :
    let stop := fun j => {s | e≤direction b*queueScore M j s}
    let z := stoppedPoint stop (levelDeadline b M e r) k t p
    e≤direction b*queueScore M z.1 z.2 := by
  classical
  let stop := fun j => {s | e≤direction b*queueScore M j s}
  let d := levelDeadline b M e r
  induction k generalizing t with
  | zero => exact hit.le
  | succ k ih =>
    let s := p.2.1
    have sp : 0<s := good.1
    have tr := tu.trans ur
    by_cases done : t∈stop (k+1)
    · simp [stoppedPoint,stop,show e≤direction b*queueScore M (k+1) t from done]
    have initial : direction b*queueScore M (k+1) t<e := lt_of_not_ge done
    by_cases early : s∈Ioc 0 (d k t)
    · have stopEq : stoppedPoint stop d (k+1) t p=stoppedPoint stop d k (t+s) p.2.2 := by
        simp only [stoppedPoint,done,if_false,show p.2.1∈Ioc 0 (d k t) from early,if_true,s]
      change e≤direction b*queueScore M (stoppedPoint stop d (k+1) t p).1 (stoppedPoint stop d (k+1) t p).2
      rw [stopEq]
      by_cases reached : t+s≤u
      · have later : e<direction b*observedScore M k (t+s) u p.2.2 := by simpa only [observedScore,show t+p.2.1≤u from reached,if_true] using hit
        exact ih reached p.2.2 good.2 later
      · have state : e<direction b*queueScore M (k+1) u := by simpa only [observedScore,show ¬t+p.2.1≤u from reached,if_false] using hit
        exact False.elim ((not_lt_of_ge state.le) (deadline_safe pos b k tr initial tu ((lt_of_not_ge reached).trans_le (add_le_add_left early.2 t))))
    · have past : d k t<s := lt_of_not_ge (fun h => early ⟨sp,h⟩)
      have endEq : stoppedPoint stop d (k+1) t p=(k+1,t+d k t) := by
        simp only [stoppedPoint,done,if_false,show p.2.1∉Ioc 0 (d k t) from early]
      change e≤direction b*queueScore M (stoppedPoint stop d (k+1) t p).1 (stoppedPoint stop d (k+1) t p).2
      rw [endEq]
      rcases deadline_decision pos b k tr initial with atR|doneNow
      · change t+d k t=r at atR
        have no : ¬t+p.2.1≤u := by dsimp [s] at past; linarith
        have state : e<direction b*queueScore M (k+1) u := by simpa only [observedScore,no,if_false] using hit
        rcases ur.eq_or_lt with eq|lt
        · rw [atR,←eq]; exact state.le
        · exact False.elim ((not_lt_of_ge state.le) (deadline_safe pos b k tr initial tu (by change u<t+d k t; linarith)))
      · exact doneNow

end GTAll.Clocks
