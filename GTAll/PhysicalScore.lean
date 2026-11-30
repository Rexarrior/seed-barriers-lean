import GTAll.MaximalProbability
import GTAll.TranscriptTime

namespace GTAll.Clocks

open GTAll.ClockQueue GTAll.Pairing MeasureTheory Set

variable {E H : Type*}

private theorem count_before (t u : ℝ) (ut : u≤t) (p : List ((E × E) × ℝ))
    (hp : ∀ x∈p,0<x.2) :
    ((elapsedTimes t p).filter (fun v => decide (v≤u))).length=0 := by
  induction p generalizing t with
  | nil => rfl
  | cons x p ih =>
    have hx : 0<x.2 := hp x (by simp)
    have late : u<t+x.2 := by linarith
    simpa [elapsedTimes,not_le.mpr late] using ih (t+x.2) late.le (fun z hz => hp z (by simp [hz]))

private theorem decode_positive (reserve : H → Finset E → E) (update : H → E → E → H)
    (valid : ∀ h (s : Finset E),s.Nonempty → reserve h s∈s) (k : ℕ) (state : H)
    (labels : Fin (endCount k) ↪ E) (tr : TimeTrace k) (hp : positiveTrace k tr) :
    ∀ e∈decodeTrace reserve update valid k state labels tr,0<e.2 := by
  induction k generalizing state with
  | zero => simp [decodeTrace]
  | succ k ih =>
    simp only [decodeTrace,List.mem_cons]
    intro e he
    rcases he with rfl|he
    · exact hp.1
    · exact ih _ _ _ hp.2 e he

theorem observed_score_prefix (reserve : H → Finset E → E) (update : H → E → E → H)
    (valid : ∀ h (s : Finset E),s.Nonempty → reserve h s∈s) (M : ℝ) (k : ℕ) (state : H)
    (labels : Fin (endCount k) ↪ E) (tr : TimeTrace k) (hp : positiveTrace k tr)
    (p : List ((E × E) × ℝ)) (pref : p <+: decodeTrace reserve update valid k state labels tr)
    (t u : ℝ) (tu : t≤u) (endp : u≤t+(p.map Prod.snd).sum) :
    observedScore M k t u tr=Real.exp (2*u)*((endCount k:ℝ)-1-
      2*(((elapsedTimes t p).filter (fun v => decide (v≤u))).length:ℝ))-(M-1) := by
  induction k generalizing state p t with
  | zero =>
    have empty : p=[] := List.prefix_nil.mp pref
    subst p; simp only [List.map_nil,List.sum_nil,add_zero] at endp
    have eq := le_antisymm tu endp
    subst u; simp [observedScore,queueScore,elapsedTimes]
  | succ k ih =>
    let a := localReservation reserve valid state labels
    let r := labels a
    let w := labels (a.succAbove tr.1)
    let next := removeLabel (removeLabel labels a) tr.1
    let s := tr.2.1
    have hs : 0<s := hp.1
    change p <+: ((r,w),s)::decodeTrace reserve update valid k (update state r w) next tr.2.2 at pref
    cases p with
    | nil =>
      simp only [List.map_nil,List.sum_nil,add_zero] at endp
      have eq := le_antisymm tu endp
      subst u
      have late : ¬t+tr.2.1≤t := not_le.mpr (lt_add_of_pos_right t hs)
      simp [observedScore,late,queueScore,elapsedTimes]
    | cons x p =>
      obtain ⟨xid,tail⟩ := List.cons_prefix_cons.mp pref
      subst x
      change u≤t+(s+(p.map Prod.snd).sum) at endp
      change (if t+s≤u then observedScore M k (t+s) u tr.2.2 else queueScore M (k+1) u)=
        Real.exp (2*u)*((endCount (k+1):ℝ)-1-
        2*((((t+s)::elapsedTimes (t+s) p).filter (fun v => decide (v≤u))).length:ℝ))-(M-1)
      by_cases early : t+s≤u
      · have rec := ih (update state r w) next tr.2.2 hp.2 p tail (t+s) early (by linarith)
        simp [early,rec,List.filter_cons,endCount,Nat.cast_add]
        ring
      · have posTail : ∀ e∈decodeTrace reserve update valid k (update state r w) next tr.2.2,0<e.2 := by
          exact decode_positive reserve update valid k _ _ _ hp.2
        have z := count_before (t+s) u (le_of_lt (lt_of_not_ge early)) p (fun x hx => posTail x (tail.subset hx))
        simp [early,List.filter_cons,z,queueScore]

end GTAll.Clocks
