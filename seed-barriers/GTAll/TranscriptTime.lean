import GTAll.ObservedTranscript

namespace GTAll.Clocks

open GTAll.ClockQueue

def elapsedTimes {E : Type*} : ℝ → List ((E × E) × ℝ) → List ℝ
  | _,[] => []
  | u,e::p => (u+e.2)::elapsedTimes (u+e.2) p

theorem elapsed_times_exact {E : Type*} (time : E → ℝ) (u : ℝ) (p : List (E × E)) :
    elapsedTimes u (withGaps time u p)=p.map (fun e => time e.2) := by
  induction p generalizing u with
  | nil => rfl
  | cons e p ih =>
    simp only [withGaps,elapsedTimes,List.map_cons,add_sub_cancel_left,add_sub_cancel]
    simp [show u+(time e.2-u)=time e.2 by ring,ih]

theorem observed_halt {E : Type*} (time : E → ℝ) (u : ℝ) (p : List (E × E)) :
    u+((withGaps time u p).map Prod.snd).sum=finish time u p := by
  induction p generalizing u with
  | nil => simp [withGaps,finish]
  | cons e p ih =>
    change u+((time e.2-u)+((withGaps time (time e.2) p).map Prod.snd).sum)=finish time (time e.2) p
    rw [←ih]; ring

theorem observed_count {E : Type*} (time : E → ℝ) (u t : ℝ) (p : List (E × E)) :
    ((elapsedTimes u (withGaps time u p)).filter (fun a => decide (a≤t))).length=ringsBy time p t := by
  rw [elapsed_times_exact]
  induction p with
  | nil => rfl
  | cons e p ih =>
    by_cases h : time e.2≤t <;> simp [ringsBy,h] at ih ⊢ <;> omega

end GTAll.Clocks
