import GTAll.StoppedTail

namespace GTAll.Clocks

open Set
noncomputable def crossingTime (M e : ℝ) (k : ℕ) :=
  Real.log ((M-1+e)/((endCount k:ℝ)+1))/2

noncomputable def levelDeadline (upper : Bool) (M e r : ℝ) (k : ℕ) (t : ℝ) :=
  max 0 ((if upper then min r (crossingTime M e k) else r)-t)

def direction (upper : Bool) : ℝ := if upper then 1 else -1

theorem score_strict_mono (M : ℝ) (k : ℕ) : StrictMono (queueScore M (k+1)) := by
  intro x y h
  have w : 0<(endCount (k+1):ℝ)-1 := by simp only [endCount,Nat.cast_add,Nat.cast_ofNat]; linarith [Nat.cast_nonneg (α:=ℝ) (endCount k)]
  apply sub_lt_sub_right (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) w)

theorem crossing_score {M e : ℝ} (pos : 0<M-1+e) (k : ℕ) :
    queueScore M (k+1) (crossingTime M e k)=e := by
  have w : (0:ℝ)<(endCount k:ℝ)+1 := by positivity
  have rat : 0<(M-1+e)/((endCount k:ℝ)+1) := div_pos pos w
  simp only [queueScore,crossingTime,endCount,Nat.cast_add,Nat.cast_ofNat]
  rw [show 2*(Real.log ((M-1+e)/((endCount k:ℝ)+1))/2)=Real.log ((M-1+e)/((endCount k:ℝ)+1)) by ring,Real.exp_log rat]
  field_simp; ring

theorem deadline_cap (b : Bool) (M e : ℝ) {r t : ℝ} (tr : t≤r) (k : ℕ) :
    t+levelDeadline b M e r k t≤r := by
  cases b <;> simp [levelDeadline,add_max,tr,min_le_left]

theorem deadline_safe {M e r t u : ℝ} (pos : 0<M-1+e) (b : Bool) (k : ℕ) (tr : t≤r)
    (safe : direction b*queueScore M (k+1) t<e) (tu : t≤u) (early : u<t+levelDeadline b M e r k t) :
    direction b*queueScore M (k+1) u<e := by
  cases b
  · simp only [direction,Bool.false_eq_true,if_false,neg_one_mul] at safe ⊢
    linarith [(score_strict_mono M k).monotone tu]
  · simp only [direction,if_true,one_mul] at safe ⊢
    have tc : t<crossingTime M e k := (score_strict_mono M k).lt_iff_lt.mp (safe.trans_eq (crossing_score pos k).symm)
    have id : t+levelDeadline true M e r k t=min r (crossingTime M e k) := by
      simp [levelDeadline,max_eq_right (sub_nonneg.mpr (le_min tr tc.le))]
    rw [id] at early
    exact ((score_strict_mono M k) (early.trans_le (min_le_right _ _))).trans_eq (crossing_score pos k)

theorem deadline_decision {M e r t : ℝ} (pos : 0<M-1+e) (b : Bool) (k : ℕ) (tr : t≤r)
    (safe : direction b*queueScore M (k+1) t<e) :
    t+levelDeadline b M e r k t=r ∨ e≤direction b*queueScore M (k+1) (t+levelDeadline b M e r k t) := by
  cases b
  · left; simp [levelDeadline,max_eq_right (sub_nonneg.mpr tr)]
  · simp only [direction,if_true,one_mul] at safe ⊢
    have tc : t<crossingTime M e k := (score_strict_mono M k).lt_iff_lt.mp (safe.trans_eq (crossing_score pos k).symm)
    have id : t+levelDeadline true M e r k t=min r (crossingTime M e k) := by
      simp [levelDeadline,max_eq_right (sub_nonneg.mpr (le_min tr tc.le))]
    rw [id]
    rcases le_total r (crossingTime M e k) with lo|hi
    · exact Or.inl (min_eq_left lo)
    · exact Or.inr (by rw [min_eq_right hi,crossing_score pos k])

end GTAll.Clocks
