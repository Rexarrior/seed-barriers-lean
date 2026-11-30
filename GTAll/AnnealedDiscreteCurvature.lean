import GTAll.AnnealedFirstMaximizer

namespace GTAll.ERCenter

/-- Summation of the forward second differences on a finite integer strip.
The linear correction keeps the estimate valid across a tied neighbor. -/
theorem curvature_from_endpoint (f : ℕ → ℝ) (H : ℕ) (K : ℝ)
    (start : 0<H → f 0≤f 1)
    (curv : ∀ j,j+2≤H → K≤f (j+2)-2*f (j+1)+f j) :
    ∀ j,j≤H → K*(j:ℝ)*((j:ℝ)-1)/2≤f j-f 0 := by
  have both (j : ℕ) (hj : j≤H) :
      K*(j:ℝ)*((j:ℝ)-1)/2≤f j-f 0 ∧ (j<H → K*j≤f (j+1)-f j) := by
    induction j with
    | zero =>
      refine ⟨by simp,?_⟩
      intro h
      simpa only [Nat.cast_zero,mul_zero] using (sub_nonneg.mpr (start h))
    | succ j ih =>
      obtain ⟨price,slope⟩ := ih (by omega)
      have step := slope (by omega)
      constructor
      · rw [Nat.cast_succ]
        linarith only [price,step,show K*((j:ℝ)+1)*((j:ℝ)+1-1)/2=K*j*((j:ℝ)-1)/2+K*j by ring]
      · intro h
        have inc := curv j (by omega)
        rw [Nat.cast_succ]
        linarith only [inc,step,show K*((j:ℝ)+1)=K*j+K by ring]
  exact fun j hj => (both j hj).1

theorem basin_at_integer_minimum (f : ℕ → ℝ) (H k : ℕ) (K : ℝ)
    (hk : k≤H) (minimizes : ∀ j,j≤H → f k≤f j)
    (curv : ∀ j,j+2≤H → K≤f (j+2)-2*f (j+1)+f j) (t : ℕ) (ht : t≤H) :
    K*|(t:ℝ)-k| *(|(t:ℝ)-k|-1)/2≤f t-f k := by
  by_cases kt : k≤t
  · let F (j : ℕ) := f (k+j)
    have bound := curvature_from_endpoint F (H-k) K
      (fun h => by simpa [F] using minimizes (k+1) (by omega))
      (fun j hj => by simpa only [F,←Nat.add_assoc] using curv (k+j) (by omega)) (t-k) (by omega)
    have eq : k+(t-k)=t := by omega
    simpa only [F,Nat.add_zero,eq,Nat.cast_sub kt,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr kt) : 0≤(t:ℝ)-k)] using bound
  · have tk : t≤k := by omega
    let F (j : ℕ) := f (k-j)
    have curvature (j : ℕ) (hj : j+2≤k) : K≤F (j+2)-2*F (j+1)+F j := by
      have b := curv (k-(j+2)) (by omega)
      rw [show k-(j+2)+2=k-j by omega,show k-(j+2)+1=k-(j+1) by omega] at b
      dsimp only [F]
      linarith only [b]
    have bound := curvature_from_endpoint F k K
      (fun _ => by simpa [F] using minimizes (k-1) (by omega)) curvature (k-t) (by omega)
    have eq : k-(k-t)=t := by omega
    have dist : |(t:ℝ)-k|=(k:ℝ)-t := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr tk))]
    simpa only [F,Nat.sub_zero,eq,Nat.cast_sub tk,dist] using bound

end GTAll.ERCenter
