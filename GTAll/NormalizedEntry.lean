import GTAll.ForcedEdgeLaw

namespace GTAll.Energy

noncomputable def survivalFactor (p : ℝ) (z h : ℕ) := (1-p)^(z*h)
noncomputable def normalizedEntry (p : ℝ) (z h : ℕ) (I : ℝ) :=
  (I-(1-survivalFactor p z h))/survivalFactor p z h

theorem factor_add (p : ℝ) (z a b : ℕ) :
    survivalFactor p z (a+b)=survivalFactor p z a*survivalFactor p z b := by
  simp [survivalFactor,Nat.mul_add,pow_add]

theorem entry_one {p : ℝ} (h1 : p<1) (z h : ℕ) : normalizedEntry p z h 1=1 := by
  have s : 0<survivalFactor p z h := pow_pos (sub_pos.mpr h1) _
  simp [normalizedEntry,s.ne']

/-- The rank change for a lower-unentered non-root component includes the
    exact compensator for every additional service, whether it hits or misses. -/
theorem normalized_difference {p : ℝ} (h1 : p<1) (I : ℝ) (z h j : ℕ) :
    normalizedEntry p z (h+j) I - normalizedEntry p z h 0 =
      normalizedEntry p z j I / survivalFactor p z h := by
  have s (u : ℕ) : survivalFactor p z u ≠ 0 := (pow_pos (sub_pos.mpr h1) _).ne'
  simp only [normalizedEntry,factor_add]
  field_simp [s]
  ring

theorem root_difference {p : ℝ} (h1 : p<1) (z h j : ℕ) :
    normalizedEntry p z (h+j) 1-normalizedEntry p z h 0 = 1/survivalFactor p z h := by
  have s : survivalFactor p z h ≠ 0 := (pow_pos (sub_pos.mpr h1) _).ne'
  rw [entry_one h1]
  unfold normalizedEntry
  field_simp [s]

theorem row_increment {p : ℝ} (h1 : p<1) (I I' : ℝ) (z h : ℕ) :
    normalizedEntry p z (h+1) I'-normalizedEntry p z h I =
      (I'-I-(1-survivalFactor p z 1)*(1-I))/survivalFactor p z (h+1) := by
  have s (j : ℕ) : survivalFactor p z j ≠ 0 := (pow_pos (sub_pos.mpr h1) _).ne'
  simp only [normalizedEntry,factor_add]
  field_simp [s]
  ring

theorem one_row_hit_cost {p : ℝ} (hp : 0≤p) (h1 : p≤1) (z : ℕ) :
    0 ≤ 1-(1-p)^z ∧ 1-(1-p)^z ≤ p*z := by
  have h := sub_nonneg.mpr h1
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ h (by linarith))
  · induction z with
    | zero => simp
    | succ z ih =>
      have f := pow_le_one₀ h (by linarith : 1-p≤1) (n:=z)
      rw [pow_succ,Nat.cast_succ]
      nlinarith only [ih,mul_le_mul_of_nonneg_right f hp]

theorem bounded_response_weight {p A : ℝ} (hp : 0≤p) (h1 : p<1) (z h K : ℕ)
    (inside : h≤2*K) (limit : (survivalFactor p z (2*K))⁻¹ ≤ A) :
    0 ≤ (z:ℝ)/survivalFactor p z h ∧ (z:ℝ)/survivalFactor p z h ≤ A*z := by
  have pos (j : ℕ) : 0<survivalFactor p z j := pow_pos (sub_pos.mpr h1) _
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (pos h).le
  · have mono : survivalFactor p z (2*K) ≤ survivalFactor p z h :=
      pow_le_pow_of_le_one (sub_nonneg.mpr h1.le) (by linarith) (Nat.mul_le_mul_left z inside)
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ (pos _) mono).trans limit) (Nat.cast_nonneg _)

end GTAll.Energy
