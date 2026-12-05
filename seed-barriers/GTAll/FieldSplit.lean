import GTAll.NormalizedEntry

namespace GTAll.Energy

/-- Per-component change of the exact normalized field between coupled
    histories. The two summands are the additional-service and direct-root
    payments. Seeded components and components already entered pay zero. -/
theorem component_field_split {p : ℝ} (h1 : p<1) (z h j : ℕ)
    (seeded lower upper root : Prop) [Decidable seeded] [Decidable lower] [Decidable upper] [Decidable root]
    (initially : seeded → lower) (mono : lower → upper) (direct : root → ¬lower ∧ upper) :
    (if ¬seeded then (z:ℝ)*normalizedEntry p z (h+j) (if upper then 1 else 0)-
      z*normalizedEntry p z h (if lower then 1 else 0) else 0) =
      (if ¬lower ∧ ¬root then (z:ℝ)/survivalFactor p z h*normalizedEntry p z j (if upper then 1 else 0) else 0)+
      (if root then (z:ℝ)/survivalFactor p z h else 0) := by
  by_cases lo : lower
  · have no : ¬root := fun r => (direct r).1 lo
    simp [lo,mono lo,no,entry_one h1]
  · have unseeded : ¬seeded := fun s => lo (initially s)
    by_cases r : root
    · simp only [unseeded,lo,r,(direct r).2,not_false_eq_true,not_true_eq_false,if_true,if_false,true_and,
        zero_add,←mul_sub,root_difference h1]
      ring
    · simp only [unseeded,lo,r,not_false_eq_true,if_true,if_false,true_and,add_zero,←mul_sub,normalized_difference h1]
      ring

end GTAll.Energy
