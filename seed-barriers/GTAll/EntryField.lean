import GTAll.NormalizedEntry

namespace GTAll.Energy
open Finset
variable {C : Type*} [DecidableEq C]

def realIndicator (b : Bool) : ℝ := if b then 1 else 0

noncomputable def field (C₀ : Finset C) (p α : ℝ) (z : C → ℕ) (I : C → Bool) (h : ℕ) :=
  α * ∑ c ∈ C₀,(z c:ℝ)*normalizedEntry p (z c) h (realIndicator (I c))

/-- Difference between the two actual fields once their counts, the unique
    possible direct root, and the additional-row indicators have been identified. -/
theorem field_response (C₀ : Finset C) (p α : ℝ) (h1 : p<1) (z : C → ℕ)
    (low high extra : C → Bool) (root : Option C) (h j : ℕ)
    (persist : ∀ c ∈ C₀,low c=true → high c=true)
    (direct : ∀ c ∈ C₀,root=some c → low c=false ∧ high c=true)
    (replay : ∀ c ∈ C₀,low c=false → root≠some c → high c=extra c) :
    field C₀ p α z high (h+j)-field C₀ p α z low h =
      α*((∑ c ∈ C₀,if low c=false ∧ root≠some c then
          (z c:ℝ)/survivalFactor p (z c) h * normalizedEntry p (z c) j (realIndicator (extra c)) else 0) +
        ∑ c ∈ C₀,if root=some c then (z c:ℝ)/survivalFactor p (z c) h else 0) := by
  rw [field,field,←mul_sub,←sum_sub_distrib,←sum_add_distrib]
  congr 1
  apply sum_congr rfl; intro c hc
  rw [←mul_sub]
  by_cases rt : root=some c
  · obtain ⟨a,b⟩ := direct c hc rt
    simp [a,b,rt,realIndicator,root_difference h1,div_eq_mul_inv]
  · cases a : low c with
    | false =>
      rw [replay c hc a rt]
      simp [realIndicator,a,rt,normalized_difference h1,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
    | true =>
      simp [a,persist c hc a,rt,realIndicator,entry_one h1]

omit [DecidableEq C] in
/-- One successive rank of the normalized extra-source field. Since the first
    hit persists, an already hit component has exactly zero innovation. -/
theorem extra_response_increment {p : ℝ} (h1 : p<1) (C₀ : Finset C) (z : C → ℕ)
    (old new : C → ℝ) (h₀ j : ℕ) :
    (∑ c ∈ C₀,(z c:ℝ)/survivalFactor p (z c) h₀*normalizedEntry p (z c) (j+1) (new c)) -
      (∑ c ∈ C₀,(z c:ℝ)/survivalFactor p (z c) h₀*normalizedEntry p (z c) j (old c)) =
    ∑ c ∈ C₀,(z c:ℝ)/survivalFactor p (z c) (h₀+(j+1))*
      (new c-old c-(1-survivalFactor p (z c) 1)*(1-old c)) := by
  rw [←sum_sub_distrib]
  apply sum_congr rfl; intro c _
  rw [←mul_sub,row_increment h1,factor_add p (z c) h₀ (j+1)]
  ring

end GTAll.Energy
