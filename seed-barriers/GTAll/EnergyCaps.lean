import GTAll.EnergyContact

namespace GTAll.Energy
open Finset GTAll.Revealment

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq W]

private theorem affine (p : ι → ℝ) (hp : ∀ i,0 < p i ∧ p i < 1)
    (c m : ℝ) (f : Bits ι → ℝ) :
    GTAll.Revealment.expect p (fun b => c + m*f b) = c + m*GTAll.Revealment.expect p f := by
  have u : (∑ b,mass p b) = 1 := by simpa [GTAll.Revealment.expect] using expectation_one p hp
  simp only [GTAll.Revealment.expect,mul_add,sum_add_distrib,←sum_mul,u,one_mul]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro b _
  ring

/-- A target with r = k+1 can use an arbitrary exterior-measurable prefix of
    at most cap labels. The gain involves its expected total score. -/
theorem incident_parent_cap (e : V ↪ ι) (J : Finset ι)
    (P : Bits ι → Finset V) (a : Bits ι → V → ℝ) (k cap : ℕ)
    (he : ∀ b v, v ∈ P b → e v ∈ J)
    (hcap : ∀ b,(P b).card ≤ cap) (ha : ∀ b v,v ∈ P b → 0 ≤ a b v)
    {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    GTAll.Revealment.expect (fun _ => p) (fun b =>
      parentMajorant e (P (exterior J b)) k (a (exterior J b)) b) ≤
    ((k+1 : ℕ) : ℝ) * cap.choose (k+1) * p^(k+1) +
      ((cap-1).choose k * p^(k+1)) * GTAll.Revealment.expect (fun _ => p)
        (fun b => ∑ v ∈ P (exterior J b),a (exterior J b) v) := by
  rw [incident_parent_integral e J P k a he hp h1,←affine (fun _ => p) (fun _ => ⟨hp,h1⟩)]
  apply expect_mono _ (fun _ => ⟨hp,h1⟩)
  intro b
  let x := exterior J b
  have c₁ : ((P x).card.choose (k+1) : ℝ) ≤ cap.choose (k+1) := by
    exact_mod_cast Nat.choose_le_choose (k+1) (hcap x)
  have c₂ : (((P x).card-1).choose k : ℝ) ≤ (cap-1).choose k := by
    exact_mod_cast Nat.choose_le_choose k (Nat.sub_le_sub_right (hcap x) 1)
  have a₀ := sum_nonneg (fun v hv => ha x v hv)
  have b₁ := add_le_add (mul_le_mul_of_nonneg_left c₁ (Nat.cast_nonneg (k+1)))
    (mul_le_mul_of_nonneg_right c₂ a₀)
  convert mul_le_mul_of_nonneg_right b₁ (pow_nonneg hp.le (k+1)) using 1; ring

omit [DecidableEq V] [DecidableEq W] in
/-- One original unseeded component, integrated over the actual incident bits.
    No independence between its exterior source list and its exterior scores is required. -/
theorem incident_component_cap (e : V → W → ι) (J : Finset ι) (U : Bits ι → Finset V)
    (C : Finset W) (a : Bits ι → V → ℝ) (K : ℕ)
    (he : ∀ b u,u ∈ U b → ∀ v ∈ C,e u v ∈ J) (hK : ∀ b,(U b).card ≤ K)
    {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    GTAll.Revealment.expect (fun _ => p) (fun b =>
      (C.card : ℝ) * contactMajorant e (U (exterior J b)) C (a (exterior J b)) b) ≤
      p*(C.card : ℝ)^2 * (K + GTAll.Revealment.expect (fun _ => p)
        (fun b => ∑ u ∈ U (exterior J b),a (exterior J b) u)) := by
  let g (b : Bits ι) := ∑ u ∈ U (exterior J b),a (exterior J b) u
  let h (b : Bits ι) := contactMajorant e (U (exterior J b)) C (a (exterior J b)) b
  change GTAll.Revealment.expect _ (fun b => (C.card:ℝ) * h b) ≤ _ * (_ + GTAll.Revealment.expect _ g)
  have pull (A : ℝ) (v : Bits ι → ℝ) : GTAll.Revealment.expect (fun _ => p) (fun b => A*v b) =
        A*GTAll.Revealment.expect (fun _ => p) v := by
    simpa only [zero_add] using affine (fun _ : ι => p) (fun _ => ⟨hp,h1⟩) 0 A v
  rw [pull]
  change (C.card:ℝ) * GTAll.Revealment.expect _ (fun b => contactMajorant _ _ _ _ _) ≤ _
  rw [incident_contact_integral e J U C a he hp h1,pull]
  have bound : GTAll.Revealment.expect (fun _ => p) (fun b => (↑(U (exterior J b)).card : ℝ) + g b) ≤
      (K : ℝ) + GTAll.Revealment.expect (fun _ => p) g := by
    have id := affine (fun _ : ι => p) (fun _ => ⟨hp,h1⟩) K 1 g
    simp only [one_mul] at id
    rw [←id]
    apply expect_mono _ (fun _ => ⟨hp,h1⟩)
    intro b
    exact add_le_add_right (by exact_mod_cast hK (exterior J b)) _
  have lifted := mul_le_mul_of_nonneg_left bound (show 0 ≤ p*(C.card:ℝ)^2 by positivity)
  convert lifted using 1; ring

end GTAll.Energy
