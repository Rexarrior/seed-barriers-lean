import GTAll.Energy
import GTAll.LayerCost

namespace GTAll.Energy

open Finset GTAll.Revealment

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]

/-- Set the deleted edge coordinates to zero, preserving all exterior bits. -/
def exterior (J : Finset ι) (b : Bits ι) : Bits ι := splice J (fun _ => false) b

private def exchange (J : Finset ι) (w : Bits ι × Bits ι) : Bits ι × Bits ι :=
  (splice J w.2 w.1, splice J w.1 w.2)

omit [Fintype ι] in
private theorem exchange_twice (J : Finset ι) : Function.Involutive (exchange J) := by
  rintro ⟨a,b⟩
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ J <;> simp [exchange,splice,h]

/-- All incident bits may be integrated against an independent cube while
    keeping the entire graph outside the deleted block, with its original law. -/
theorem integrate_incident (J : Finset ι) (p : ι → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (f : Bits ι → Bits ι → ℝ)
    (loc : ∀ b x y, (∀ i ∈ J, x i = y i) → f b x = f b y) :
    GTAll.Revealment.expect p (fun b => f (exterior J b) b) =
      GTAll.Revealment.expect p (fun b => GTAll.Revealment.expect p (fun x => f (exterior J b) x)) := by
  classical
  let e : Equiv.Perm (Bits ι × Bits ι) :=
    ⟨exchange J,exchange J,exchange_twice J,exchange_twice J⟩
  let term (w : Bits ι × Bits ι) := mass p w.1 * mass p w.2 * f (exterior J w.1) w.1
  have v (w : Bits ι × Bits ι) : term (e w) =
      mass p w.1 * mass p w.2 * f (exterior J w.1) w.2 := by
    rcases w with ⟨b,x⟩
    change mass p (splice J x b) * mass p (splice J b x) *
      f (exterior J (splice J x b)) (splice J x b) = _
    have he : exterior J (splice J x b) = exterior J b := by
      funext i
      by_cases hi : i ∈ J <;> simp [exterior,splice,hi]
    rw [he,loc _ (splice J x b) x (fun i hi => if_pos hi),swap_mass,mul_comm (mass p x)]
  have s := Equiv.sum_comp e term
  change (∑ w,term (e w)) = ∑ w,term w at s
  simp_rw [v] at s
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at s
  have unit : (∑ x,mass p x) = 1 := by simpa [GTAll.Revealment.expect] using expectation_one p hp
  calc
    _ = ∑ b,∑ x,mass p b * mass p x * f (exterior J b) b := by
      unfold GTAll.Revealment.expect
      apply sum_congr rfl
      intro b _
      simp_rw [mul_right_comm (mass p b) _ (f _ _)]
      rw [←mul_sum,unit,mul_one]
    _ = _ := by simpa only [term,GTAll.Revealment.expect,mul_sum,mul_assoc] using s.symm

/-- Indicator that each of the specified original coordinates is present. -/
def allPresent (I : Finset ι) (b : Bits ι) : ℝ :=
  if ∀ i ∈ I, b i = true then 1 else 0

theorem integral_allPresent (I : Finset ι) (p : ℝ) :
    GTAll.Revealment.expect (fun _ : ι => p) (allPresent I) = p ^ I.card := by
  classical
  let h (i : ι) (x : Bool) : ℝ := if i ∈ I then (if x then 1 else 0) else 1
  have repr (b : Bits ι) : allPresent I b = ∏ i,h i (b i) := by
    by_cases a : ∀ i ∈ I, b i = true
    · rw [allPresent,if_pos a]
      symm
      exact prod_eq_one (fun i _ => by by_cases hi : i ∈ I <;> simp [h,hi,a])
    · push_neg at a
      obtain ⟨i,hi,bi⟩ := a
      have hn : ¬ ∀ j ∈ I,b j=true := fun z => bi (z _ hi)
      rw [allPresent,if_neg hn]
      exact (prod_eq_zero (mem_univ i) (by simp [h,hi,bi])).symm
  have loc (i : ι) : (∑ x,weight p x * h i x) = if i ∈ I then p else 1 := by
    by_cases hi : i ∈ I <;> simp [h,hi,Fintype.sum_bool,weight]
  simp_rw [show allPresent I = _ from funext repr,product_expect,loc]
  simp [Fintype.prod_ite_mem]

variable [DecidableEq V]

/-- The monomial majorant sums over distinct parent labels. Different parents
    in one component retain separate incident edges and score contributions. -/
noncomputable def parentMajorant (e : V ↪ ι) (P : Finset V) (k : ℕ) (a : V → ℝ)
    (x : Bits ι) : ℝ :=
  ∑ s ∈ P.powersetCard (k+1),
    (((k+1 : ℕ) : ℝ) + ∑ v ∈ s,a v) * allPresent (s.map e) x

theorem parentMajorant_integral (e : V ↪ ι) (P : Finset V) (k : ℕ) (a : V → ℝ)
    (p : ℝ) : GTAll.Revealment.expect (fun _ => p) (parentMajorant e P k a) =
    ((((k+1 : ℕ) : ℝ) * P.card.choose (k+1)) +
      (P.card-1).choose k * (∑ v ∈ P,a v)) * p^(k+1) := by
  classical
  unfold parentMajorant GTAll.Revealment.expect
  rw [←coefficient_sum P k a,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  have m : GTAll.Revealment.expect (fun _ : ι => p) (allPresent (s.map e)) = p^(k+1) := by
    rw [integral_allPresent,card_map,(mem_powersetCard.mp hs).2]
  rw [←m]
  simp only [GTAll.Revealment.expect,mul_sum]
  apply sum_congr rfl
  intro x _
  ring

/-- Exact first moment with a randomly selected exterior parent list and
    scores determined from the additionally deleted configuration. -/
theorem incident_parent_integral (e : V ↪ ι) (J : Finset ι)
    (P : Bits ι → Finset V) (k : ℕ) (a : Bits ι → V → ℝ)
    (he : ∀ b v, v ∈ P b → e v ∈ J) {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    GTAll.Revealment.expect (fun _ => p) (fun b =>
      parentMajorant e (P (exterior J b)) k (a (exterior J b)) b) =
    GTAll.Revealment.expect (fun _ => p) (fun b =>
      (((k+1 : ℕ) : ℝ) * (P (exterior J b)).card.choose (k+1) +
        ((P (exterior J b)).card-1).choose k *
          (∑ v ∈ P (exterior J b),a (exterior J b) v)) * p^(k+1)) := by
  let f (b x : Bits ι) := parentMajorant e (P b) k (a b) x
  have loc (b x y : Bits ι) (hxy : ∀ i ∈ J,x i=y i) : f b x=f b y := by
    unfold f parentMajorant
    apply sum_congr rfl
    intro s hs
    congr 1
    unfold allPresent
    congr 1
    apply propext
    constructor <;> intro H i hi
    · obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
      rw [←hxy _ (he b v ((mem_powersetCard.mp hs).1 hv))]
      exact H _ (mem_map.mpr ⟨v,hv,rfl⟩)
    · obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
      rw [hxy _ (he b v ((mem_powersetCard.mp hs).1 hv))]
      exact H _ (mem_map.mpr ⟨v,hv,rfl⟩)
  simpa only [f,parentMajorant_integral] using
    integrate_incident J (fun _ => p) (fun _ => ⟨hp,h1⟩) f loc

end GTAll.Energy
