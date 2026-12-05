import GTAll.NormalizedEntry

namespace GTAll.Energy

open Finset GTAll.Revealment
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def noContact (I : Finset ι) (x : Bits ι) : ℝ := if ∀ i ∈ I,x i=false then 1 else 0

theorem noContact_integral (p : ℝ) (I : Finset ι) :
    GTAll.Revealment.expect (fun _ => p) (noContact I) = (1-p)^I.card := by
  let f (i : ι) (b : Bool) : ℝ := if i ∈ I then (if b then 0 else 1) else 1
  have repr (x : Bits ι) : noContact I x = ∏ i,f i (x i) := by
    by_cases all : ∀ i ∈ I,x i=false
    · rw [noContact,if_pos all]
      exact (prod_eq_one (fun i _ => by by_cases hi : i ∈ I <;> simp [f,hi,all])).symm
    · rw [noContact,if_neg all]
      push_neg at all
      obtain ⟨i,hi,yes⟩ := all
      have hit : x i=true := by cases e : x i <;> simp_all
      exact (prod_eq_zero (mem_univ i) (by simp [f,hi,hit])).symm
  have loc (i : ι) : (∑ b,weight p b * f i b)=if i ∈ I then 1-p else 1 := by
    by_cases hi : i∈I <;> simp [weight,f,hi,Fintype.sum_bool]
  simp_rw [show noContact I = _ from funext repr,product_expect,loc]
  simp [Fintype.prod_ite_mem]

theorem noContact_union (I J : Finset ι) (x : Bits ι) :
    noContact (I ∪ J) x = noContact I x * noContact J x := by
  have combine : (∀ i ∈ I ∪ J,x i=false) ↔ (∀ i ∈ I,x i=false) ∧ (∀ i ∈ J,x i=false) := by
    simp [or_imp,forall_and]
  unfold noContact
  by_cases hi : ∀ i ∈ I,x i=false
  · by_cases hj : ∀ i ∈ J,x i=false
    · rw [if_pos (combine.mpr ⟨hi,hj⟩),if_pos hi,if_pos hj,one_mul]
    · rw [if_neg (fun h => hj (combine.mp h).2),if_pos hi,if_neg hj,one_mul]
  · rw [if_neg (fun h => hi (combine.mp h).1),if_neg hi,zero_mul]

/-- Innovation of one still unhit component on a given original row. -/
noncomputable def hitInnovation (p : ℝ) (I : Finset ι) (x : Bits ι) :=
  (1-p)^I.card-noContact I x

private theorem cube_const {p : ℝ} (hp : 0<p) (h1 : p<1) (c : ℝ) :
    GTAll.Revealment.expect (fun _ : ι => p) (fun _ => c) = c := by
  have one : (∑ b : Bits ι,mass (fun _ => p) b)=1 := by
    simpa [GTAll.Revealment.expect] using expectation_one (fun _ : ι => p) (fun _ => ⟨hp,h1⟩)
  simp [GTAll.Revealment.expect,←sum_mul,one]

private theorem cube_pull (p c : ℝ) (f : Bits ι → ℝ) :
    GTAll.Revealment.expect (fun _ => p) (fun b => c*f b) =
      c*GTAll.Revealment.expect (fun _ => p) f := by
  simp only [GTAll.Revealment.expect,mul_sum]; apply sum_congr rfl; intro b _; ring

private theorem cube_sub (p : ℝ) (f g : Bits ι → ℝ) :
    GTAll.Revealment.expect (fun _ => p) (fun b => f b-g b) =
      GTAll.Revealment.expect (fun _ => p) f-GTAll.Revealment.expect (fun _ => p) g := by
  simp [GTAll.Revealment.expect,mul_sub,sum_sub_distrib]

theorem hit_center {p : ℝ} (hp : 0<p) (h1 : p<1) (I : Finset ι) :
    GTAll.Revealment.expect (fun _ => p) (hitInnovation p I) = 0 := by
  unfold hitInnovation
  rw [cube_sub,cube_const hp h1,noContact_integral,sub_self]

theorem hit_covariance {p : ℝ} (hp : 0<p) (h1 : p<1) (I J : Finset ι) :
    GTAll.Revealment.expect (fun _ => p) (fun b => hitInnovation p I b * hitInnovation p J b) =
      (1-p)^(I ∪ J).card-(1-p)^I.card*(1-p)^J.card := by
  let a := (1-p)^I.card
  let b := (1-p)^J.card
  have eq (x : Bits ι) : hitInnovation p I x*hitInnovation p J x =
      ((noContact (I ∪ J) x - a*noContact J x) - b*noContact I x) + a*b := by
    rw [noContact_union]; unfold hitInnovation a b; ring
  simp_rw [eq]
  rw [GTAll.Revealment.expect_add,cube_sub,cube_sub,cube_pull,cube_pull,
    cube_const hp h1,noContact_integral,noContact_integral,noContact_integral]
  dsimp only [a,b]
  ring

/-- Exact one-row variance for every disjoint collection of live edge blocks.
    Conditioning on the previous replay determines these blocks and weights. -/
theorem fresh_row_second {C : Type*} [DecidableEq C] (live : Finset C) (row : C → Finset ι)
    (off : ∀ c ∈ live,∀ d ∈ live,c ≠ d → Disjoint (row c) (row d))
    (a : C → ℝ) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    GTAll.Revealment.expect (fun _ => p) (fun x => (∑ c ∈ live,a c*hitInnovation p (row c) x)^2) =
      ∑ c ∈ live,(a c)^2*(1-p)^(row c).card*(1-(1-p)^(row c).card) := by
  classical
  let h := hitInnovation (ι:=ι) p
  have w (x : Bits ι) :
      (∑ c ∈ live,a c*h (row c) x)^2 =
        ∑ c ∈ live,∑ d ∈ live,(a c*a d)*(h (row c) x*h (row d) x) := by
    simp only [sq,sum_mul,mul_sum]
    apply sum_congr rfl; intro c _; apply sum_congr rfl; intro d _; ring
  change GTAll.Revealment.expect (fun _ => p) (fun x => (∑ c ∈ live,a c*h (row c) x)^2) = _
  simp_rw [w]
  rw [GTAll.Service.finite_expect_sum]
  apply sum_congr rfl; intro c hc
  rw [GTAll.Service.finite_expect_sum]
  have term (d : C) (hd : d ∈ live) :
      GTAll.Revealment.expect (fun _ => p) (fun x => a c*a d*(h (row c) x*h (row d) x)) =
        if c=d then (a c)^2*(1-p)^(row c).card*(1-(1-p)^(row c).card) else 0 := by
    rw [cube_pull,show h=hitInnovation p from rfl,hit_covariance hp h1]
    by_cases eq : c=d
    · subst d; rw [if_pos rfl,union_self]; ring
    · rw [if_neg eq,card_union_of_disjoint (off c hc d hd eq),pow_add]; ring
  rw [sum_congr rfl term]
  simp [hc]

theorem fresh_row_variance_bound {C : Type*} [DecidableEq C] (live : Finset C) (row : C → Finset ι)
    (off : ∀ c ∈ live,∀ d ∈ live,c ≠ d → Disjoint (row c) (row d))
    (a : C → ℝ) {p A : ℝ} (hp : 0<p) (h1 : p<1)
    (bounded : ∀ c ∈ live,|a c|≤A*(row c).card) :
    GTAll.Revealment.expect (fun _ => p) (fun x => (∑ c ∈ live,a c*hitInnovation p (row c) x)^2) ≤
      A^2*p*∑ c ∈ live,((row c).card:ℝ)^3 := by
  rw [fresh_row_second live row off a hp h1,mul_sum]
  apply sum_le_sum
  intro c hc
  let z := (row c).card
  have v := one_row_hit_cost hp.le h1.le z
  have non : 0 ≤ (1-p)^z := pow_nonneg (sub_nonneg.mpr h1.le) _
  have e := pow_le_pow_left₀ (abs_nonneg (a c)) (bounded c hc) 2
  rw [sq_abs] at e
  have t₁ := mul_le_mul_of_nonneg_right (show a c^2*(1-p)^z ≤ a c^2 from
    (mul_le_mul_of_nonneg_left (by linarith only [v.1] : (1-p)^z≤1) (sq_nonneg _)).trans_eq (mul_one _)) v.1
  have t₂ := mul_le_mul e v.2 v.1 (sq_nonneg _)
  convert t₁.trans t₂ using 1; ring

end GTAll.Energy
