import GTAll.AdaptiveComparison

namespace GTAll.Enumeration
open Finset GTAll.Clocks
open scoped Classical
set_option autoImplicit false
variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

private theorem history_preserved {x y : E} (h : List (E × E)) {R : Finset E}
    (free : Residual h R) (hx : x∈R) (hy : y∈R.erase x) (f : Perfect E)
    (obs : ∀ p∈h,f.val p.1=p.2) : ∀ p∈h,(force x y f).val p.1=p.2 := by
  intro p hp
  have xx := (free _).mp hx p hp
  have yy := (free _).mp (mem_erase.mp hy).2 p hp
  exact force_preserves f (obs p hp) xx.1.symm yy.1.symm xx.2.symm yy.2.symm

/-- The unbiased sequential proposal tree is exactly the history of a
    uniform full pairing, including adaptive orientation of each reveal. -/
theorem proposal_is_uniform (choose : ReserveRule E) (valid : ∀ h R,R.Nonempty → choose h R∈R)
    (test : List (E × E) → ℝ) (range : ∀ h,test h∈Set.Icc 0 1) (t : ℕ)
    (pop : 2*t≤Fintype.card E) [Nonempty (Perfect E)] :
    conditionalAverage (univ : Finset (Perfect E)) (fun f => test (reveal choose f t [] univ))=proposal choose test t [] univ := by
  let P : Perfect E → Prop := fun _ => True
  have initial : family P []=univ := by ext f; simp [P,family]
  have possible : (family P []).Nonempty := initial ▸ univ_nonempty
  have rej (h : List (E × E)) (R : Finset E) (free : Residual h R) (x) (hx : x∈R) (f : Perfect E) (hf : f∈family P h) :
      ((R.erase x).filter (fun y => force x y f∉family P h)).card≤0 := by
    have obs : ∀ p∈h,f.val p.1=p.2 := by simpa [family,P] using hf
    apply Nat.le_zero.mpr; apply card_eq_zero.mpr
    ext y
    simp only [mem_filter,not_mem_empty,iff_false,not_and,not_not]
    intro hy; simpa [family,P] using history_preserved h free hx hy f obs
  have result := adaptive_comparison P choose valid test range 0 rej t [] univ (by intro e; simp) (by simpa using pop) possible
  simpa [initial,sub_eq_zero] using result

/-- Eventwise (hence total-variation) bound for every test of the entire
    ordered adaptive matching history, before mixing over external labels. -/
theorem history_distance (owner : E → V) (D : ℕ) (cap : ∀ v,(ownerRow owner v).card≤D)
    (graphical : ∃ f : Perfect E,SimpleEnds owner f.val)
    (choose : ReserveRule E) (valid : ∀ h R,R.Nonempty → choose h R∈R)
    (test : List (E × E) → ℝ) (range : ∀ h,test h∈Set.Icc 0 1) (t : ℕ) (pop : 2*t≤Fintype.card E) :
    |conditionalAverage (univ.filter (fun f : Perfect E => SimpleEnds owner f.val)) (fun f => test (reveal choose f t [] univ))-
      conditionalAverage univ (fun f : Perfect E => test (reveal choose f t [] univ))|≤
      (t:ℝ)*(2*((D+1)*D):ℕ)/((Fintype.card E:ℝ)-2*t+1) := by
  let P := fun f : Perfect E => SimpleEnds owner f.val
  have initial : family P []=univ.filter P := by ext f; simp [family]
  have possible : (family P []).Nonempty := by
    obtain ⟨f,hf⟩ := graphical; exact ⟨f,by simp [P,family,hf]⟩
  haveI : Nonempty (Perfect E) := ⟨graphical.choose⟩
  have rej (h : List (E × E)) (R : Finset E) (free : Residual h R) (x) (hx : x∈R) (f : Perfect E) (hf : f∈family P h) :
      ((R.erase x).filter (fun y => force x y f∉family P h)).card≤2*((D+1)*D) := by
    obtain ⟨simple,obs⟩ := (show SimpleEnds owner f.val ∧ ∀ p∈h,f.val p.1=p.2 by simpa [P,family] using hf)
    apply (card_le_card ?_).trans (risky_count owner f x D cap)
    intro y hy
    obtain ⟨yS,rej⟩ := mem_filter.mp hy
    by_contra safe
    apply rej
    exact mem_filter.mpr ⟨mem_univ _,outside_accepts owner f x y simple safe,history_preserved h free hx yS f obs⟩
  have h := adaptive_comparison P choose valid test range _ rej t [] univ (by intro e; simp) (by simpa using pop) possible
  rw [initial,←proposal_is_uniform choose valid test range t pop] at h
  simpa [P] using h

theorem prescribed_history_rate {m n M D : ℕ} {d : ℝ} (d1 : 1≤d) (np : 0<n)
    (avg : (M:ℝ)=n*d) (deg : (D:ℝ)≤2*d) (early : 4*m≤M) :
    (m:ℝ)*(2*((D+1)*D):ℕ)/((M:ℝ)-2*m+1)≤24*m*d/n := by
  have dp : 0<d := by linarith
  have Np : 0<(n:ℝ) := by exact_mod_cast np
  have Mp : 0<(M:ℝ) := avg ▸ mul_pos Np dp
  have small : 4*(m:ℝ)≤M := by exact_mod_cast early
  have den : (M:ℝ)/2≤M-2*(m:ℝ)+1 := by linarith
  have dq : (D:ℝ)+1≤3*d := by linarith
  have cost := mul_le_mul dq deg (Nat.cast_nonneg (α:=ℝ) D) (by positivity)
  push_cast
  apply (div_le_div_of_nonneg_left (by positivity) (half_pos Mp) den).trans
  rw [avg]
  apply (div_le_div_iff₀ (half_pos (mul_pos Np dp)) Np).mpr
  nlinarith only [mul_le_mul_of_nonneg_right cost (by positivity : 0≤2*(m:ℝ)*n)]
end GTAll.Enumeration
