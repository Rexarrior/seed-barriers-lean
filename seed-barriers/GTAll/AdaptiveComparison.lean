import GTAll.FibreAverage

namespace GTAll.Enumeration
open Finset
open scoped Classical
set_option autoImplicit false

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The history contains the actual ordered oriented pairs, with newest first.
    The reserve rule sees all prior pairs and the remaining ends. -/
abbrev ReserveRule (E : Type*) := List (E × E) → Finset E → E

def reveal (choose : ReserveRule E) (f : Perfect E) : ℕ → List (E × E) → Finset E → List (E × E)
  | 0,h,_ => h
  | t+1,h,R =>
    let x := choose h R
    let y := f.val x
    reveal choose f t ((x,y)::h) ((R.erase x).erase y)

noncomputable def proposal (choose : ReserveRule E) (test : List (E × E) → ℝ) :
    ℕ → List (E × E) → Finset E → ℝ
  | 0,h,_ => test h
  | t+1,h,R =>
    let x := choose h R
    conditionalAverage (R.erase x) (fun y => proposal choose test t ((x,y)::h) ((R.erase x).erase y))

omit [Fintype E] in
theorem proposal_range (choose : ReserveRule E) (test : List (E × E) → ℝ) (range : ∀ h,test h∈Set.Icc 0 1)
    (t) (h : List (E × E)) (R : Finset E) : proposal choose test t h R∈Set.Icc 0 1 := by
  induction t generalizing h R with
  | zero => exact range h
  | succ t ih => exact conditional_range _ _ (fun _ _ => ih _ _)

noncomputable def family (P : Perfect E → Prop) (h : List (E × E)) : Finset (Perfect E) :=
  univ.filter (fun f => P f ∧ ∀ p∈h,f.val p.1=p.2)

theorem family_cons (P : Perfect E → Prop) (h : List (E × E)) (x y : E) :
    family P ((x,y)::h)=(family P h).filter (fun f => f.val x=y) := by
  ext f; simp [family,and_left_comm,and_assoc,and_comm]

def Residual (h : List (E × E)) (R : Finset E) : Prop :=
  ∀ e,e∈R ↔ ∀ p∈h,e≠p.1 ∧ e≠p.2

omit [Fintype E] in
private theorem residual_cons {h : List (E × E)} {R : Finset E} (fresh : Residual h R) (x y : E) :
    Residual ((x,y)::h) ((R.erase x).erase y) := by
  intro e
  simp [fresh e,and_assoc,and_left_comm,and_comm]

private theorem stays_residual {P : Perfect E → Prop} {h : List (E × E)} {R : Finset E} (fresh : Residual h R)
    {x : E} (hx : x∈R) (f : Perfect E) (hf : f∈family P h) : f.val x∈R.erase x := by
  obtain ⟨_,obs⟩ := (show P f ∧ ∀ p∈h,f.val p.1=p.2 by simpa [family] using hf)
  refine mem_erase.mpr ⟨f.property.moves _ (mem_univ _),(fresh _).mpr ?_⟩
  intro p hp
  obtain ⟨a,b⟩ := (fresh x).mp hx p hp
  have v := obs p hp
  have rev := f.property.reverse p.1 (mem_univ _)
  rw [v] at rev
  constructor
  · intro eq; apply b; rw [←f.property.reverse x (mem_univ _),eq,v]
  · intro eq; apply a; rw [←f.property.reverse x (mem_univ _),eq,rev]

set_option maxHeartbeats 1500000 in
/-- Recursive comparison with uniformly proposed partners. The only defect
    at each step is the count of proposals rejected from the actual fibre;
    zero-count unreachable histories do not require a conditional law. -/
theorem adaptive_comparison (P : Perfect E → Prop) (choose : ReserveRule E)
    (valid : ∀ h R,R.Nonempty → choose h R∈R) (test : List (E × E) → ℝ) (range : ∀ h,test h∈Set.Icc 0 1)
    (b : ℕ) (reject : ∀ (h : List (E × E)) (R : Finset E),Residual h R → ∀ x∈R,∀ f∈family P h,
      ((R.erase x).filter (fun y => force x y f∉family P h)).card≤b)
    (t : ℕ) (h : List (E × E)) (R : Finset E) (free : Residual h R) (pop : 2*t≤R.card)
    (possible : (family P h).Nonempty) :
    |conditionalAverage (family P h) (fun f => test (reveal choose f t h R))-proposal choose test t h R|≤
      t*(b:ℝ)/(R.card-2*t+1:ℝ) := by
  induction t generalizing h R with
  | zero =>
    have hsum : conditionalAverage (family P h) (fun _ => test h)=test h := by
      have pos : 0<((family P h).card:ℝ) := by exact_mod_cast card_pos.mpr possible
      simp [conditionalAverage,ne_of_gt pos]
    simp [reveal,proposal,hsum]
  | succ t ih =>
    let H := family P h
    let x := choose h R
    let S := R.erase x
    have need : 2≤R.card := by omega
    have hx : x∈R := valid h R (card_pos.mp (by omega))
    have sizeS : S.card=R.card-1 := card_erase_of_mem hx
    have nonemptyS : S.Nonempty := card_pos.mp (by omega)
    let G := fun y => proposal choose test t ((x,y)::h) (S.erase y)
    let W := fun f : Perfect E => test (reveal choose f (t+1) h R)
    let next := fun y => conditionalAverage (family P ((x,y)::h)) W
    have castPop : 2*((t:ℝ)+1)≤R.card := by exact_mod_cast pop
    have denom : 0<(R.card:ℝ)-2*(t+1)+1 := by linarith
    have inS (f) (hf : f∈H) := stays_residual free hx f hf
    have d : conditionalAverage H W=conditionalAverage H (fun f => next (f.val x)) := by
      simpa [H,next,family_cons] using local_average_disintegration H (fun f => f.val x) W
    have bound (f) (hf : f∈H) : |next (f.val x)-G (f.val x)|≤(t:ℝ)*b/((R.card:ℝ)-2*(t+1)+1) := by
      let y := f.val x
      have hy := inS f hf
      have nextH : f∈family P ((x,y)::h) := by rw [family_cons]; exact mem_filter.mpr ⟨hf,rfl⟩
      have card2 : (S.erase y).card=R.card-2 := by rw [card_erase_of_mem hy,sizeS]; omega
      have rec := ih ((x,y)::h) (S.erase y) (residual_cons free x y) (by omega) ⟨f,nextH⟩
      have same : next y=conditionalAverage (family P ((x,y)::h)) (fun g => test (reveal choose g t ((x,y)::h) (S.erase y))) := by
        unfold next conditionalAverage; congr 1; apply sum_congr rfl
        intro g hg
        rw [family_cons] at hg
        have pair : g.val x=y := (mem_filter.mp hg).2
        simp only [W,reveal]; change test (reveal choose g t ((x,g.val x)::h) (S.erase (g.val x)))=_
        rw [pair]
      rw [same]
      convert rec using 1; rw [card2,Nat.cast_sub need]; push_cast; ring
    have B0 : 0≤(t:ℝ)*b/((R.card:ℝ)-2*(t+1)+1) := by positivity
    have hdiff := conditional_distance H (fun f : Perfect E => next (f.val x)) (fun f : Perfect E => G (f.val x)) B0 bound
    have step := switch_kernel x H S possible nonemptyS (not_mem_erase x R) inS b (reject h R free x hx)
      G (fun y _ => proposal_range choose test range t _ _)
    rw [average_subtype H (fun f : Perfect E => G (f.val x)),average_subtype S G] at step
    have gap : (b:ℝ)/S.card≤b/((R.card:ℝ)-2*(t+1)+1) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) denom
      rw [sizeS,Nat.cast_sub (by omega : 1≤R.card)]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) t]
    change |conditionalAverage H W-conditionalAverage S G|≤_
    rw [d]
    let v := (R.card:ℝ)-2*(t+1)+1
    have cost : |conditionalAverage H (fun f => G (f.val x))-conditionalAverage S G|≤(b:ℝ)/v := step.trans gap
    calc
      _ ≤ |conditionalAverage H (fun f => next (f.val x))-conditionalAverage H (fun f => G (f.val x))|+
          |conditionalAverage H (fun f => G (f.val x))-conditionalAverage S G| := abs_sub_le _ _ _
      _ ≤ (t:ℝ)*b/v+b/v := add_le_add hdiff cost
      _ = _ := by dsimp [v]; push_cast; ring
end GTAll.Enumeration
