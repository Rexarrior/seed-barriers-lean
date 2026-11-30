import GTAll.FirstHit

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset Fintype

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- On a nested chain of hit sets the first crossing selects independent
    per-row cells. An endpoint test with the corresponding conditional mean
    bounds the probability of observing a large aggregate at any earlier rank. -/
theorem normalized_maximal (p : X → ℝ) (non : ∀ x,0≤p x) (s : ℕ → Finset X) (mono : Monotone s)
    (z : ℕ → ℝ) (H : ℕ) (U : (I → X) → ℝ) {e : ℝ} (ep : 0≤e)
    (mean : ∀ t≤H,∀ w : I → X,
      (∑ y∈piFinset (hitCell (s t) w),weight p y*U y)=
        (z t*aggregate p (s t) w)*∑ y∈piFinset (hitCell (s t) w),weight p y) :
    e^2*(∑ w : I → X,if ∃ t≤H,e≤|z t*aggregate p (s t) w| then weight p w else 0)≤
      ∑ w : I → X,weight p w*(U w)^2 := by
  classical
  let b := fun t (w : I → X) => decide (e≤|z t*aggregate p (s t) w|)
  let rank := fun w => firstExcess (fun t => b t w=true) H
  let tag := fun w => (rank w,fun i => observe (s (rank w)) (w i))
  let bad := univ.filter (fun w : I → X => rank w≤H)
  let A := bad.image tag
  let fiber := fun a => univ.filter (fun w => tag w=a)
  have reps (a) (ha : a∈A) : ∃ w∈bad,tag w=a := mem_image.mp ha
  let witness := fun a : ↥A => Classical.choose (reps a.val a.property)
  have law (a : ↥A) : witness a∈bad ∧ tag (witness a)=a.val := (reps a.val a.property).choose_spec
  let level := fun a => if h : a∈A then z a.1*aggregate p (s a.1) (witness ⟨a,h⟩) else 0
  have hit (a) (ha : a∈A) : e≤|level a| := by
    let w := witness ⟨a,ha⟩
    have le : rank w≤H := (mem_filter.mp (law ⟨a,ha⟩).1).2
    have t : rank w=a.1 := congrArg Prod.fst (law ⟨a,ha⟩).2
    have bnd : e≤|z (rank w)*aggregate p (s (rank w)) w| := of_decide_eq_true (hit_at_first (fun t => b t w=true) le)
    simpa only [level,dif_pos ha,←t] using bnd
  have cells (a) (ha : a∈A) : (∑ y∈fiber a,weight p y*U y)=level a*∑ y∈fiber a,weight p y := by
    let w := witness ⟨a,ha⟩
    have le : rank w≤H := (mem_filter.mp (law ⟨a,ha⟩).1).2
    have tagW : tag w=a := (law ⟨a,ha⟩).2
    have obs (t : ℕ) (x y : I → X) (eq : ∀ i,observe (s t) (x i)=observe (s t) (y i)) : b t x=b t y := by
      simp [b,aggregate_same (s:=s t) (u:=s t) (by rfl) p eq]
    have eq : fiber a=piFinset (hitCell (s (rank w)) w) := by
      dsimp only [fiber]; rw [←tagW]; exact first_cross_cell s mono b H obs w le
    have t : rank w=a.1 := congrArg Prod.fst tagW
    rw [eq]; simpa only [level,dif_pos ha,←t] using mean (rank w) le w
  have dis : (A:Set _).PairwiseDisjoint fiber := by
    intro a _ b _ ne; apply Finset.disjoint_left.mpr
    intro w ha hb; exact ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have unionEq : A.biUnion fiber=bad := by
    ext w; constructor
    · intro h
      obtain ⟨a,ha,hw⟩ := mem_biUnion.mp h
      obtain ⟨v,hv,rfl⟩ := reps a ha
      have t : rank w=rank v := congrArg Prod.fst (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _,t ▸ (mem_filter.mp hv).2⟩
    · intro hw; exact mem_biUnion.mpr ⟨tag w,mem_image_of_mem _ hw,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have ex (w) : (∃ t≤H,e≤|z t*aggregate p (s t) w|) ↔ rank w≤H := by
    constructor
    · rintro ⟨t,ht,h⟩; exact (first_le_of_hit _ ht (decide_eq_true h)).trans ht
    · intro ht; exact ⟨rank w,ht,of_decide_eq_true (hit_at_first (fun t => b t w=true) ht)⟩
  have result := maximal_cells (weight p) U (fun w => prod_nonneg (fun _ _ => non _)) A fiber dis level ep hit cells
  rw [unionEq] at result
  simpa only [ex,←sum_filter] using result

end GTAll.HitTimes
