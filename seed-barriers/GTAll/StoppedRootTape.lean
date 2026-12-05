import GTAll.OrdinaryComponentExploration
import GTAll.OrdinaryExplorationLaw

namespace GTAll.Quenched
open Finset GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

def rootActive (u : V) (x : Cell n V → Bool) (t : ℕ) := active {u} (fun _ => 1) x t

def rootLive (u : V) (x : Cell n V → Bool) (h : ℕ) : Prop :=
  ∀ t≤h,t<(rootActive u x t).card

/-- The continue/stop decision only observes rows strictly earlier than
    the next one, even though survival selection depends on the array. -/
theorem root_past (u : V) (h : ℕ) (x y : Cell n V → Bool)
    (same : ∀ c : Cell n V,c.1.val<h → x c=y c) :
    (∀ t≤h,rootActive u x t=rootActive u y t) ∧ (rootLive u x h ↔ rootLive u y h) := by
  have eq (t : ℕ) (le : t≤h) : rootActive u x t=rootActive u y t := by
    unfold rootActive active
    congr 1
    apply filter_congr
    intro v _
    rw [count_past x y t (fun c lt => same c (lt.trans_le le)) v]
  exact ⟨eq,forall₂_congr (fun t ht => by rw [eq t ht])⟩

/-- Identification of every predictable decision and every physical
    active set before the terminal rank on the actual graph. -/
theorem physical_root_live (u : V) (room : Fintype.card V≤n) (b : Address n V → Bool) :
    let x := latent {u} (fun _ => 1) b
    let T := (closure (graph b) (fun _ => 1) {u}).card
    (∀ h,rootLive u x h ↔ h<T) ∧ (rootActive u x T).card=T ∧
      ∀ h≤T,(rootActive u x h).card≤T := by
  let x := latent {u} (fun _ => 1) b
  let T := (closure (graph b) (fun _ => 1) {u}).card
  have cert := graph_extinction room {u} (fun _ => 1) b
  have atT : (rootActive u x T).card=T := cert.2.1
  change (∀ h,rootLive u x h ↔ h<T) ∧ (rootActive u x T).card=T ∧ ∀ h≤T,(rootActive u x h).card≤T
  refine ⟨?_,atT,?_⟩
  · intro h
    constructor
    · intro live; by_contra! stop
      have bad := live T stop
      omega
    · exact fun ahead t past => cert.2.2 t (past.trans_lt ahead)
  · intro h le
    rw [←atT]
    apply card_le_card
    unfold rootActive active
    apply union_subset_union_right
    intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _,(mem_filter.mp hv).2.trans ?_⟩
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi).2.1.trans_le le),(mem_filter.mp hi).2.2⟩

/-- For threshold one, a row adds exactly the marked targets that were
    inactive before it. In particular the seeded root never adds a birth. -/
theorem root_row_growth (u : V) (x : Cell n V → Bool) (i : Fin n) :
    (rootActive u x (i.val+1)).card=(rootActive u x i.val).card+
      (univ.filter (fun v => v∉rootActive u x i.val ∧ x (i,v)=true)).card := by
  let A := rootActive u x i.val
  let D := univ.filter (fun v => v∉A ∧ x (i,v)=true)
  have update : rootActive u x (i.val+1)=A∪D := by
    ext v
    simp only [rootActive,active,A,D,mem_union,mem_filter,mem_univ,true_and,mem_singleton] 
    rw [count_step]
    by_cases root : v=u <;> by_cases past : 1≤count x i.val v <;> cases bit : x (i,v) <;> simp_all [bit]
  have off : Disjoint A D := disjoint_left.mpr (fun _ hA hD => (mem_filter.mp hD).2.1 hA)
  rw [update,card_union_of_disjoint off]

end GTAll.Quenched
