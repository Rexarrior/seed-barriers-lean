import GTAll.Addresses

namespace GTAll.Marks
open Finset MeasureTheory
open Classical
variable {I J : Type*}

structure RoutedCell (I J : Type*) where
  dst : I
  src : J
  bit : Bool

/-- Both the next output cell and its input address may depend on every
    earlier assignment, so the U/J interleaving can vary with the graph. -/
def routed (pick : List (RoutedCell I J) → I × J) (value : I → J → Bool) :
    ℕ → List (RoutedCell I J)
  | 0 => []
  | k+1 =>
    let P := routed pick value k
    let a := pick P
    P++[⟨a.1,a.2,value a.1 a.2⟩]

def readRouted (pick : List (RoutedCell I J) → I × J) (x : J → Bool) (k : ℕ) :=
  routed pick (fun _ j => x j) k

def targetRouted (pick : List (RoutedCell I J) → I × J) (y : I → Bool) (k : ℕ) :=
  routed pick (fun i _ => y i) k

private theorem routed_bits (pick : List (RoutedCell I J) → I × J) (value : I → J → Bool)
    (k) (a : RoutedCell I J) (ha : a∈routed pick value k) : a.bit=value a.dst a.src := by
  induction k with
  | zero => simp [routed] at ha
  | succ k ih =>
    rcases List.mem_append.mp ha with old | last
    · exact ih old
    · obtain rfl := List.mem_singleton.mp last; rfl

theorem routed_trace_length (pick : List (RoutedCell I J) → I × J) (value : I → J → Bool)
    (k) : (routed pick value k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [routed,ih]

theorem routed_prefix (pick : List (RoutedCell I J) → I × J) (value : I → J → Bool)
    {k n : ℕ} (h : k≤n) : routed pick value k <+: routed pick value n := by
  induction n,h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (List.prefix_append _ _)

/-- Fixing the input values at precisely the addresses used to write a
    specified completed output forces the entire same interleaving. -/
theorem routed_fiber_trace (pick : List (RoutedCell I J) → I × J) (x : J → Bool) (y : I → Bool) (k) :
    readRouted pick x k=targetRouted pick y k ↔ ∀ a∈targetRouted pick y k,x a.src=y a.dst := by
  constructor
  · intro eq a ha
    have mem : a∈readRouted pick x k := eq.symm ▸ ha
    have left := routed_bits pick (fun _ j => x j) k a mem
    have right := routed_bits pick (fun i _ => y i) k a ha
    exact left.symm.trans right
  · induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro all
      let P := targetRouted pick y k
      let next := pick P
      have atHead := all ⟨next.1,next.2,y next.1⟩ (List.mem_append_right _ List.mem_cons_self)
      have old := ih (fun a ha => all a (List.mem_append_left _ ha))
      let Q := readRouted pick x k
      change Q++[⟨(pick Q).1,(pick Q).2,x (pick Q).2⟩] = P++[⟨next.1,next.2,y next.1⟩]
      change Q=P at old
      rw [old]
      change x next.2=y next.1 at atHead
      simp only [show pick P=next from rfl,atHead]

noncomputable def unpackRouted (Q : List (RoutedCell I J)) (i : I) : Bool :=
  if hi : ∃ a∈Q,a.dst=i then (Classical.choose hi).bit else false

private theorem unpack_cell (Q : List (RoutedCell I J)) (distinct : (Q.map RoutedCell.dst).Nodup) (a : RoutedCell I J) (member : a∈Q) :
    unpackRouted Q a.dst=a.bit := by
  have unique (x y : RoutedCell I J) (hx : x∈Q) (hy : y∈Q) (eq : x.dst=y.dst) : x=y :=
    List.inj_on_of_nodup_map distinct hx hy eq
  let h : ∃ b∈Q,b.dst=a.dst := ⟨a,member,rfl⟩
  rw [unpackRouted,dif_pos h]
  exact congrArg RoutedCell.bit (unique _ _ (Classical.choose_spec h).1 member (Classical.choose_spec h).2)

theorem routed_output_fiber [Fintype I] [DecidableEq I] (pick : List (RoutedCell I J) → I × J) (x : J → Bool) (y : I → Bool)
    (distinct : ∀ value : I → J → Bool,((routed pick value (Fintype.card I)).map RoutedCell.dst).Nodup) :
    let n := Fintype.card I
    unpackRouted (readRouted pick x n)=y ↔ ∀ a∈targetRouted pick y n,x a.src=y a.dst := by
  let n := Fintype.card I
  let R := readRouted pick x n
  let T := targetRouted pick y n
  constructor
  · intro eq
    have matchBits : ∀ a∈R,x a.src=y a.dst := by
      intro a mem
      have bit := routed_bits pick (fun _ j => x j) n a mem
      exact bit.symm.trans ((unpack_cell R (distinct _) _ mem).symm.trans (congrFun eq a.dst))
    have lift (k : ℕ) (ok : k≤n) : readRouted pick x k <+: R :=
      routed_prefix pick (fun _ j => x j) ok
    have same : ∀ k≤n,readRouted pick x k=targetRouted pick y k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        let P := readRouted pick x k
        let a := pick P
        have inR : (⟨a.1,a.2,x a.2⟩ : RoutedCell I J)∈R :=
          (lift (k+1) hk).sublist.subset (List.mem_append_right _ List.mem_cons_self)
        have bit := matchBits _ inR
        have prev := ih (by omega)
        let Q := targetRouted pick y k
        change P++[⟨a.1,a.2,x a.2⟩]=Q++[⟨(pick Q).1,(pick Q).2,y (pick Q).1⟩]
        change P=Q at prev
        rw [←prev]
        change x a.2=y a.1 at bit
        simp only [show pick P=a from rfl,bit]
    rw [←same n le_rfl]
    exact matchBits
  · intro on
    have eq := (routed_fiber_trace pick x y n).mpr on
    change unpackRouted R=y
    have full : (T.map RoutedCell.dst).toFinset=univ := by
      apply eq_univ_of_card
      have nd : (T.map RoutedCell.dst).Nodup := distinct _
      rw [List.toFinset_card_of_nodup nd,List.length_map]
      exact routed_trace_length pick _ n
    funext i
    have used : i∈(T.map RoutedCell.dst).toFinset := full ▸ mem_univ _
    obtain ⟨a,member,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
    rw [show R=T from eq,unpack_cell T (distinct _) _ member]
    exact routed_bits pick (fun i _ => y i) n a member

end GTAll.Marks
