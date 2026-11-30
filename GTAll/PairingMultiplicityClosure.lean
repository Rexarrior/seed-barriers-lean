import GTAll.BootstrapMarks
namespace GTAll.ClockQueue
open Finset GTAll.Clocks GTAll.Pairing
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- Count ends at v, including a separate incidence for each parallel edge. -/
def marksFrom (owner : E → V) (f : E → E) (A : Finset V) (v : V) :=
  (univ.filter (fun e => owner e=v ∧ owner (f e)∈A)).card

def pairingClosed (owner : E → V) (f : E → E) (R : V → ℕ) (A : Finset V) : Prop :=
  ∀ v,R v≤marksFrom owner f A v → v∈A

/-- Bootstrap closure of the multigraph, the least closed superset of the seeds. -/
noncomputable def pairingClosure (owner : E → V) (f : E → E) (R : V → ℕ) (S : Finset V) : Finset V := by
  classical exact univ.filter (fun v => ∀ A,S⊆A → pairingClosed owner f R A → v∈A)

omit [DecidableEq E] in
theorem multiplicity_closure_least (owner : E → V) (f : E → E) (R : V → ℕ) (S : Finset V) :
    let C := pairingClosure owner f R S
    S⊆C ∧ pairingClosed owner f R C ∧ ∀ A,S⊆A → pairingClosed owner f R A → C⊆A := by
  intro C
  have eq v : v∈C ↔ ∀ A,S⊆A → pairingClosed owner f R A → v∈A := by simp [C,pairingClosure]
  have least : ∀ A,S⊆A → pairingClosed owner f R A → C⊆A := fun A hs hc v hv => (eq v).mp hv A hs hc
  refine ⟨fun v h => (eq v).mpr (fun _ ha _ => ha h),?_,least⟩
  intro v hit;apply (eq v).mpr;intro A hs hc
  apply hc v (hit.trans (card_le_card ?_))
  intro e he;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1,least A hs hc (mem_filter.mp he).2.2⟩

theorem reached_inside_pairing_closure (owner : E → V) (R : V → ℕ) (S : Finset V) (f : E → E)
    (mate : Mate univ f) {s b : Finset E} (p : Reach owner R S f s b) :
    let C := pairingClosure owner f R S
    (∀ e∈b,owner (f e)∈C) ∧ active owner R S b⊆C := by
  let C := pairingClosure owner f R S
  have prop := multiplicity_closure_least owner f R S
  have enter (b : Finset E) (h : ∀ e∈b,owner (f e)∈C) : active owner R S b⊆C := by
    intro v hv;rcases mem_union.mp hv with hs|hit
    · exact prop.1 hs
    · apply prop.2.1 v ((mem_filter.mp hit).2.trans (card_le_card ?_))
      intro e he;obtain ⟨mem,rowid⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_univ _,rowid,h e mem⟩
  induction p with
  | start => exact ⟨by simp,enter _ (by simp)⟩
  | @expose s b r _ hr ha ih =>
    have ok : ∀ e∈insert (f r) b,owner (f e)∈C := by
      intro e he;rcases mem_insert.mp he with rfl|old
      · rw [mate.reverse _ (mem_univ _)];exact ih.2 ha
      · exact ih.1 _ old
    exact ⟨ok,enter _ ok⟩

theorem terminal_multiplicity_closure (owner : E → V) (R : V → ℕ) (S : Finset V) (f : E → E)
    (mate : Mate univ f) {s b : Finset E} (reach : Reach owner R S f s b)
    (stop : ∀ e∈s,owner e∉active owner R S b) :
    active owner R S b=pairingClosure owner f R S := by
  let A := active owner R S b
  apply Subset.antisymm (reached_inside_pairing_closure owner R S f mate reach).2
  apply (multiplicity_closure_least owner f R S).2.2 A subset_union_left
  intro v hit
  by_contra inactive
  have all : univ.filter (fun e => owner e=v ∧ owner (f e)∈A)⊆row owner b v := by
    intro e he
    obtain ⟨own,other⟩ := (mem_filter.mp he).2
    have gone : e∉s := fun hs => stop _ ((remaining_closed owner R S f mate reach).stays _ hs) other
    apply mem_filter.mpr
    exact ⟨Classical.byContradiction (fun no => inactive (own ▸ removed_or_marked owner R S f reach e gone no)),own⟩
  exact inactive (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hit.trans (card_le_card all)⟩))

omit [DecidableEq E] in
theorem multiplicity_closure_on_simple (owner : E → V) (R : V → ℕ) (S : Finset V) (f : E → E)
    (mate : Mate univ f) (simple : SimpleEnds owner f) [DecidableRel (matchGraph owner f mate simple).Adj] :
    pairingClosure owner f R S=GTAll.closure (matchGraph owner f mate simple) R S := by
  let G := matchGraph owner f mate simple
  have eq (A : Finset V) : pairingClosed owner f R A ↔ GTAll.step G R A=A := by
    constructor
    · intro h;apply Subset.antisymm _ (GTAll.subset_step G R A)
      intro v hv;rcases mem_union.mp hv with old|hit
      · exact old
      · apply h v;rw [marksFrom,←active_neighbors owner f mate simple];exact (mem_filter.mp hit).2
    · intro fix v hit
      rw [←fix]
      apply mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      change R v≤(G.neighborFinset v∩A).card
      rw [active_neighbors owner f mate simple];exact hit
  have hm := multiplicity_closure_least owner f R S
  have hs := GTAll.closure_least G R S
  exact Subset.antisymm (hm.2.2 _ hs.1 ((eq _).mpr hs.2.1)) (hs.2.2 _ hm.1 ((eq _).mp hm.2.1))
end GTAll.ClockQueue
