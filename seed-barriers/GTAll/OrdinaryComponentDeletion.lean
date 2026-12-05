import GTAll.OrdinaryExteriorIndependence
import GTAll.OrdinaryPowerSums

namespace GTAll.Quenched
open Finset
open Classical
variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
private theorem walk_closed (G : SimpleGraph W) (T : Finset W)
    (cut : ∀ v∈T,∀ w∉T,¬G.Adj v w) {u v : W} (p : G.Walk u v) (hu : u∈T) : v∈T := by
  induction p with
  | nil => exact hu
  | cons edge _ ih => exact ih (by by_contra no; exact cut _ hu _ no edge)

omit [Fintype W] [DecidableEq W] in
/-- An internal connectedness test and the absence of all cut edges
characterize the actual connected-component support, including for
singletons and the empty vertex set. -/
theorem component_atom_iff (G : SimpleGraph W) (T : Finset W) :
    componentAtom G T ↔ ∃ c : G.ConnectedComponent,c.supp=T := by
  constructor
  · rintro ⟨connected,cut⟩
    obtain ⟨root,paths⟩ := (SimpleGraph.connected_iff_exists_forall_reachable _).mp connected
    refine ⟨G.connectedComponentMk root.val,?_⟩
    ext v
    change G.connectedComponentMk v=G.connectedComponentMk root.val ↔ v∈T
    constructor
    · intro eq
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact eq.symm
      exact walk_closed G T cut p root.property
    · intro hv
      have path := (paths ⟨v,hv⟩).map (SimpleGraph.Embedding.induce (G:=G) (T : Set W)).toHom
      exact (SimpleGraph.ConnectedComponent.sound path).symm
  · rintro ⟨c,eq⟩
    refine ⟨eq ▸ c.connected_induce_supp,?_⟩
    intro v hv w hw edge
    have inside : v∈c.supp := eq ▸ hv
    apply hw
    change w∈(T:Set W); rw [←eq]; exact (c.mem_supp_congr_adj edge).mp inside

omit [Fintype W] [DecidableEq W] in
private theorem induce_cut_path (G : SimpleGraph W) (T : Finset W)
    (cut : ∀ v∈T,∀ w∉T,¬G.Adj v w) {u v : W} (p : G.Walk u v)
    (hu : u∉T) (hv : v∉T) : (G.induce {w | w∉T}).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons u w v edge _ ih =>
    have hw : w∉T := fun hit => cut w hit u hu edge.symm
    obtain ⟨pt⟩ := ih hw hv
    exact ⟨pt.cons (show (G.induce {x | x∉T}).Adj ⟨u,hu⟩ ⟨w,hw⟩ from edge)⟩

private theorem root_size_formula {A : Type*} [Fintype A] (G : SimpleGraph A) (u : A) [DecidablePred (G.Reachable u)] :
    ordinaryRootSize G u=(univ.filter (fun v => G.Reachable u v)).card := by
  unfold ordinaryRootSize
  apply congrArg Finset.card
  ext v; simp only [mem_filter,mem_univ,true_and]

private theorem outside_root_size (G : SimpleGraph W) (T : Finset W) (v : {w : W // w∉T}) :
    ordinaryRootSize (G.induce {w | w∉T}) v≤ordinaryRootSize G v.val := by
  rw [root_size_formula,root_size_formula]; apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.map (SimpleGraph.Embedding.induce (G:=G) _).toHom⟩

/-- Deleting any set weakly decreases every positive component power
sum. For a whole component the removed contribution is exactly its
power, since paths in the complement never pass through that component. -/
theorem exterior_power_sum (G : SimpleGraph W) (T : Finset W) (j : ℕ) :
    ordinaryPower (G.induce {w | w∉T}) (j+1)≤ordinaryPower G (j+1) ∧
    (componentAtom G T → ordinaryPower G (j+1)=(T.card:ℝ)^(j+1)+ordinaryPower (G.induce {w | w∉T}) (j+1)) := by
  let X := G.induce {w | w∉T}
  let s (w : W) := (ordinaryRootSize G w:ℝ)^j
  have split : (∑ w : W,s w)=(∑ w∈T,s w)+∑ w : {w : W // w∉T},s w.val := by
    rw [←sum_subtype (s:=Tᶜ) (p:=fun w => w∉T) (fun w => mem_compl)]
    exact (sum_add_sum_compl T s).symm
  have full : ordinaryPower G (j+1)=∑ w : W,s w := ordinary_power_roots G j
  rw [full,split,ordinary_power_roots]
  constructor
  · have sub := sum_le_sum (s:=univ) (fun (w : {w : W // w∉T}) _ => pow_le_pow_left₀
        (show 0≤(ordinaryRootSize X w:ℝ) by positivity) (show (ordinaryRootSize X w:ℝ)≤ordinaryRootSize G w.val by exact_mod_cast outside_root_size G T w) j)
    exact sub.trans (le_add_of_nonneg_left (sum_nonneg (fun _ _ => by dsimp [s]; positivity)))
  · intro atom
    obtain ⟨comp,eq⟩ := (component_atom_iff G T).mp atom
    have inside (u : W) (hu : u∈T) : ordinaryRootSize G u=T.card := by
      unfold ordinaryRootSize
      congr 1
      ext w
      have he (v : W) : G.connectedComponentMk v=comp ↔ v∈T := by change v∈comp.supp ↔ v∈(T:Set W); rw [eq]
      have hu' : G.connectedComponentMk u=comp := (he u).mpr hu
      simp only [mem_filter,mem_univ,true_and,←SimpleGraph.ConnectedComponent.eq,hu']
      exact ⟨fun h => (he w).mp h.symm,fun h => ((he w).mpr h).symm⟩
    have outside (u : {w : W // w∉T}) : ordinaryRootSize X u=ordinaryRootSize G u.val := by
      rw [root_size_formula,root_size_formula]
      apply card_bij (fun w _ => w.val)
      · intro w hw
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.map (SimpleGraph.Embedding.induce (G:=G) _).toHom⟩
      · exact fun _ _ _ _ eq => Subtype.ext eq
      · intro w hw
        obtain ⟨p⟩ := (mem_filter.mp hw).2
        have out : w∉T := fun h => u.property (walk_closed G T atom.2 p.reverse h)
        exact ⟨⟨w,out⟩,mem_filter.mpr ⟨mem_univ _,induce_cut_path G T atom.2 p u.property out⟩,rfl⟩
    have price : (∑ w∈T,s w)=(T.card:ℝ)^(j+1) := by
      rw [sum_congr rfl (fun w hw => show s w=(T.card:ℝ)^j by simp [s,inside w hw])]
      simp [nsmul_eq_mul,pow_succ,mul_comm]
    simp only [price]
    congr 1
    exact sum_congr rfl (fun w _ => congrArg (fun z : ℕ => (z:ℝ)^j) (outside w).symm)

end GTAll.Quenched
