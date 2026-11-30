import GTAll.QuenchedOriginalServiceSoundness
namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Marks
open scoped Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Once an ordinary label has served, every vertex of its component has
served at the same numerical deadline, even inside a complete tie class. -/
theorem served_component_at_same_deadline (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (whole : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (b : Edges V) (t : ℝ) {u v : V} {c : C} (served : ServedBy M order b t u)
    (left : M.component u=some c) (right : M.component v=some c) : ServedBy M order b t v := by
  let B := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  have gB : Geometry B := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  let s := initial order (∅ : Finset C)
  let past := bundles B ∅ ∅ b (Fintype.card V+1) s
  have valid := valid_prefix B gB ∅ ∅ b (Fintype.card V+1) s (initial_valid B order ∅ unique fixed) past List.prefix_rfl
  have closed := final_closed B gB ∅ b (Fintype.card V+1) s (initial_closed B order b fixed whole gB)
  obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp served)
  exact closed.1 c (valid.seen e he c (by rw [eq]; exact left)) v right

variable {n : ℕ}
local instance (priority := 2000) roundServiceEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Each synchronous bootstrap round on the original graph is completed by
the corresponding deterministic sum-of-delays deadline of the same physical
scheduler. No probabilistic timing, tie-exclusion or order hypothesis. -/
theorem original_synchronous_rounds_served {N : ℕ} (r : Fin n → ℕ) (positive : ∀ v,0<r v)
    (x : Address N (Fin n) → Bool) (S : Finset (Fin n)) (delay : Fin n → ℝ) (delay0 : ∀ v,0≤delay v)
    (ord scan : Equiv.Perm (Fin n)) (walk : ((graph x).induce {v | r v=1}).ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    let H := (graph x).induce {v | r v=1}
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    let b (e : Sym2 (Fin n)) := x (.inl e)
    let D := ∑ v,delay v
    ∀ j v,v∈(step (graph x) r)^[j] S → ServedBy M order b (((j:ℝ)+1)*D) v := by
  intro H M order b D
  have geo : Geometry M := labelled_service_geometry r H S delay scan walk n (n+1) none
  have uniq := graph_initial_nodup r H S _ (labelOrder_unique ord)
  have fixed : ∀ a∈order,M.component a.2=some a.1 := fun a h => ((graph_initial_mem r H S _ _ _).mp h).2.1
  have whole : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order := by
    intro a ha v hv
    exact (graph_initial_mem r H S _ v a.1).mpr ⟨labelOrder_covers _ _,hv,((graph_initial_mem r H S _ _ _).mp ha).2.2⟩
  have small (v : Fin n) : delay v≤D := single_le_sum (fun i _ => delay0 i) (mem_univ v)
  have dn : 0≤D := sum_nonneg (fun v _ => delay0 v)
  have seed (v : Fin n) (vs : v∈S) : ServedBy M order b D v := by
    by_cases one : r v=1
    · let c := H.connectedComponentMk ⟨v,one⟩
      have member : ordinaryComponent r H v=some c := by simp only [ordinaryComponent,dif_pos one,c]
      exact timeZero_served M order b D ((graph_initial_mem r H S _ v c).mpr ⟨labelOrder_covers _ _,member,v,vs,member⟩)
    · have slow : v∈M.slow := mem_filter.mpr ⟨mem_univ _,by have := positive v; omega⟩
      exact servedBy_mono M order b (small v) (slow_seed_due M geo order uniq fixed b v slow vs)
  intro j
  induction j with
  | zero => intro v hv; simpa using seed v hv
  | succ j ih =>
    intro v hv
    let A := (step (graph x) r)^[j] S
    let t := ((j:ℝ)+1)*D
    have tn : 0≤t := mul_nonneg (by positivity) dn
    have nextTime : (((j+1:ℕ):ℝ)+1)*D=t+D := by dsimp only [t]; push_cast; ring
    rw [nextTime]
    rw [Function.iterate_succ_apply'] at hv
    rcases mem_union.mp hv with prev | new
    · exact servedBy_mono M order b (le_add_of_nonneg_right dn) (ih v prev)
    have enough : r v≤((graph x).neighborFinset v∩A).card := (mem_filter.mp new).2
    by_cases one : r v=1
    · have nonempty : 0<((graph x).neighborFinset v∩A).card := by simpa only [one] using enough
      obtain ⟨u,hu⟩ := card_pos.mp nonempty
      have adj := ((graph x).mem_neighborFinset v u).mp (mem_inter.mp hu).1
      have prev := ih u (mem_inter.mp hu).2
      let c := H.connectedComponentMk ⟨v,one⟩
      have cv : M.component v=some c := by simp [M,graphModel,ordinaryComponent,one,c]
      apply servedBy_mono M order b (le_add_of_nonneg_right dn)
      by_cases ou : r u=1
      · have path : H.Adj ⟨v,one⟩ ⟨u,ou⟩ := adj
        have cu : M.component u=some c := by
          change ordinaryComponent r H u=some c
          simp only [ordinaryComponent,dif_pos ou,Option.some.injEq]
          exact (SimpleGraph.ConnectedComponent.sound path.reachable).symm
        exact served_component_at_same_deadline M geo order uniq fixed whole b t prev cu cv
      · have slow : u∈M.slow := mem_filter.mpr ⟨mem_univ _,by have := positive u; omega⟩
        exact component_due M geo order fixed whole b t u v v c slow prev (labelOrder_covers scan v) adj.symm.2 cv cv
    · have slow : v∈M.slow := mem_filter.mpr ⟨mem_univ _,by have := positive v; omega⟩
      by_cases seeded : v∈S
      · exact servedBy_mono M order b (le_add_of_nonneg_left tn) (seed v seeded)
      · apply servedBy_mono M order b (add_le_add_left (small v) t)
        apply slow_parents_due M geo order uniq fixed (fun w _ => delay0 w) b v slow seeded (positive v)
          ((graph x).neighborFinset v∩A) enough t tn
        intro u hu
        exact ⟨ih u (mem_inter.mp hu).2,(((graph x).mem_neighborFinset v u).mp (mem_inter.mp hu).1).2⟩
end GTAll.Service
