import GTAll.ServiceDomains

namespace GTAll.Service

open Finset GTAll.Revealment GTAll.Energy
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- The random coordinates are the non-loop unordered pairs with at least
    one nonordinary endpoint in the fixed environment. -/
def randomEdges (slow : Finset V) : Finset (Sym2 V) :=
  univ.filter fun e => ¬ e.IsDiag ∧ ∃ v ∈ slow,v ∈ e

private theorem variable_pair {u v : V} {S : Finset V} (hu : u ∈ S) (neq : u ≠ v) :
    s(u,v) ∈ randomEdges S :=
  mem_filter.mpr ⟨mem_univ _,fun h => neq (Sym2.mk_isDiag_iff.mp h),u,hu,Sym2.mem_mk_left _ _⟩

omit [DecidableEq C] in
private theorem same_parents (M : Model V C) (x y : Edges V)
    (same : ∀ i ∈ randomEdges M.slow,x i=y i) (s : State V C) (u : V)
    (slow : u ∈ M.slow) (fresh : u ∉ s.history.map Event.vertex) :
    parents M.threshold x s.history u = parents M.threshold y s.history u := by
  unfold parents
  congr 1
  apply List.filter_congr
  intro e he
  exact same _ (variable_pair slow (fun ne => fresh (List.mem_map.mpr ⟨e,he,ne.symm⟩)))

omit [DecidableEq C] in
private theorem same_calendar (M : Model V C) (x y : Edges V)
    (same : ∀ i ∈ randomEdges M.slow,x i=y i) (T : Finset V) (s : State V C) :
    calendar M.slow M.seed T M.threshold M.delay x s.history =
      calendar M.slow M.seed T M.threshold M.delay y s.history := by
  unfold calendar
  apply biUnion_congr rfl
  intro u _
  by_cases use : u ∈ M.slow ∧ u ∉ T ∧ u ∉ s.history.map Event.vertex
  · simp [proposal,birth,use,same_parents M x y same s u use.1 use.2.2]
  · simp only [proposal,if_neg use]

private theorem same_contacts (M : Model V C) (g : Geometry M) (x y : Edges V)
    (same : ∀ i ∈ randomEdges M.slow,x i=y i) (u : V) (slow : u ∈ M.slow)
    (blocked : Finset C) (vs : List V) (seen : Finset C) :
    contacts M.component u x blocked vs seen = contacts M.component u y blocked vs seen := by
  induction vs generalizing seen with
  | nil => rfl
  | cons v vs ih =>
    cases hv : M.component v with
    | none => simpa [contacts,hv] using ih seen
    | some c =>
      have neq : u ≠ v := by
        rintro rfl
        rw [g.slow _ slow] at hv
        contradiction
      simp only [contacts,hv,same _ (variable_pair slow neq)]
      split <;> simp [ih]

/-- The algorithm on the full cube depends only on the variable original
    edge indicators. Threshold-one internal edges enter through the frozen
    component partition and traversal, and diagonal bits are unused. -/
theorem bundles_on_original_coordinates (M : Model V C) (g : Geometry M)
    (T : Finset V) (blocked : Finset C) (x y : Edges V)
    (same : ∀ i ∈ randomEdges M.slow,x i=y i) (f : ℕ) (s : State V C) :
    bundles M T blocked x f s = bundles M T blocked y f s := by
  have nxt (s : State V C) : next M T blocked x s = next M T blocked y s := by
    have win : winner M T x s = winner M T y s := by simp [winner,same_calendar M x y same T s]
    cases h : next M T blocked x s with
    | none =>
      have hy : winner M T x s = none := by
        cases z : winner M T x s with
        | none => rfl
        | some w => simp [next,z] at h
      simp [next,←win,hy]
    | some q =>
      have props := scheduled_properties M T blocked x s h
      cases wx : winner M T x s with
      | none => simp [next,wx] at h
      | some w =>
        simp [next,wx] at h
        subst q
        simp only [next,←win,wx,Option.map]
        simp [score,same_contacts M g x y same _ props.1,
          same_parents M x y same s _ props.1 props.2.2.1]
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    simp only [bundles,nxt s]
    split <;> simp [ih]

theorem restrict_edge_expect {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι)
    {p : ℝ} (hp : 0<p) (h1 : p<1) (F : Bits {i // i∈I} → ℝ) :
    GTAll.Revealment.expect (fun _ : ι => p) (fun x => F (fun i => x i.1)) =
      GTAll.Revealment.expect (fun _ => p) F := by
  classical
  let E := Equiv.piEquivPiSubtypeProd (fun i => i∈I) (fun _ : ι => Bool)
  let term (w : Bits {i // i∈I} × Bits {i // i∉I}) :=
    mass (fun _ => p) w.1 * mass (fun _ => p) w.2 * F w.1
  have atom (x : Bits ι) : term (E x) = mass (fun _ => p) x * F (fun i => x i.1) := by
    unfold term mass
    convert congrArg (fun z : ℝ => z*F (fun i => x i.1)) (Fintype.prod_subtype_mul_prod_subtype (fun i => i∈I) (fun i => weight p (x i))) using 1; congr 3
    ext i; simp
  have su := Equiv.sum_comp E term
  simp_rw [atom] at su
  rw [Fintype.sum_prod_type] at su
  have unit : (∑ x : Bits {i // i∉I},mass (fun _ => p) x) = 1 := by
    simpa [GTAll.Revealment.expect] using expectation_one (fun _ : {i // i∉I} => p) (fun _ => ⟨hp,h1⟩)
  rw [GTAll.Revealment.expect,su,GTAll.Revealment.expect]
  apply sum_congr rfl
  intro x _
  simp only [term,mul_right_comm _ _ (F x),←mul_sum,unit,mul_one]

end GTAll.Service
