import GTAll.PhysicalRank

namespace GTAll.Service
open Finset GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

omit [Fintype C] in
private theorem full_agrees (M : Model V C) (g : Geometry M) (order : List (C × V))
    (a b : Edges V) (same : ∀ e∈randomEdges M.slow,a e=b e) (t : ℝ) :
    fullHistory M order a t=fullHistory M order b t := by
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  exact congrArg (fun l : List (Bundle V C) => (l.foldl (appendBundle M) (initial order ∅)).history)
    (bundles_on_original_coordinates A ga ∅ ∅ a b same (Fintype.card V+1) (initial order ∅))

omit [Fintype C] in
private theorem missing_agrees (M : Model V C) (g : Geometry M) (order : List (C × V)) (t : ℝ)
    (e : Sym2 V) (a b : Edges V) (same : ∀ i∈randomEdges M.slow,a i=b i) :
    missingSources M order t e a=missingSources M order t e b := by
  have update (i) (hi : i∈randomEdges M.slow) :
      Function.update a e false i=Function.update b e false i := by
    by_cases h : i=e
    · subst i; rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne h,Function.update_of_ne h,same i hi]
  unfold missingSources upperSources ServedBy
  rw [bundles_on_original_coordinates M g ∅ ∅ a b same,full_agrees M g order _ _ update t]

/-- Equation (ae-rank) directly on the original unfixed undirected
    coordinates. The upper source set and full forced-lower absence are
    computed from the fixed numerical delays and original exact seed set. -/
theorem actual_rank_lambda (M : Model V C) (g : Geometry M)
    (partition : ∀ v,M.component v=none ↔ v∈M.slow)
    (threshold : ∀ v∈M.slow,2≤M.threshold v) (bpos : 0<M.massCap)
    (order : List (C × V)) (unique : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (delay : ∀ u∈M.slow,0≤M.delay u) (t : ℝ) (nn : 0≤t) (deadline : M.deadline=some t)
    {p : ℝ} (hp : 0<p) (h1 : p<1) (ε : 0<1-(1+u₀ M p)*gain M p) :
    let I := randomEdges M.slow
    (∑ e∈I,p*(1-p)*GTAll.Revealment.expect (fun _ : {i // i∈I} => p)
      (fun y => ((missingSources M order t e (Function.update (liftFree I y) e true)).card:ℝ))) ≤
      gain M p*(M.massCap+u₀ M p*M.serviceCap)/(1-(1+u₀ M p)*gain M p) := by
  let I := randomEdges M.slow
  let s := initial order (∅ : Finset C)
  let cost (b : Edges V) : ℝ := slowTotal M ((bundles M ∅ ∅ b M.serviceCap s).foldl (appendBundle M) s).history
  have all := rank_moment M g order unique fixed complete delay
    (fun u hu => lt_of_lt_of_le (by decide : 0<2) (threshold u hu)) t nn deadline hp h1
  have cost0 : cost=L M order (∅,∅) := by
    funext y
    have ext0 : GTAll.Energy.exterior (∅ : Finset (Sym2 V)) y=y := by funext i; simp [GTAll.Energy.exterior,splice]
    simp [cost,s,L,finalHistory,simulation,removed,incident,ext0]
  have maxcost : GTAll.Revealment.expect (fun _ => p) cost≤maxExpected p (L M order) :=
    cost0 ▸ score_expect_bound p (L M order) (∅,∅)
  have nnCost : 0≤GTAll.Revealment.expect (fun _ => p) cost := sum_nonneg (fun b _ =>
    mul_nonneg (mass_nonnegative _ (fun _ => ⟨hp,h1⟩) b) (Nat.cast_nonneg _))
  have lower : (1-p)*GTAll.Revealment.expect (fun _ => p) cost≤maxExpected p (L M order) :=
    ((mul_le_mul_of_nonneg_right (by linarith only [hp] : 1-p≤1) nnCost).trans_eq (one_mul _)).trans maxcost
  have proj (e : Sym2 V) :
      GTAll.Revealment.expect (fun _ : {i // i∈I} => p)
        (fun y => ((missingSources M order t e (Function.update (liftFree I y) e true)).card:ℝ)) =
      GTAll.Revealment.expect (fun _ : Sym2 V => p)
        (fun b => ((missingSources M order t e (Function.update b e true)).card:ℝ)) := by
    rw [←restrict_edge_expect I hp h1]
    apply congrArg (GTAll.Revealment.expect (fun _ => p))
    funext b
    have agree (i : Sym2 V) (hi : i∈I) : Function.update (liftFree I (fun j => b j.val)) e true i=Function.update b e true i := by
      by_cases eq : i=e
      · subst i; rw [Function.update_self,Function.update_self]
      · rw [Function.update_of_ne eq,Function.update_of_ne eq]; exact dif_pos hi
    rw [missing_agrees M g order t e _ _ agree]
  apply le_trans _ ((all.trans lower).trans ((all_parent_contraction M g partition threshold bpos order unique fixed hp h1).2.2 ε).1)
  apply le_of_eq
  apply sum_congr rfl
  intro e _
  exact congrArg (fun v : ℝ => p*(1-p)*v) (proj e)

end GTAll.Service
