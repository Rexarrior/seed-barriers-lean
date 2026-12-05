import GTAll.PredictablePayment
import GTAll.PhysicalField
import GTAll.RankLambda

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

theorem compensated_on_original (M : Model V C) (g : Geometry M) (s : State V C) (t p : ℝ) (e : Sym2 V)
    (k : ℕ) (x y : Edges V) (same : ∀ i∈randomEdges M.slow,i≠e → x i=y i) :
    compensated M s e p (physicalRecord M s e k t x)=compensated M s e p (physicalRecord M s e k t y) := by
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have eq (flag : Bool) (i) (hi : i∈randomEdges M.slow) :
      Function.update x e flag i=Function.update y e flag i := by
    by_cases hit : i=e
    · subst i; rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne hit,Function.update_of_ne hit,same i hi hit]
  have lo := bundles_on_original_coordinates A ga ∅ ∅ _ _ (eq false) (Fintype.card V+1) s
  have up := bundles_on_original_coordinates M g ∅ ∅ _ _ (eq true) k s
  unfold compensated
  apply sum_congr rfl; intro c _
  exact congrArg₂ (fun l u => componentResponse M s e p ⟨l,u,fun _ => false⟩ c) lo up

/-- Sum of all additional-source second moments on the original edge type.
    The physical rank estimate supplies the single common factor Lambda. -/
theorem extra_moment_original (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (partition : ∀ v,M.component v=none ↔ v∈M.slow)
    (threshold : ∀ v∈M.slow,2≤M.threshold v) (bpos : 0<M.massCap)
    (delay : ∀ u∈M.slow,0≤M.delay u) (t : ℝ) (nn : 0≤t) (deadline : M.deadline=some t)
    {p A : ℝ} (hp : 0<p) (h1 : p<1) (eps : 0<1-(1+u₀ M p)*gain M p)
    (limit : ∀ c,(survivalFactor p (members M c).card (2*M.serviceCap))⁻¹≤A) :
    let I := randomEdges M.slow
    let s := initial order ∅
    let S := ∑ c : C,((members M c).card:ℝ)^3
    let Λ := gain M p*(M.massCap+u₀ M p*M.serviceCap)/(1-(1+u₀ M p)*gain M p)
    (∑ e∈I,p*(1-p)*GTAll.Revealment.expect (fun _ : {j // j∈I} => p)
      (fun y => (compensated M s e p (physicalRecord M s e M.serviceCap t (liftFree I y)))^2)) ≤ A^2*p*S*Λ := by
  let I := randomEdges M.slow
  let s := initial order (∅:Finset C)
  let S := ∑ c : C,((members M c).card:ℝ)^3
  let B := A^2*p*S
  let N (e : Sym2 V) (x : Edges V) := compensated M s e p (physicalRecord M s e M.serviceCap t x)
  let J (e : Sym2 V) (x : Edges V) : ℝ := (missingSources M order t e (Function.update x e true)).card
  have bound (e : Sym2 V) : GTAll.Revealment.expect (fun _ : {j // j∈I} => p) (fun y => (N e (liftFree I y))^2) ≤
      B*GTAll.Revealment.expect (fun _ : {j // j∈I} => p) (fun y => J e (liftFree I y)) := by
    rw [←restrict_edge_expect I hp h1,←restrict_edge_expect I hp h1]
    have proj (x : Edges V) (i : Sym2 V) (hi : i∈I) : liftFree I (fun j => x j.val) i=x i := dif_pos hi
    have n (x : Edges V) : N e (liftFree I (fun j => x j.val))=N e x :=
      compensated_on_original M g s t p e M.serviceCap _ _ (fun i hi _ => proj x i hi)
    have j (x : Edges V) : J e (liftFree I (fun j => x j.val))=J e x := by
      have upd (flag : Bool) i (hi : i∈I) :
          Function.update (liftFree I (fun j => x j.val)) e flag i=Function.update x e flag i := by
        by_cases hit : i=e
        · subst i; rw [Function.update_self,Function.update_self]
        · rw [Function.update_of_ne hit,Function.update_of_ne hit,proj x i hi]
      let L := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
      have gl : Geometry L := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
      have lo := bundles_on_original_coordinates L gl ∅ ∅ _ _ (upd false) (Fintype.card V+1) s
      have up := bundles_on_original_coordinates M g ∅ ∅ _ _ (upd true) M.serviceCap s
      simp only [J,missingSources,upperSources,ServedBy,Function.update_idem,fullHistory,L] at lo up ⊢
      rw [lo,up]
    simp_rw [n,j]
    exact physical_extra_second M g order unique fixed complete scan e t deadline hp h1 limit
  let W := p*(1-p)
  have nW : 0≤W := mul_nonneg hp.le (sub_nonneg.mpr h1.le)
  have nB : 0≤B := mul_nonneg (mul_nonneg (sq_nonneg A) hp.le) (sum_nonneg (fun c _ =>
    pow_nonneg (Nat.cast_nonneg _) 3))
  apply le_trans (sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (bound e) nW))
  have ranks := actual_rank_lambda M g partition threshold bpos order unique fixed complete delay t nn deadline hp h1 eps
  rw [show (∑ e∈I,W*(B*GTAll.Revealment.expect (fun _ : {j // j∈I} => p) (fun y => J e (liftFree I y))))=
      B*∑ e∈I,W*GTAll.Revealment.expect (fun _ : {j // j∈I} => p) (fun y => J e (liftFree I y)) by
    rw [mul_sum]; apply sum_congr rfl; intro e _; ring]
  exact mul_le_mul_of_nonneg_left ranks nB

end GTAll.Service
