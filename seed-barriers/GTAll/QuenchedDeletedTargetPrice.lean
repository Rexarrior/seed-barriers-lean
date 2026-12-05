import GTAll.QuenchedDeletedTargetWitness
import GTAll.ServiceEntryBound

namespace GTAll.Service
open MeasureTheory Finset GTAll.Energy GTAll.Revealment
open Classical

/-- The physical nonseed service probability on the original free edges
at arbitrary fixed durations. The two parents may belong to one entered
ordinary component, but always have distinct original labels. -/
theorem nonseed_outside_service_probability {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
    (M : Model V C) (g : Geometry M) (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ t∈order,M.component t.2=some t.1) (T : Deletion V C) (u : V)
    (slow : u∈M.slow) (ns : u∉M.seed) (two : 2≤M.threshold u) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    (cube (fun _ : {i // i∈randomEdges M.slow} => p) (fun _ => ⟨hp,h1⟩)).real
      {b | u∈sources M order T (liftFree (randomEdges M.slow) b)}≤(M.massCap.choose 2:ℝ)*p^2 := by
  classical
  let D := delSlow T u
  let J := incident ({u}:Finset V)
  let P (x : Edges V) := labels (candidates M order D x)
  let h (x : Edges V) := (if u∈sources M order T x then 1 else 0 : ℝ)
  let f (x : Edges V) := parentMajorant (edgeAt u) (P (exterior J x)) 1 (fun _ => 0) x
  have point (x) : 2*h x≤f x := by
    by_cases serv : u∈sources M order T x
    · obtain ⟨s,sub,card,on⟩ := served_nonseed_two_exterior_parents M g order uniq fixed T x u slow ns two serv
      have maj := score_le_parentMajorant (edgeAt u) (P:=P (exterior J x)) (k:=1) (fun _ => (0:ℝ))
        (fun _ _ => le_rfl) sub card x on
      simpa only [h,if_pos serv,mul_one,Nat.cast_ofNat,sum_const_zero,add_zero] using maj
    · simp only [h,if_neg serv,mul_zero]
      apply sum_nonneg
      intro t _
      apply mul_nonneg (by positivity)
      unfold allPresent
      split <;> norm_num
  have incidentRows (x : Edges V) v (_ : v∈P x) : (edgeAt u) v∈J :=
    mem_filter.mpr ⟨mem_univ _,u,mem_singleton_self u,Sym2.mem_mk_left u v⟩
  have cap := incident_parent_cap (edgeAt u) J P (fun _ _ => 0) 1 M.massCap incidentRows
    (fun x => (prefix_budget M order D x).1) (fun _ _ _ => le_rfl) hp h1
  have compare := expect_mono (fun _ : Sym2 V => p) (fun _ => ⟨hp,h1⟩) point
  have zero : GTAll.Revealment.expect (fun _ : Sym2 V => p) (fun _ => 0)=0 := by simp [GTAll.Revealment.expect]
  simp only [sum_const_zero,zero,mul_zero,add_zero,Nat.cast_ofNat] at cap
  have scale : GTAll.Revealment.expect (fun _ : Sym2 V => p) (fun x => 2*h x)=2*GTAll.Revealment.expect (fun _ => p) h := by
    unfold GTAll.Revealment.expect
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [scale] at compare
  have price : GTAll.Revealment.expect (fun _ => p) h≤(M.massCap.choose 2:ℝ)*p^2 := by
    change GTAll.Revealment.expect (fun _ => p) f≤2*(M.massCap.choose 2:ℝ)*p^2 at cap
    linarith only [compare,cap]
  let free := randomEdges M.slow
  let Q := cube (fun _ : ↥free => p) (fun _ => ⟨hp,h1⟩)
  let E := {b : Bits ↥free | u∈sources M order T (liftFree free b)}
  have same (x : Edges V) : simulation M order T (liftFree free (fun i => x i.val))=simulation M order T x := by
    apply bundles_on_original_coordinates M g
    intro i hi
    by_cases hd : i∈incident (removed M T) <;> simp [GTAll.Energy.exterior,splice,liftFree,hd,hi,free]
  have id (x : Edges V) : E.indicator (fun _ => (1:ℝ)) (fun i => x i.val)=h x := by
    simp only [E,h,Set.indicator_apply,Set.mem_setOf_eq,sources,same]
  change Q.real E≤_
  rw [←integral_indicator_one MeasurableSet.of_discrete]
  change (∫ b,E.indicator (fun _ => (1:ℝ)) b ∂cube (fun _ : ↥free => p) (fun _ => ⟨hp,h1⟩))≤_
  rw [cube_integral,←restrict_edge_expect free hp h1]
  simpa only [id] using price
end GTAll.Service
