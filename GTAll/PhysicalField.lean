import GTAll.FieldSplit
import GTAll.ComponentTime
import GTAll.ReachPayment

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Exact underlying field decomposition on physical upper success. Only the
    good-event identity is conditioned; all moment estimates are unconditional. -/
theorem original_field_response (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (delay : ∀ u∈M.slow,0≤M.delay u) (positive : ∀ u∈M.slow,0<M.threshold u)
    (x : Edges V) (e : Sym2 V) (t : ℝ) (nn : 0≤t) (deadline : M.deadline=some t)
    {p : ℝ} (h1 : p<1) (α : ℝ) (success : ¬crossesCaps M order (Function.update x e true) t) :
    let s := initial order ∅
    let r := physicalRecord M s e M.serviceCap t x
    originalField M order (Function.update x e true) t p α-originalField M order (Function.update x e false) t p α =
      α*(compensated M s e p r+∑ c,rootWeight M order x e t p c) := by
  let s := initial order (∅ : Finset C)
  let r := physicalRecord M s e M.serviceCap t x
  let up := Function.update x e true
  let lo := Function.update x e false
  let L := fullState M order lo t
  let H := fullState M order up t
  let U := labels L.history
  let h := (M.slow∩U).card
  let j := extraRank M s r
  have incl (i : Sym2 V) : lo i=true → up i=true := by
    by_cases ie : i=e <;> simp [lo,up,ie,Function.update_of_ne]
  have lowOK := mt (cap_failure_monotone M g order unique fixed complete delay positive lo up incl t nn) success
  have on : switched M U=true := (physical_switch M order e M.serviceCap t x).mpr lowOK
  have eq := original_full_agreement M g order unique fixed up t deadline success
  have high : upState M s r=H := congrArg (fun Q => Q.foldl (appendBundle M) s) eq
  have low : lowState M s r=L := rfl
  have jEq : j=(missingSources M order t e up).card := rank_at_cap M g order unique fixed t e x
  have rank : (M.slow∩labels H.history).card=h+j := by
    rw [jEq]
    exact actual_extra_rank M g order unique fixed complete delay positive x e t nn deadline success
  have mono := seen_mono M g order unique fixed complete delay positive lo up incl t nn
  have seeded : s.seen ⊆ L.seen := by
    let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
    have step (s' : State V C) (qs : List (Bundle V C)) : s'.seen ⊆ (qs.foldl (appendBundle M) s').seen := by
      induction qs generalizing s' with
      | nil => exact Subset.rfl
      | cons q qs ih => exact fun _ hc => ih _ (mem_union_left _ hc)
    exact step s (bundles A ∅ ∅ lo (Fintype.card V+1) s)
  have direct (c : C) (hc : DirectRoot M order x e t c) : c∉L.seen ∧ c∈H.seen := by
    have reached := direct_root_actual M g order unique fixed complete scan x e t deadline lowOK hc
    obtain ⟨u,w,_,_,comp,unserved,_⟩ := hc
    let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
    have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
    have closed := final_closed A ga ∅ lo (Fintype.card V+1) s (initial_closed A order lo fixed complete ga)
    obtain ⟨q,hq,z,hit,_⟩ := reached
    exact ⟨fun seen => unserved (closed.1 c seen w comp),high ▸ preceding_hit M s hq hit⟩
  change α*(∑ c∈univ \ s.seen,(members M c).card*normalizedEntry p _ (M.slow∩labels H.history).card
      (if c∈H.seen then 1 else 0)) -
    α*(∑ c∈univ \ s.seen,(members M c).card*normalizedEntry p _ h (if c∈L.seen then 1 else 0)) = _
  rw [←mul_sub,←sum_sub_distrib,compensated,←sum_add_distrib]
  apply congrArg (α*·)
  have rest : (univ \ s.seen) = univ.filter (fun c => c∉s.seen) := by ext c; simp
  rw [rest,sum_filter]
  apply sum_congr rfl; intro c _
  let z := (members M c).card
  have matchRoot : recordRoot M e U c ↔ DirectRoot M order x e t c := record_root_exact M order e M.serviceCap t x c
  have lowUsed : labels L.history=U := rfl
  have originalLow : (M.slow∩labels (fullHistory M order (Function.update x e false) t)).card=h := rfl
  have active : rootActive M order x e t c ↔ DirectRoot M order x e t c := and_iff_right lowOK
  have point := component_field_split h1 z h j (c∈s.seen) (c∈L.seen) (c∈H.seen) (DirectRoot M order x e t c)
    (fun hc => seeded hc) (fun hc => mono hc) (direct c)
  change _=componentResponse M s e p r c+rootWeight M order x e t p c
  simp only [componentResponse,low,high,rank,lowUsed,on,true_and,matchRoot,rootWeight,active,originalLow]
  exact point

end GTAll.Service
