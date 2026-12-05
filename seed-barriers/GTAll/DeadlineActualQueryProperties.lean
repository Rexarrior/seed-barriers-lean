import GTAll.DeadlineJOrientation
import GTAll.DeadlineUOrientation

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- For the initialized original scheduler, all scientific queries are genuinely
free, nonloop, and pairwise distinct as unordered edges. -/
theorem actual_query_properties (M : Model V C) (g : Geometry M) (pos : ∀ v∈M.slow,0<M.threshold v)
    (b : Edges V) (f n : ℕ) (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (fill : PhysicalCell V f n → Bool) :
    let s := initial order ∅
    let Q := actualQueries M b f n s fill
    Function.Injective (packedQuery Q) ∧ ∀ i u v,Q i=some (u,v) → s(u,v)∈randomEdges M.slow := by
  let s := initial order (∅ : Finset C)
  let Q := actualQueries M b f n s fill
  let qs := bundles M ∅ ∅ b f s
  let L := (lastTraceState M b f s).history.map Event.vertex
  let trace := qs.map bundleObservation
  have valid := initial_valid M order ∅ uniq fixed
  have all : L.Nodup := (valid_prefix M g ∅ ∅ b f s valid _ List.prefix_rfl).unique
  have outs : (trace.map Prod.fst).Nodup := by
    simpa [trace,qs,bundleObservation,List.map_map,Function.comp_def] using service_counts_distinct M g ∅ ∅ b f s valid
  have before := original_birth_before_sending M g b f s (initial_born_before_sending M g b order fixed)
  have forward (i : PhysicalCell V f n) (u v : V) (q : Q i=some (u,v)) : L.idxOf u<L.idxOf v := by
    rcases i with ⟨i,t⟩|⟨t,i⟩
    · exact actual_U_query_forward M g b f n s valid fill i t u v q
    · exact actual_J_query_forward M pos b f n s fill before all t i u v q
  refine ⟨directed_query_injection Q L.idxOf
    (original_directed_queries_unique M g _ trace L _ outs all) forward,?_⟩
  intro i u v q
  have neq : u≠v := fun eq => by have h := forward i u v q; rw [eq] at h; omega
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun h => neq (Sym2.mk_isDiag_iff.mp h),?_⟩
  rcases i with ⟨i,w⟩|⟨w,i⟩
  · obtain ⟨_,read,_⟩ := U_query_spec M _ trace L _ i w u v q
    obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp read
    have room : i.val<qs.length := by simpa [trace] using h
    have id : qs[i.val].source.vertex=u := by simpa [trace,bundleObservation] using eq
    have mem : qs[i.val]∈qs := List.getElem_mem _
    obtain ⟨pre,cut⟩ := source_reached M ∅ ∅ b s f mem
    have slow := (scheduled_properties M ∅ ∅ b _ (prefix_next M ∅ ∅ b f s pre cut).1).1
    exact ⟨u,id ▸ slow,Sym2.mem_mk_left _ _⟩
  · obtain ⟨eq,_,slow,_⟩ := J_query_spec M _ trace L _ w i u v q
    exact ⟨v,eq ▸ slow,Sym2.mem_mk_right _ _⟩

end GTAll.Service
