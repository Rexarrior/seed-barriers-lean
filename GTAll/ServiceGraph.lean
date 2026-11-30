import GTAll.AllParentContraction
import GTAll.ServiceCoordinates
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

namespace GTAll.Service

open Finset GTAll.Revealment GTAll.Energy
variable {V : Type*} [Fintype V] [LinearOrder V]

def ordinaryComponent (r : V → ℕ) (H : SimpleGraph {v // r v=1}) (v : V) :
    Option H.ConnectedComponent :=
  if hv : r v=1 then some (H.connectedComponentMk ⟨v,hv⟩) else none

noncomputable def graphModel (r : V → ℕ) (H : SimpleGraph {v // r v=1})
    (S : Finset V) (delay : V → ℝ) (scan : List V) (walk : H.ConnectedComponent → V → List V)
    (cap K : ℕ) (deadline : Option ℝ) : Model V H.ConnectedComponent :=
  ⟨univ.filter (fun v => 2≤r v),S,r,delay,ordinaryComponent r H,scan,walk,cap,K,deadline⟩

/-- Include exactly the ordinary vertices of the components intersecting
    the original seed set, in the given labelled time-zero traversal order. -/
noncomputable def graphInitial (r : V → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset V) (timeZero : List V) :=
  timeZero.filterMap (fun v =>
    (ordinaryComponent r H v).bind fun c =>
      if ∃ s ∈ S,ordinaryComponent r H s=some c then some (c,v) else none)

omit [Fintype V] [LinearOrder V] in
theorem graph_initial_mem (r : V → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset V) (order : List V) (v : V) (c : H.ConnectedComponent) :
    (c,v) ∈ graphInitial r H S order ↔ v∈order ∧ ordinaryComponent r H v=some c ∧
      ∃ s ∈ S,ordinaryComponent r H s=some c := by
  classical
  unfold graphInitial
  constructor
  · intro h
    obtain ⟨u,hu,eq⟩ := List.mem_filterMap.mp h
    cases comp : ordinaryComponent r H u with
    | none => simp [comp] at eq
    | some a =>
      by_cases seed : ∃ s ∈ S,ordinaryComponent r H s=some a
      · simp [comp,seed] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨hu,comp,seed⟩
      · simp [comp,seed] at eq
  · rintro ⟨hv,hc,hs⟩
    exact List.mem_filterMap.mpr ⟨v,hv,by simp [hc,hs]⟩

omit [Fintype V] [LinearOrder V] in
theorem graph_initial_nodup (r : V → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset V) (order : List V) (uniq : order.Nodup) :
    ((graphInitial r H S order).map Prod.snd).Nodup := by
  induction order with
  | nil => simp [graphInitial]
  | cons v vs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
    cases comp : ordinaryComponent r H v with
    | none => simpa [graphInitial,comp] using ih tail
    | some c =>
      by_cases hs : ∃ w ∈ S,ordinaryComponent r H w=some c
      · have cons : graphInitial r H S (v::vs) = (c,v)::graphInitial r H S vs := by simp [graphInitial,comp,hs]
        rw [cons,List.map_cons]
        exact List.nodup_cons.mpr ⟨fun h => by
            obtain ⟨⟨a,w⟩,hm,rfl⟩ := List.mem_map.mp h
            exact fresh ((graph_initial_mem r H S vs _ _).mp hm).1,ih tail⟩
      · simpa [graphInitial,comp,hs] using ih tail

noncomputable def liftFree {ι : Type*} [DecidableEq ι] (J : Finset ι) (x : Bits {i // i∈J}) : Bits ι :=
  fun i => if h : i∈J then x ⟨i,h⟩ else false

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] in
theorem original_coordinates_history (M : Model V C) (g : Geometry M) (order : List (C × V))
    (T : Deletion V C) (x : Edges V) :
    finalHistory M order T (liftFree (randomEdges M.slow) (fun i => x i.1)) =
      finalHistory M order T x := by
  have eq : simulation M order T (liftFree (randomEdges M.slow) (fun i => x i.1)) = simulation M order T x := by
    apply bundles_on_original_coordinates M g
    intro i hi
    by_cases hd : i∈incident (removed M T) <;> simp [GTAll.Energy.exterior,splice,liftFree,hd,hi]
  simp only [finalHistory,eq]

/-- Maximize after expectation on the unfixed undirected edge bits exactly. -/
noncomputable def originalMax (M : Model V C) (p : ℝ)
    (Y : Deletion V C → Edges V → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun T =>
    GTAll.Revealment.expect (fun _ : {i // i∈randomEdges M.slow} => p)
      (fun b => Y T (liftFree (randomEdges M.slow) b))

theorem original_max_eq (M : Model V C) (g : Geometry M) (order : List (C × V)) {p : ℝ}
    (hp : 0<p) (h1 : p<1) (Y : List (Event V) → ℝ) :
    originalMax M p (fun T x => Y (finalHistory M order T x)) =
      maxExpected p (fun T x => Y (finalHistory M order T x)) := by
  unfold originalMax maxExpected
  apply sup'_congr _ rfl
  intro T _
  rw [←restrict_edge_expect (randomEdges M.slow) hp h1]
  simp_rw [original_coordinates_history M g order T]

end GTAll.Service
