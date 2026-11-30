import GTAll.DeadlineProfileBridge
import GTAll.MixedEdgePrefix
namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Strict positivity on every completed rank through f is equivalent to
the physical exploration carrying out the next outside service. No
constraint is placed on completed tape entries after physical extinction. -/
theorem hybrid_positive_iff_one_more_service (M : Model V C) (g : Geometry M) (b : Edges V)
    (s : State V C) (valid : Valid M s) (init : s.services=0) (nod : M.deadline=none)
    (mass : Fintype.card V≤M.massCap) (f : ℕ) (room : f+1≤M.serviceCap) (Q : ℕ → ℤ)
    (counts : ∀ k≤f,let qs := bundles M ∅ ∅ b k s
      Q qs.length=((waitingSet M ∅ b (qs.foldl (appendBundle M) s)).card:ℤ)) :
    (∀ j≤f,0<Q j) ↔ (bundles M ∅ ∅ b (f+1) s).length=f+1 := by
  let qs (k : ℕ) := bundles M ∅ ∅ b k s
  let R (j : ℕ) := ((waitingSet M ∅ b ((qs j).foldl (appendBundle M) s)).card:ℤ)
  have cut (k : ℕ) : qs (qs k).length=qs k := by
    change bundles M ∅ ∅ b (qs k).length s=qs k
    rw [trace_cut_fuel M ∅ ∅ b s k _ (bundles_length M ∅ ∅ b k s)]
    exact List.take_length
  constructor
  · intro good
    apply original_reaches_positive_ranks M g b (f+1) s valid init nod mass room R
    · intro k _
      change ((waitingSet M ∅ b ((qs (qs k).length).foldl _ s)).card:ℤ)=_
      rw [cut]
    · intro j hj
      have ok := good (qs j).length ((bundles_length M ∅ ∅ b j s).trans (by omega))
      have same : Q (qs j).length=R j := counts j (by omega)
      exact same ▸ ok
  · intro yes j hj
    let full := qs (f+1)
    have big : j<full.length := by change j<(bundles M ∅ ∅ b (f+1) s).length; rw [yes]; omega
    let p := full.take j
    let q := full[j]
    have included : p++[q]<+:full := by
      rw [show p++[q]=full.take (j+1) from (List.take_succ_eq_append_getElem big).symm]
      exact List.take_prefix _ _
    have chosen := (prefix_next M ∅ ∅ b (f+1) s p included).1
    have waiting := (physical_minimum_gap M ∅ ∅ b (p.foldl (appendBundle M) s) q 0 chosen).1
    have id : qs j=p := trace_cut_fuel M ∅ ∅ b s (f+1) j (by omega)
    have c := counts j hj
    change Q (qs j).length=((waitingSet M ∅ b ((qs j).foldl (appendBundle M) s)).card:ℤ) at c
    rw [id,show p.length=j from by simp [p,Nat.min_eq_left big.le]] at c
    rw [c]
    exact_mod_cast (card_pos.mpr ⟨q.source.vertex,waiting⟩)

variable [Fintype C]

/-- The actual filled physical word supplies all the reached-rank identities
on the original graph. Every filler realization gives the same survival decision. -/
theorem original_word_survival_iff (M : Model V C) (g : Geometry M)
    (part : ∀ v,M.component v=none → v∈M.slow) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1)
    (whole : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (f : ℕ) (nod : M.deadline=none)
    (mass : Fintype.card V≤M.massCap) (room : f+1≤M.serviceCap)
    (fill : PhysicalCell V f (Fintype.card V) → Bool) :
    let s := initial order ∅
    let z (c : C) := (members M c).card
    let word := physicalWord M b f (Fintype.card V) s fill
    let Q := GTAll.Quenched.hybridQueue M.slow M.seed M.threshold z s.seen (Fintype.card V) f (wordColumns M word) (wordMarks word)
    (∀ j≤f,0<Q j) ↔ (bundles M ∅ ∅ b (f+1) s).length=f+1 := by
  intro s z word Q
  have id := physical_word_hybrid_counts M g part pos order uniq fixed whole scan b f fill
  exact hybrid_positive_iff_one_more_service M g b s (initial_valid M order ∅ uniq fixed) rfl nod mass f room Q (fun k hk => (id k hk).2.2)
end GTAll.Service
