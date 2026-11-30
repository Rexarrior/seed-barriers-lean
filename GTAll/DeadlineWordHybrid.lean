import GTAll.DeadlineGroupedLaw
import GTAll.DeadlinePhysicalHybrid

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

noncomputable def wordColumns (M : Model V C) {f n : ℕ} (w : PhysicalCell V f n → Bool)
    (c : C) : Bits (Fin f × Fin (members M c).card) :=
  fun j => w (componentWordEmbedding M f n ⟨c,j⟩)

def wordMarks {f n : ℕ} (w : PhysicalCell V f n → Bool) (v : V) (j : Fin n) := w (.inr (v,j))

/-- The scientific output with one private bit per cell, including
guarded nonscientific J rows, gives the true mass and true waiting counts
at every original checkpoint. It is the same output whose joint law is audited. -/
theorem physical_word_hybrid_counts (M : Model V C) (g : Geometry M)
    (part : ∀ v,M.component v=none → v∈M.slow) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1)
    (all : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order) (scan : ∀ v,v∈M.scan)
    (b : Edges V) (f : ℕ) (fill : PhysicalCell V f (Fintype.card V) → Bool) :
    let s := initial order ∅
    let z (c : C) := (members M c).card
    let w := physicalWord M b f (Fintype.card V) s fill
    let U := wordColumns M w
    let J := wordMarks w
    ∀ k≤f,let qs := bundles M ∅ ∅ b k s
      let st := qs.foldl (appendBundle M) s
      let h := qs.length
      st.services=h ∧ st.history.length=h+ordinaryMass z s.seen f U h ∧
        hybridQueue M.slow M.seed M.threshold z s.seen (Fintype.card V) f U J h=
          ((waitingSet M ∅ b st).card:ℤ) := by
  let s := initial order (∅ : Finset C)
  let H := (lastTraceState M b f s).history
  let n := Fintype.card V
  let w := physicalWord M b f n s fill
  let U := wordColumns M w
  let J := physicalJTape M b H (jPrivate fill H) (fun v j => fill (.inr (v,j)))
  have columns : U=physicalUTape M f (physicalUColumns M b (uPrivate fill) f s) (fun i => uPrivate fill i.val) := rfl
  have count (r : ℕ) : bornOutside M.slow M.seed M.threshold n (wordMarks w) r=bornOutside M.slow M.seed M.threshold n J r := by
    unfold bornOutside
    apply filter_congr
    intro v hv
    obtain ⟨vl,vs⟩ := mem_sdiff.mp hv
    simp [wordMarks,w,physicalWord,J,H,vl,vs]
    rfl
  dsimp only
  intro k le
  have model := physical_hybrid_at_checkpoints M g part pos order uniq fixed all scan b f
    (uPrivate fill) (jPrivate fill H) (fun i => uPrivate fill i.val) (fun v j => fill (.inr (v,j))) k le
  dsimp only at model
  refine ⟨model.1,?_,?_⟩
  · exact model.2.1
  · unfold hybridQueue
    rw [count]
    exact model.2.2

end GTAll.Service
