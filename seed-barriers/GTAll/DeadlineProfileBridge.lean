import GTAll.DeadlineWordHybrid
import GTAll.DeadlineReachedFromQueue

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- The discrete test reads only reached queues and the complete bundle mass at u. -/
def physicalRankTest (M : Model V C) (b : Edges V) (order : List (C × V)) (f u cap : ℕ)
    (ψ : ℕ → ℝ) (a : ℝ) : Prop :=
  let s := initial order ∅
  let qs := bundles M ∅ ∅ b f s
  u≤qs.length ∧ ((qs.take u).foldl (appendBundle M) s).history.length≤cap ∧
    ∀ i<u,|((waitingSet M ∅ b ((bundles M ∅ ∅ b i s).foldl (appendBundle M) s)).card:ℝ)-ψ i|≤a

/-- A condition on the iid completed rectangle, including artificial ranks after stopping. -/
noncomputable def wordRankTest (M : Model V C) (order : List (C × V)) (f u cap : ℕ)
    (ψ : ℕ → ℝ) (a : ℝ) (w : PhysicalCell V f (Fintype.card V) → Bool) : Prop :=
  let z (c : C) := (members M c).card
  let s := initial order ∅
  let U := wordColumns M w
  let J := wordMarks w
  u+ordinaryMass z s.seen f U u≤cap ∧
    ∀ i<u,|(hybridQueue M.slow M.seed M.threshold z s.seen (Fintype.card V) f U J i:ℝ)-ψ i|≤a

/-- The original graph attains all needed services if its completed rectangular word
passes its deterministic test. The observable mass includes the full upper bundle. -/
theorem physical_word_passes_ranks (M : Model V C) (g : Geometry M)
    (part : ∀ v,M.component v=none → v∈M.slow) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1)
    (all : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order) (scan : ∀ v,v∈M.scan)
    (b : Edges V) (f u cap : ℕ) (uf : u≤f) (nod : M.deadline=none)
    (mass : Fintype.card V≤M.massCap) (fuel : u≤M.serviceCap) (ψ : ℕ → ℝ) (a : ℝ)
    (floor : ∀ i<u,a<ψ i) (fill : PhysicalCell V f (Fintype.card V) → Bool) :
    wordRankTest M order f u cap ψ a (physicalWord M b f _ (initial order ∅) fill) →
      physicalRankTest M b order f u cap ψ a := by
  let s := initial order (∅ : Finset C)
  let w := physicalWord M b f (Fintype.card V) s fill
  let z (c : C) := (members M c).card
  let Q := hybridQueue M.slow M.seed M.threshold z s.seen (Fintype.card V) f (wordColumns M w) (wordMarks w)
  let qs (i : ℕ) := bundles M ∅ ∅ b i s
  intro test
  obtain ⟨upper,dev⟩ := test
  have error (i) (hi : i<u) : |(Q i:ℝ)-ψ i|≤a := dev i hi
  have ident := physical_word_hybrid_counts M g part pos order uniq fixed all scan b f fill
  have reach (i : ℕ) (iu : i≤u) : (qs i).length=i :=
    original_reaches_positive_ranks M g b i s (initial_valid M order ∅ uniq fixed) rfl nod mass (iu.trans fuel)
      Q (fun k hk => (ident k (hk.trans (iu.trans uf))).2.2) (fun j hj => by
        have one := (abs_le.mp (error j (hj.trans_le iu))).1
        have two := floor j (hj.trans_le iu)
        exact_mod_cast (show (0:ℝ)<Q j by linarith))
  have truncation : qs u=(qs f).take u := trace_cut_fuel M ∅ ∅ b s f u uf
  have enough : u≤(qs f).length := by
    have size := reach u le_rfl
    rw [truncation,List.length_take] at size
    omega
  change u≤(qs f).length ∧ _ ∧ _
  refine ⟨enough,?_,?_⟩
  · change (((qs f).take u).foldl (appendBundle M) s).history.length≤cap
    rw [←truncation]
    have atU := (ident u uf).2.1
    change ((qs u).foldl (appendBundle M) s).history.length=(qs u).length+_ at atU
    rw [reach u le_rfl] at atU
    exact atU.trans_le upper
  · intro i hi
    have eq := (ident i (hi.le.trans uf)).2.2
    change Q (qs i).length=((waitingSet M ∅ b ((qs i).foldl (appendBundle M) s)).card:ℤ) at eq
    rw [reach i hi.le] at eq
    have eqR := congrArg (fun t : ℤ => (t:ℝ)) eq
    push_cast at eqR
    exact eqR ▸ error i hi

end GTAll.Service
