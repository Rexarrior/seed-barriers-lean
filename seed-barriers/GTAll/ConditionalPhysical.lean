import GTAll.LowerRecordCost
import GTAll.LowerRecordProjection
import GTAll.PredictablePayment

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Isometry and the sharp variance payment on any atom or union of atoms
    of the *actual* full lower trace with all read bits. The numerator form
    includes all lower histories and signs no condition on upper success. -/
theorem conditional_physical_isometry (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (e : Sym2 V) (t : ℝ) (deadline : M.deadline=some t)
    {p A : ℝ} (hp : 0<p) (h1 : p<1) (limit : ∀ c,(survivalFactor p (members M c).card (2*M.serviceCap))⁻¹≤A)
    (test : List (Bundle V C) × Edges V → Bool) :
    let s := initial order ∅
    let L := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
    let tag j x := physicalRecord M s e j t x
    let keep x := test (lowerProjection L s e (tag 0 x))
    let N x := compensated M s e p (tag M.serviceCap x)
    let D (j : Fin M.serviceCap) x := changedRow M s e (tag j x) p x
    let J x := (paidRank M s (tag M.serviceCap x):ℝ)
    let E (f : Edges V → ℝ) := GTAll.Revealment.expect (fun _ => p) (fun x => if keep x then f x else 0)
    E (fun x => (N x)^2) = (∑ j : Fin M.serviceCap,E (fun x => (D j x)^2)) ∧
      E (fun x => (N x)^2) ≤ (A^2*p*(∑ c : C,((members M c).card:ℝ)^3))*E J := by
  let s := initial order (∅ : Finset C)
  let L := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  have gl : Geometry L := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  let Q (j : ℕ) := physicalRowRecord L M gl g s e (Fintype.card V+1) j
  let R (j : Fin M.serviceCap) := Q j
  let B := physicalBlock M s e
  let W := fun r => physicalWeight M s r p
  let live := liveComponents M s e
  let take (r : PrefixRecord V C) := (extraSlot M s e r).isSome
  let S := ∑ c : C,((members M c).card:ℝ)^3
  have nonneg : 0≤S := sum_nonneg (fun c _ => by positivity)
  have pad j x (h : take ((R j).tag x)=false) : live ((R j).tag x)=∅ := by
    change (extraSlot M s e ((R j).tag x)).isSome=false at h
    exact if_neg (fun eq => Bool.noConfusion (eq.symm.trans h))
  have fr (j : Fin M.serviceCap) (x : Edges V) (c : C) (hc : c∈live ((R j).tag x)) :
      Disjoint ((R j).read ((R j).tag x)) (B ((R j).tag x) c) :=
    live_block_free M g order e unique fixed j.val t x c hc
  have bd (j : Fin M.serviceCap) (x : Edges V) (c : C) (hc : c∈live ((R j).tag x)) :
      |W ((R j).tag x) c|≤A*(B ((R j).tag x) c).card :=
    row_weight_size_bound M order e j.val j.isLt t x c hp.le h1 limit hc
  have past (i j : Fin M.serviceCap) (lt : i<j) (x y : Edges V) (same : (R j).tag x=(R j).tag y) :
      rowValue p (R i) live B W x=rowValue p (R i) live B W y :=
    earlier_row_from_later M g order unique fixed complete scan e t deadline h1 i j lt x y same
  have next (x : Edges V) : (∑ j : Fin M.serviceCap,rowValue p (R j) live B W x) =
      compensated M s e p (physicalRecord M s e M.serviceCap t x) :=
    physical_telescope M.serviceCap (fun k => compensated M s e p (physicalRecord M s e k t x))
      (fun k => changedRow M s e (physicalRecord M s e k t x) p x) (response_initial M s e t p x)
      (fun j lt => (true_row_difference M g order unique fixed complete scan e j lt t deadline h1 x).symm)
  let tag (j : ℕ) (x : Edges V) := physicalRecord M s e j t x
  let gate (r : PrefixRecord V C) := test (lowerProjection L s e r)
  let keep (x : Edges V) := gate (tag 0 x)
  have observed (j : Fin M.serviceCap) (x : Edges V) : gate ((R j).tag x)=keep x := by
    exact congrArg test ((lower_projection_actual L M s e (Fintype.card V+1) j x).trans
      (lower_projection_actual L M s e (Fintype.card V+1) 0 x).symm)
  have count (x : Edges V) : (∑ j : Fin M.serviceCap,if take ((R j).tag x) then (1:ℝ) else 0)=
      (paidRank M s (tag M.serviceCap x):ℝ) := by
    let N j : ℝ := paidRank M s (tag j x)
    have zero : N 0=0 := by simp [N,tag,paidRank,extraRank,physicalRecord,pairedRecord,bundles]
    exact physical_telescope M.serviceCap N (fun j => if (extraSlot M s e (tag j x)).isSome then 1 else 0)
      zero (fun j _ => paid_rank_increment M s t e j x)
  have iso := gated_isometry hp h1 M.serviceCap R live B W fr past gate keep observed
  have cost := gated_rank_bound hp h1 nonneg M.serviceCap R live B W take pad fr
    (live_blocks_pairwise M s e) bd (live_cubic_sum M s e) past gate keep observed
  constructor
  · simpa only [next] using iso
  · simpa only [next,count] using cost

end GTAll.Service
