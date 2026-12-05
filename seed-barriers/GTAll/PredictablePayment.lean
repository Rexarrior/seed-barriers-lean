import GTAll.AttainedPayments
import GTAll.ReachPayment

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- The difference of compensated fields, computed from any earlier pair of
    successive prefixes, is already fixed by a later physical pre-row record.
    Its intervening non-row information can thus be used as a multiplier. -/
theorem earlier_row_from_later (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (e : Sym2 V) (t : ℝ) (deadline : M.deadline=some t)
    {p : ℝ} (h1 : p<1) (i j : Fin M.serviceCap) (ij : i<j) (x y : Edges V) :
    let s := initial order ∅
    physicalRecord M s e j t x=physicalRecord M s e j t y →
      changedRow M s e (physicalRecord M s e i t x) p x=changedRow M s e (physicalRecord M s e i t y) p y := by
  let s := initial order (∅ : Finset C)
  let R (k : ℕ) (b : Edges V) := physicalRecord M s e k t b
  change R j x=R j y → _
  intro same
  have hi : (R j x).upper=(R j y).upper := congrArg PrefixRecord.upper same
  have lo : (R j x).lower=(R j y).lower := congrArg PrefixRecord.lower same
  have upper (k : ℕ) (le : k≤j.val) : (R k x).upper=(R k y).upper := by
    change bundles M ∅ ∅ (Function.update x e true) k s=bundles M ∅ ∅ (Function.update y e true) k s
    rw [trace_cut_fuel M ∅ ∅ _ s j k le,trace_cut_fuel M ∅ ∅ (Function.update y e true) s j k le]
    exact congrArg (List.take k) hi
  have comp (k : ℕ) (le : k≤j.val) : compensated M s e p (R k x)=compensated M s e p (R k y) := by
    unfold compensated
    apply sum_congr rfl; intro c _
    simp only [componentResponse,lowState,upState,extraRank,upper k le,
      show (R k x).lower=(R k y).lower from lo]
  rw [←true_row_difference M g order unique fixed complete scan e i i.isLt t deadline h1 x,
      ←true_row_difference M g order unique fixed complete scan e i i.isLt t deadline h1 y]
  exact congrArg₂ (·-·) (comp (i+1) (by exact ij)) (comp i (le_of_lt ij))

set_option maxHeartbeats 120000 in
/-- Fixed-edge stopped variance with the actual upper rows, lower switch,
    original delay vector and true physical count of missing sources. -/
theorem physical_extra_second (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (e : Sym2 V) (t : ℝ) (deadline : M.deadline=some t)
    {p A : ℝ} (hp : 0<p) (h1 : p<1) (limit : ∀ c,(survivalFactor p (members M c).card (2*M.serviceCap))⁻¹≤A) :
    let s := initial order ∅
    GTAll.Revealment.expect (fun _ => p) (fun x => (compensated M s e p (physicalRecord M s e M.serviceCap t x))^2) ≤
      A^2*p*(∑ c : C,((members M c).card:ℝ)^3)*GTAll.Revealment.expect (fun _ => p)
        (fun x => ((missingSources M order t e (Function.update x e true)).card:ℝ)) := by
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
  have pay := attained_rank_bound hp h1 nonneg M.serviceCap R live B W take pad fr
    (live_blocks_pairwise M s e) bd (live_cubic_sum M s e) past
  have next (x : Edges V) : (∑ j : Fin M.serviceCap,rowValue p (R j) live B W x) =
      compensated M s e p (physicalRecord M s e M.serviceCap t x) :=
    physical_telescope M.serviceCap (fun k => compensated M s e p (physicalRecord M s e k t x))
      (fun k => changedRow M s e (physicalRecord M s e k t x) p x) (response_initial M s e t p x)
      (fun j lt => (true_row_difference M g order unique fixed complete scan e j lt t deadline h1 x).symm)
  have lower (x : Edges V) : (∑ j : Fin M.serviceCap,if take ((R j).tag x) then (1:ℝ) else 0) ≤
      ((missingSources M order t e (Function.update x e true)).card:ℝ) :=
    paid_rows_le_missing M g order unique fixed t e x
  have denom : 0≤A^2*p*S := mul_nonneg (mul_nonneg (sq_nonneg A) hp.le) nonneg
  have moments : (fun x => (∑ j,rowValue p (R j) live B W x)^2) =
      (fun x => (compensated M s e p (physicalRecord M s e M.serviceCap t x))^2) :=
    funext (fun x => congrArg (fun z : ℝ => z^2) (next x))
  rw [moments] at pay
  exact pay.trans (mul_le_mul_of_nonneg_left (expect_mono (fun _ => p) (fun _ => ⟨hp,h1⟩) lower) denom)

end GTAll.Service
