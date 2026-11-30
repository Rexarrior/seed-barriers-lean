import GTAll.QueueFrozenExpectation
import GTAll.QueueDeterministicPrices
import GTAll.QueueCutoffEnvelope

namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Path GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- The truncated running queue on a fixed physical sample, with uniform
rank and error constants derived from the actual second and third component
powers and seed cardinality. The remaining random seed terms are explicit. -/
theorem physical_queue_price_sample (M : Model V C) (g : Geometry M)
    (ge : ∀ v∈M.slow,2≤M.threshold v) (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (f R : ℕ) (room : R≤Fintype.card V)
    {d w A B : ℝ} (d1 : 1≤d) (wp : 0<w) (an : 0≤A) (bn : 0≤B) :
    let n := Fintype.card V
    let k := (M.seed.card:ℝ)
    let k₀ := k*M.slow.card/n
    let p : ℝ := d/n
    let z (c : C) := (members M c).card
    let S₂ := ∑ c,(z c:ℝ)^2
    let S₃ := ∑ c,(z c:ℝ)^3
    let ρ (h : ℕ) := retainedMass (1+p*S₂) (S₂/n*k) (p^2*S₃) h
    let D₀ := A+B+3*B^2+B^3
    let D := randomEdges M.slow
    let I := PhysicalCell V f n
    ∀ (_np : 0<(n:ℝ)) (edge : p<1), S₂≤B*n → S₃≤B*n*d^2 → (R:ℝ)≤A*n/d^3 →
      (f:ℝ)≤B*n/d^4 → k≤B*n/d^4 →
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p edge.le)
    let W (x : (↥D ⊕ I) → Bool) := physicalWord M (liftFree D (fun e => x (.inl e))) f n
      (initial order (∅ : Finset C)) (fun i => x (.inr i))
    (∫ x,min 1 (physicalQueueRemainder M order f p k₀ ρ (W x)/w) ∂P)≤
      P.real {x | R<terminalWordRank M order f (W x)}+
      (|((M.slow∩M.seed).card:ℝ)-k₀|+
       (4*A*sqrt n/d^2+(4*A^3/3+B*A^2/2)*(n/d^6)+A/2+8*B^2*d)+
       ((2*A+D₀)/2)/d*queueProfileMaximum M order f p ρ)/w := by
  let n := Fintype.card V
  let k := (M.seed.card:ℝ)
  let k₀ := k*M.slow.card/n
  let p : ℝ := d/n
  let z (c : C) := (members M c).card
  let S₂ := ∑ c,(z c:ℝ)^2
  let S₃ := ∑ c,(z c:ℝ)^3
  let ρ (h : ℕ) := retainedMass (1+p*S₂) (S₂/n*k) (p^2*S₃) h
  let L₂ := M.slow.filter (fun v => M.threshold v=2)
  let L₃ := M.slow.filter (fun v => M.threshold v≠2)
  let N := ((L₂ \ M.seed).card:ℝ)
  let T := (L₂.card:ℝ)
  let L := ((L₃ \ M.seed).card:ℝ)
  let D₀ := A+B+3*B^2+B^3
  let K := (B+2*B^2+B^3)*(n/d^3)
  let E := R+p*f*S₂+K
  let e := queueProfileMaximum M order f p ρ
  dsimp only
  intro np edge two three rank rows budget
  have dp := zero_lt_one.trans_le d1
  have pp : 0<p := div_pos dp np
  have s₂n : 0≤S₂ := sum_nonneg (fun _ _ => sq_nonneg _)
  have s₃n : 0≤S₃ := sum_nonneg (fun _ _ => by positivity)
  have kn : 0≤K := by dsimp only [K]; positivity
  have ern : 0≤e := by dsimp only [e,queueProfileMaximum]; exact running_nonneg _ _
  have ep : 0≤E := by dsimp only [E]; positivity
  have rn : (R:ℝ)≤A*(n/d^3) := rank.trans_eq (by ring)
  obtain ⟨env,cap⟩ := cutoff_profile_prices np d1 bn (Nat.cast_nonneg _) s₂n s₃n two three rows budget rn
  have lim (h : ℕ) (hf : h≤f) : |ρ h|≤K := env h (Nat.cast_nonneg _) (by exact_mod_cast hf)
  have law := frozen_early_queue_expectation M g ge order uniq fixed f R room pp edge wp kn k₀ ρ lim
  have endCost : E≤D₀*n/d^3 := cap.trans_eq (by dsimp only [D₀]; ring)
  have nt : N≤T := by dsimp only [N,T]; exact_mod_cast card_le_card (sdiff_subset : L₂ \ M.seed⊆L₂)
  have tn : T≤n := by dsimp only [T,n]; exact_mod_cast card_le_univ L₂
  have hn : L≤n := by dsimp only [L,n]; exact_mod_cast card_le_univ (L₃ \ M.seed)
  have miss : T-N≤k := by
    have partition := card_sdiff_add_card_inter L₂ M.seed
    have inter := card_le_card (inter_subset_right (s₁:=L₂) (s₂:=M.seed))
    dsimp only [T,N,k]
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show L₂.card≤M.seed.card+(L₂ \ M.seed).card by omega))
  have prices := deterministic_early_prices R np d1 an bn (Nat.cast_nonneg f) (Nat.cast_nonneg M.seed.card)
    s₃n (Nat.cast_nonneg (L₂ \ M.seed).card) (Nat.cast_nonneg (L₃ \ M.seed).card) ern ep rank
    endCost rows budget three nt tn hn miss
  apply law.trans
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ wp.le
  dsimp only at prices ⊢
  linarith only [prices]

end GTAll.Service
