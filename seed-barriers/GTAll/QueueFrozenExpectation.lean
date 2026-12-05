import GTAll.QueuePhysicalRemainder
import GTAll.QueueOriginalCenteredColumn
import GTAll.QueuePayFrozenMoments
import GTAll.QueuePhysicalMarkMaximal

namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Path GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

attribute [local irreducible] physicalWord liftFree wordColumns expectedMass hybridQueue bornOutside twoBirth

/-- The original fixed-duration, fixed-seed expectation in eq:qc-sup before
averaging seeds. No conditioning of the marks or centered columns on the rank
cap: its conditional probability appears only once. -/
theorem frozen_early_queue_expectation (M : Model V C) (g : Geometry M)
    (ge : ∀ v∈M.slow,2≤M.threshold v) (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (f R : ℕ) (room : R≤Fintype.card V)
    {p w K : ℝ} (hp : 0<p) (h1 : p<1) (wp : 0<w) (kn : 0≤K)
    (k₀ : ℝ) (ρ : ℕ → ℝ) (env : ∀ h≤f,|ρ h|≤K) :
    let n := Fintype.card V
    let D := randomEdges M.slow
    let I := PhysicalCell V f n
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p h1.le)
    let W (x : (↥D ⊕ I) → Bool) := physicalWord M (liftFree D (fun e => x (.inl e))) f n
      (initial order (∅ : Finset C)) (fun i => x (.inr i))
    let bad := {x | R<terminalWordRank M order f (W x)}
    let z (c : C) := (members M c).card
    let E : ℝ := R+p*f*(∑ c,(z c:ℝ)^2)+K
    let L₂ := M.slow.filter (fun v => M.threshold v=2)
    let L₃ := M.slow.filter (fun v => M.threshold v≠2)
    let N := ((L₂ \ M.seed).card:ℝ)
    let T := (L₂.card:ℝ)
    (∫ x,min 1 (physicalQueueRemainder M order f p k₀ ρ (W x)/w) ∂P)≤P.real bad+
      (|((M.slow∩M.seed).card:ℝ)-k₀|+sqrt (16*(N*(R.choose 2:ℝ)*p^2))+
        ((L₃ \ M.seed).card:ℝ)*(R.choose 3:ℝ)*p^3+
        (N*((p*R)^3/3+p^2*R/2)+(T-N)*p^2*(R:ℝ)^2/2)+
        (T*p^2/2)*((2*R+E)*queueProfileMaximum M order f p ρ+
          16*p*f*∑ c,(z c:ℝ)^3))/w := by
  let n := Fintype.card V
  let D := randomEdges M.slow
  let I := PhysicalCell V f n
  let P := Measure.pi (fun _ : ↥D ⊕ I => coin p h1.le)
  let seeded := (initial order (∅ : Finset C)).seen
  let W (x : (↥D ⊕ I) → Bool) := physicalWord M (liftFree D (fun e => x (.inl e))) f n
    (initial order (∅ : Finset C)) (fun i => x (.inr i))
  let bad := {x | R<terminalWordRank M order f (W x)}
  let z (c : C) := (members M c).card
  let E : ℝ := R+p*f*(∑ c,(z c:ℝ)^2)+K
  let L₂ := M.slow.filter (fun v => M.threshold v=2)
  let L₃ := M.slow.filter (fun v => M.threshold v≠2)
  let N := ((L₂ \ M.seed).card:ℝ)
  let T := (L₂.card:ℝ)
  let B (L : Finset V) x j := ((bornOutside L M.seed M.threshold n (wordMarks (W x)) j).card:ℝ)
  let A x := running (fun j => B L₂ x j-N*twoBirth p j) R
  let higher x := B L₃ x R
  let Z x := running (fun h => (ordinaryMass z seeded f (wordColumns M (W x)) h:ℝ)-
    expectedMass M seeded p h) f
  let v := N*((p*R)^3/3+p^2*R/2)+(T-N)*p^2*(R:ℝ)^2/2
  have pos (v : V) (hs : v∈M.slow) : 0<M.threshold v := lt_of_lt_of_le (by decide : 0<2) (ge v hs)
  have two (v : V) (hv : v∈L₂ \ M.seed) : M.threshold v=2 := (mem_filter.mp (mem_sdiff.mp hv).1).2
  have three (v : V) (hv : v∈L₃ \ M.seed) : 3≤M.threshold v := by
    obtain ⟨vs,ne⟩ := mem_filter.mp (mem_sdiff.mp hv).1
    have bound := ge v vs
    omega
  have mark := original_mark_maximal M g pos order uniq fixed f R room L₂ L₃ two three hp h1
  have zbound := original_centered_column_square M g pos order uniq fixed f hp h1
  have hbound : (∫ x,higher x ∂P)≤((L₃ \ M.seed).card:ℝ)*(R.choose 3:ℝ)*p^3 := by
    apply le_trans _ mark.2
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro x
    exact (le_abs_self (higher x)).trans (le_running (B L₃ x) le_rfl)
  have diff : 0≤T-N := sub_nonneg.mpr (by dsimp only [N,T]; exact_mod_cast card_le_card (sdiff_subset : L₂ \ M.seed⊆L₂))
  have non : 0≤N := Nat.cast_nonneg _
  have tn : 0≤T := Nat.cast_nonneg _
  have nn : 0≤v := add_nonneg
    (mul_nonneg non (add_nonneg (by positivity) (by positivity)))
    (div_nonneg (mul_nonneg (mul_nonneg diff (sq_nonneg p)) (sq_nonneg _)) (by norm_num))
  have sum₂ : 0≤∑ c,(z c:ℝ)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have ep : 0≤E := add_nonneg (add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg hp.le (Nat.cast_nonneg _)) sum₂)) kn
  have profile_nonneg : 0≤queueProfileMaximum M order f p ρ := by
    unfold queueProfileMaximum
    exact running_nonneg _ _
  have ep' : 0≤(2*(R:ℝ)+E)*queueProfileMaximum M order f p ρ :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg R)) ep) profile_nonneg
  let X x := physicalQueueRemainder M order f p k₀ ρ (W x)
  have xn (x) : 0≤X x := by
    dsimp only [X,physicalQueueRemainder]
    exact running_nonneg _ _
  have yn (x) : 0≤A x := running_nonneg _ _
  have hn (x) : 0≤higher x := Nat.cast_nonneg _
  have factor : 0≤T*p^2/2 := div_nonneg (mul_nonneg tn (sq_nonneg _)) (by norm_num)
  apply integrate_frozen_queue_moments P bad X A higher Z |((M.slow∩M.seed).card:ℝ)-k₀| v
    (T*p^2/2) ((2*R+E)*queueProfileMaximum M order f p ρ) (16*(N*(R.choose 2:ℝ)*p^2))
    (((L₃ \ M.seed).card:ℝ)*(R.choose 3:ℝ)*p^3) (16*p*f*∑ c,(z c:ℝ)^3) wp
    xn yn hn (abs_nonneg _) nn factor ep' mark.1 hbound zbound
  intro x hx
  have cap : terminalWordRank M order f (W x)≤R := le_of_not_gt hx
  have prof := original_word_profile_cap M seeded hp.le h1.le f R ρ K (W x) env cap
  exact early_word_queue_residual M order f R p k₀ E hp.le h1.le ρ (W x) cap prof

end GTAll.Service
