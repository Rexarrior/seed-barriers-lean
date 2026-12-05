import GTAll.OriginalDeadlineCapEvent
import GTAll.OriginalEnergyScale
namespace GTAll.Service
open MeasureTheory Finset GTAll.Revealment
open Classical

/-- The full, uncapped number of served outside labels agrees with the
counter used in the joint deadline lemma. -/
theorem full_outside_rank_eq_services {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
    (M : Model V C) (g : Geometry M) (order : List (C×V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (b : Edges V) (τ : ℝ) :
    (M.slow∩labels (fullHistory M order b τ)).card=(fullState M order b τ).services := by
  let N := Fintype.card V
  let A := through (withCaps M N (N+1)) τ
  have geo : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have cnt := capped_source_count A geo order uniq fixed b
  exact (congrArg Finset.card cnt.2).trans cnt.1

/-- A passing exact seed set pays both physical caps and the excursion outside
the deterministic service strip with the single joint deadline cost. -/
theorem deadline_pays_stopped_strip {V C Ω : Type*} [Fintype V] [LinearOrder V] [DecidableEq C] [MeasurableSpace Ω]
    (M : Model V C) (g : Geometry M) (order : List (C×V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (d : V → Ω → ℝ) (md : ∀ i,Measurable (d i))
    (τ η : ℝ) (l u a : ℕ) (ua : u≤a) (P : Measure (Bits ↥(randomEdges M.slow) × Ω)) [IsProbabilityMeasure P] :
    let I := randomEdges M.slow
    let A (y : Bits ↥I × Ω) := withDelay M (fun i => d i y.2)
    let st (y : Bits ↥I × Ω) := fullState (A y) order (liftFree I y.1) τ
    1-η≤P.real {y | l≤(st y).services ∧ (st y).services<u ∧ u<M.serviceCap ∧ (st y).history.length≤M.massCap} →
    P.real {y | let h := (M.slow∩labels (st y).history).card
      crossesCaps (A y) order (liftFree I y.1) τ ∨ h<l ∨ a<h}≤η := by
  intro I A st succ
  have price := (physical_success_from_failure M g d md order uniq fixed τ l u M.serviceCap M.massCap P η).mpr succ
  apply (measureReal_mono (μ:=P) ?_).trans price
  intro y bad valid
  have geo : Geometry (A y) := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have eq := full_outside_rank_eq_services (A y) geo order uniq fixed (liftFree I y.1) τ
  change (M.slow∩labels (st y).history).card=(st y).services at eq
  obtain ⟨lo,hi,cap,mass⟩ := valid
  rcases bad with b|b|b
  · rcases (crosses_caps_rank_mass (A y) geo order uniq fixed _ τ).mp b with m|h
    · exact (not_lt_of_ge mass) m
    · exact (not_le_of_gt (hi.trans cap)) h
  · exact (not_lt_of_ge (lo.trans_eq eq.symm)) b
  · exact (not_lt_of_ge (eq.trans_le (hi.le.trans ua))) b

/-- Scale the two unconditional moment estimates by the same physical
energy prefactor; this keeps the service-strip and endpoint costs separate. -/
theorem normalized_bridge_budget {α t w p S D K a v L B : ℝ}
    (pn : 0≤p) (sn : 0≤S) (dn : 0≤D) (an : 0≤a) (ak : a≤K)
    (small : v≤L*K) (lp : 0≤L)
    (energy : α^2*p*S*K/w^2≤B) :
    2*(t*α/w)^2*(32*p*v*S+(2*a*p*D)^2*(a*p)*S)≤
      t^2*(64*B*L+8*B*(K*p*D)^2) := by
  let e := α^2*p*S/w^2
  have en : 0≤e := by dsimp only [e]; positivity
  have kcost : e*K≤B := by dsimp only [e]; calc _ = α^2*p*S*K/w^2 := by ring
                                                  _ ≤ B := energy
  have vcost : e*v≤B*L := (mul_le_mul_of_nonneg_left small en).trans
    ((by ring : e*(L*K)=e*K*L).trans_le (mul_le_mul_of_nonneg_right kcost lp))
  have ac := (mul_le_mul_of_nonneg_left ak en).trans kcost
  have ds := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ak pn) dn
  have tend := mul_le_mul ac (pow_le_pow_left₀ (mul_nonneg (mul_nonneg an pn) dn) ds 2) (sq_nonneg _) ((mul_nonneg en an).trans ac)
  calc _ = t^2*(64*(e*v)+8*(e*a)*(a*p*D)^2) := by dsimp [e]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [vcost,tend]) (sq_nonneg t)
end GTAll.Service
