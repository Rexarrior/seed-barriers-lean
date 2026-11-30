import GTAll.PrescribedWindowLatentError
import GTAll.PrescribedWindowProbabilisticMinimum
import GTAll.PrescribedWindowTrueClockDrift

namespace GTAll.Prescribed
open Real Set Filter MeasureTheory GTAll.Clocks GTAll.ClockMargins GTAll.ERCenter

local instance physicalMinimumSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance physicalMinimumDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Reparameterizing by the fraction of exposed ends covers every physical instant. -/
theorem physical_clock_image {t : ℝ} (tp : 0<t) (early : 16*t≤1/2) :
    (fun s => clockTime (s*t)) '' Icc 0 16=Icc 0 (clockTime (16*t)) := by
  have lim : 16*t<1 := early.trans_lt (by norm_num)
  have back := clock_inverse (mul_nonneg (by norm_num : (0:ℝ)≤16) tp.le) early (by norm_num : (1/2:ℝ)<1)
  ext u
  constructor
  · rintro ⟨s,hs,rfl⟩
    have le := mul_le_mul_of_nonneg_right hs.2 tp.le
    exact ⟨(clock_inverse (mul_nonneg hs.1 tp.le) (le.trans early) (by norm_num : (1/2:ℝ)<1)).1,clock_mono le lim⟩
  · intro h
    have inv := clock_time_hit h.1
    have le : hitProb u≤hitProb (clockTime (16*t)) := by
      unfold hitProb
      exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg h.2)) _
    refine ⟨hitProb u/t,⟨div_nonneg inv.1.1 tp.le,(div_le_iff₀ tp).mpr (le.trans_eq back.2.1)⟩,?_⟩
    change clockTime ((hitProb u/t)*t)=u
    rw [div_mul_cancel₀ _ tp.ne',inv.2]

/-- Finite physical minimum estimate with explicit prices. The deterministic
penalty and shift premises are precisely the conclusions in eq:pw-penalty.
The low height uses the original stub count and physical interval at all times. -/
theorem physical_minimum_prices {n k : ℕ} (j : Fin n → ℕ)
    (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (a : ℕ) (ha : a≤Fintype.card (Fin n)) {d t m α x H δ M e : ℝ}
    (np : 0<n) (dp : 0<d) (avg : mean (fun i => (j i:ℝ))=d) (tp : 0<t) (early : 16*t≤1/2)
    (caps : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1)
    (mid : m∈Icc 0 16) (hn : 0≤H) (dn : 0≤δ) (mp : 0<M) (ep : 0<e) (cut : 2*M≤H*δ^2) :
    let P := inputLaw j (fun _ => ν) a ha
    let σ := d*sqrt (n*t)
    let F := response j d (thresholdCDF ν)
    let D (b s : ℝ) := n*d*(1-s*t)*GTAll.drift F (b/n) (s*t)
    let A := originalOrdinaryHeight j ν t d
    let Y (u : ℝ) (z : ClockInput j) := ((endCount k:ℝ)*exp (-2*u)-observedInactive j z u)/σ
    let R z u := (meanProfile j (fun _ => ν) a u-observedInactive j z u)/σ-
      ordinaryField j z.1.1 ν u (fun i => (z.2 i,z.1.2 i))/σ
    D (n*α) m=0 → (∀ s∈Icc 0 16,H*(s-m)^2≤D (n*α) s/σ) →
    (∀ s∈Icc 0 16,|(D a s-D (n*α) s)/σ-x|≤e/6) →
    P.real {z | e≤|sInf ((fun u => Y u z) '' Icc 0 (clockTime (16*t)))-(x+A m z)|}≤
      32768/M^2+2048*δ/(e/3)^2+P.real {z | ∃ u∈Icc 0 (clockTime (16*t)),e/6≤|R z u|} := by
  intro P σ F D A Y R vanish penalty shift
  let U s := clockTime (s*t)
  have imageU : U '' Icc 0 16=Icc 0 (clockTime (16*t)) := physical_clock_image tp early
  have mapY (z : ClockInput j) : (fun s => Y (U s) z) '' Icc 0 16=(fun u => Y u z) '' Icc 0 (clockTime (16*t)) := by
    rw [←imageU,Set.image_image]
  have main := continuum_minimum_error P (Icc 0 16) A (fun s z => Y (U s) z) (fun s => D (n*α) s/σ)
    (x:=x) mid (by change D (n*α) m/σ=0; rw [vanish,zero_div]) hn dn ep cut penalty
  simp_rw [mapY] at main
  apply main.trans
  apply add_le_add (add_le_add (joint_window_global j ν ha np dp tp early caps thin mp)
    (joint_window_oscillation j ν ha np dp tp early caps thin mid dn (by positivity : 0<e/3)))
  apply measureReal_mono (μ:=P) _ (measure_ne_top _ _)
  rintro z ⟨s,hs,big⟩
  have zi := clock_inverse (mul_nonneg hs.1 tp.le) ((mul_le_mul_of_nonneg_right hs.2 tp.le).trans early) (by norm_num : (1/2:ℝ)<1)
  have drift := (prescribed_original_clock_drift np j idx dp avg ν a zi.1).2
  change (endCount k:ℝ)*exp (-2*U s)-meanProfile j (fun _ => ν) a (U s)=
    n*d*(1-hitProb (U s))*GTAll.drift F (a/n) (hitProb (U s)) at drift
  have inverse : hitProb (U s)=s*t := zi.2.1
  have drift' : (endCount k:ℝ)*exp (-2*U s)-meanProfile j (fun _ => ν) a (U s)=D a s := by
    simpa only [D,inverse] using drift
  have eq : Y (U s) z-(x+D (n*α) s/σ+A s z) =
      R z (U s)+((D a s-D (n*α) s)/σ-x) := by
    rw [←drift']; dsimp only [Y,R,A,originalOrdinaryHeight,U,σ]; ring
  rw [eq] at big
  refine ⟨U s,by rw [←imageU]; exact Set.mem_image_of_mem U hs,?_⟩
  linarith only [big,abs_add (R z (U s)) ((D a s-D (n*α) s)/σ-x),shift s hs,ep]

end GTAll.Prescribed
