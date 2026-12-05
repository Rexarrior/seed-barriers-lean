import GTAll.PrescribedPhysicalFourthOscillation
import GTAll.PrescribedWindowCenteredOrdinary
import GTAll.PrescribedBrownianUnits
namespace GTAll.Prescribed
open MeasureTheory Finset GTAll.Path GTAll.Clocks
open scoped Classical

/-- Unconditional on the original clock rows, conditional on any fixed
seed set. The correction from one row is of order delta/a0². -/
theorem original_brownian_cell_price {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {d K left δ ε : ℝ}
    (np : 0<(n:ℝ)) (dp : 0<d) (kp : 0<K) (lp : 0≤left) (δp : 0≤δ) (ep : 0<ε)
    (cap : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1) :
    let a := brownianSeedUnit n K
    let u := brownianClockUnit n K
    let l := left*u
    let r := (left+δ)*u
    let P := Measure.pi (fun i => clockRowLaw (j i) ν)
    let M ω := ⨆ t : Time l r,|ordinaryField j S ν t.val ω-ordinaryField j S ν l ω|
    P.real {ω | ε*(d*a)≤M ω} ≤ (192/ε^4)*(32*δ/a^2+64*δ^2) := by
  intro a u l r P M
  obtain ⟨ap,up,_,nu,_⟩ := brownian_units np kp
  change (n:ℝ)*u=a^2 at nu
  have ln : 0≤l := mul_nonneg lp up.le
  have lr : l≤r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right δp) up.le
  have raw := ordinary_clock_fourth_supremum j S ν cap thin ln lr
  let X (i : Fin n) (ω : ∀ v,(Fin (j v) → ℝ) × ℕ) (t : Time l r) := if i∈S then 0 else
    ordinaryLoss (j i) t.val (ω i)-ordinaryLoss (j i) l (ω i)
  have same (ω) : (⨆ t,|centered X P ω t|)=M ω := by
    apply congrArg sSup
    apply congrArg Set.range
    funext t
    exact congrArg abs (ordinary_field_increment j S ν t ω)
  obtain ⟨_,integral,bound⟩ := raw
  change Integrable (fun ω => (⨆ t,|centered X P ω t|)^4) P at integral
  change (∫ ω,(⨆ t,|centered X P ω t|)^4 ∂P)≤_ at bound
  simp_rw [same] at integral bound
  have pay := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun ω => (M ω)^4)
    (.of_forall fun _ => by positivity) integral ((ε*(d*a))^4)
  have inc : {ω | ε*(d*a)≤M ω}⊆{ω | (ε*(d*a))^4≤(M ω)^4} :=
    fun _ h => pow_le_pow_left₀ (show 0≤ε*(d*a) by positivity) h 4
  have th : 0<(ε*(d*a))^4 := by positivity
  have paid := ((mul_le_mul_of_nonneg_left (measureReal_mono (μ:=P) inc) th.le).trans pay).trans bound
  have dx : r-l=u*δ := by dsimp only [r,l]; ring
  rw [dx] at paid
  have id1 : 32*(n:ℝ)*d^4*(u*δ)=32*a^2*d^4*δ := by rw [←nu]; ring
  have id2 : 8*(n:ℝ)*d^2*(u*δ)=8*a^2*d^2*δ := by rw [←nu]; ring
  rw [id1,id2] at paid
  have divided := (le_div_iff₀ th).mpr (le_of_eq_of_le (mul_comm _ _) paid)
  apply divided.trans_eq
  field_simp [ep.ne',dp.ne',ap.ne']; ring
end GTAll.Prescribed
