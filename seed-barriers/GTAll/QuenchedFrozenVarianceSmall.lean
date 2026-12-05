import GTAll.QuenchedFrozenOriginalFourier
import GTAll.QuenchedFourierRemainder
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
local instance (priority := 2000) frozenSmallFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 800000
attribute [local irreducible] frozenPhaseEnergy frozenPhaseVariance

/-- Uniformly over all original frozen environments, seed budgets and
physical traversal orders, the integrated original-edge phase variance
tends to zero after imposing the manuscript's actual mask. The retained
center is required only if some exact set passes. -/
theorem frozen_original_variance_small {d : ℕ → ℝ} {qmin c B J K₀ C_A a₀ C₀ C_m : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (Dp : 0<C_A)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) (t : ℝ) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ q∈Set.Icc qmin 1,∀ (k : ℕ) (kn : k≤n) (r : Fin n → ℕ), (∀ v,0<r v) →
    ∀ (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
      (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (kH F : ℝ),
    let base (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order (S : Finset (Fin n)) := graphInitial r H S (labelOrder ord)
    let mask (S : ExactSeeds n k) := manuscriptDeadlineMask (base S.val) (order S.val) c (d n) q B C_A a₀ C₀ C_m kH
    let S₂ := ∑ j : H.ConnectedComponent,((members (base ∅) j).card:ℝ)^2
    let S₃ := ∑ j : H.ConnectedComponent,((members (base ∅) j).card:ℝ)^3
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let p := d n/n
    ((∃ S,mask S) → RetainedCenter (((base ∅).slow.card:ℝ)/n) (M₂*p^2)
      (1+p*S₂) (S₂/n) (p^2*S₃) (B*n/(d n)^4) kH F) →
    frozenPhaseVariance kn r H ord scan walk (d n) q c B J K₀ C_A a₀ C₀ C_m kH F t<ε := by
  obtain ⟨C,Cp,c₇,p₇,c₈,p₈,fast,low⟩ := frozen_original_fourier_bound
    (C₀:=C₀) qp cp Bp Jp Kp Dp small smallc cm largeB chooseJ pos lower upper t
  obtain ⟨G,Gp,g₇,b₇,g₈,b₈,A,An,decay,high⟩ := physical_frozen_energy_bound
    (C₀:=C₀) qp cp Bp Jp Kp Dp small smallc cm largeB chooseJ pos lower upper t
  let err (C a b : ℝ) (n : ℕ) := C*(n+1)*exp (-a*n/((d n)^5*(log n)^10))+
    C*exp (-b*n/((d n)^4*(log n)^2))
  let D := 2*(3*B+(c/qmin)^2)+C_A*(3*B+K₀/qmin+1)
  let j (n : ℕ) := ⌊(d n)^((4:ℝ)⁻¹)⌋₊
  have kn := (Bp.trans Kp).le
  have Dn : 0≤D := by dsimp only [D]; positivity
  have cap : Tendsto (err C c₇ c₈) atTop (𝓝 0) := by simpa only [pow_zero,one_mul,err] using fast 0
  have tend := original_fourier_bound_vanishes (η:=err C c₇ c₈) (ζ:=err G g₇ g₈) D A Dn An
    pos lower upper cap (decay 2) (.of_forall (fun n => by dsimp only [err]; constructor <;> positivity))
  intro ε ep
  filter_upwards [low,high,tend.eventually (gt_mem_nhds ep),
    (component_window_rates pos lower upper).1.eventually_ge_atTop 1] with n graph energy price large
  intro q qq k ha r rv H inst ord scan walk kH F base order mask S₂ S₃ M₂ p center
  have one : 1≤(d n)^((4:ℝ)⁻¹) := Real.one_le_rpow large (by norm_num)
  have jp : 0<j n := Nat.le_floor (by simpa using one : ((1:ℕ):ℝ)≤(d n)^((4:ℝ)⁻¹))
  have bound := graph q qq k ha r rv H ord scan walk kH F center (j n) jp
  have top := energy q qq k ha r rv H ord scan walk kH F center
  exact (bound.trans (add_le_add_left (div_le_div_of_nonneg_right top (by positivity)) _)).trans_lt price
end GTAll.Service
