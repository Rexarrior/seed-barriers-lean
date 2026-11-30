import GTAll.ReferencePhysicalCenterScales
import GTAll.DeadlineGraphMaskInputs
import GTAll.QueueGraphPowerIdentities
import GTAll.RetainedUniformCenter
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Marks
open Classical
local instance (priority := 2000) passingCenterFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1400000
attribute [local irreducible] members manuscriptDeadlineMask selectedCenter projectedCoefficients

/-- Even on exceptional environments the physical center obligation is
available whenever a seed passes. This pointwise statement avoids paying
the probability of exceptional empirical coefficients in the energy bound. -/
theorem actual_passing_selected_center {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin) (Bp : 0<B)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,∀ q∈Set.Icc qmin 1,∀ C_A a₀ C₀ C_m : ℝ,∀ k : ℕ,∀ (z : ReferenceInput n) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent],
    let e : EnvironmentPoint := ⟨n,z⟩
    let θ : ℝ × ℝ := selectedCenter (projectedCoefficients c (d n) q e) n (d n) B
    empiricalAtom 1 e=((univ.filter (fun v => r v=1)).card:ℝ) →
    empiricalAtom 2 e=((univ.filter (fun v => r v=2)).card:ℝ) →
    (∀ j,ordinaryPower H j=empiricalPower j e) →
    (∀ v,0<r v) → ∀ (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n))
      (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)),
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let S₂ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^2
    let S₃ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^3
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let p := d n/n
    manuscriptDeadlineMask M order c (d n) q B C_A a₀ C₀ C_m θ.1 →
    RetainedCenter ((M.slow.card:ℝ)/n) (M₂*p^2) (1+p*S₂) (S₂/n) (p^2*S₃) (B*n/(d n)^4) θ.1 θ.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,geo⟩ := uniform_retained_centers cp qp Bp largeB pos lower upper
  filter_upwards [geo,pos,eventually_gt_atTop (0:ℕ)] with n centers dp nz
  intro q qq C_A a₀ C₀ C_m k z r H inst e θ mone mtwo powers rv S ord scan walk M order S₂ S₃ M₂ p mask
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  obtain ⟨rows,_,_,count,sus,third,two,_,_,_⟩ := physical_mask_inputs r rv H S ord scan walk cp dp mask
  let cfs := empiricalCoefficients e
  have pow (j : ℕ) :
      (∑ u : H.ConnectedComponent,((members M u).card:ℝ)^j)=empiricalPower j e := by
    refine Eq.trans ?_ (powers j)
    exact original_service_component_power r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) j
  have s2 : S₂=cfs.susceptibility := pow 2
  have s3 : S₃=cfs.third := pow 3
  have m2 : M₂=cfs.secondCount := mtwo.symm
  have m1 : cfs.firstCount=((univ.filter (fun v => r v=1)).card:ℝ) := mone
  have pop : (M.slow.card:ℝ)=(n:ℝ)-cfs.firstCount := by rw [m1]; exact rows
  have first : |d n*(1-cfs.firstCount*p)-c|≤c/8 := by
    have v := mask
    unfold manuscriptDeadlineMask at v
    rw [m1]
    have b := v.1
    simpa only [Fintype.card_fin] using b
  have band : inCoefficientBand c n (d n) q cfs := by
    exact ⟨first,by rw [←m2]; exact two,by rw [←s2]; exact sus,by rw [←s3]; exact third⟩
  have fix := coefficient_projection_fixed dp e np band
  have inside := centers q cfs.firstCount M₂ S₂ S₃ qq.1 qq.2 (by rw [m1]; exact Nat.cast_nonneg _) (by rw [m1]; exact count) two sus third
  obtain ⟨k',F',existsCenter,_⟩ := inside
  have has : ∃ y,cfs.centerAt n (d n) B y := by
    refine ⟨(k',F'),?_⟩
    simpa only [ReferenceCoefficients.centerAt,←m2,←s2,←s3] using existsCenter
  have chosen : cfs.centerAt n (d n) B θ := by
    dsimp only [θ]
    rw [fix]
    change cfs.centerAt n (d n) B (selectedCenter cfs n (d n) B)
    rw [selectedCenter,dif_pos has]
    exact Classical.choose_spec has
  simpa only [ReferenceCoefficients.centerAt,←m2,←s2,←s3,←pop] using chosen
end GTAll.Service
