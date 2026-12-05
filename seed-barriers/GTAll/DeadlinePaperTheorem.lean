import GTAll.DeadlineGraphMaskInputs
import GTAll.DeadlineJointScaleTransfer
import GTAll.DeadlineUniformClockPayments
import GTAll.DeadlineUniformMassCap
import GTAll.DeadlineAllDiscreteBudgets
import GTAll.RetainedUniformCenter

namespace GTAll.Service
open Finset Filter Topology Real MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
local instance (priority := 2000) paperFinalFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] fullState withDelay liftFree members expectedMass

/-- Counts at the common deadline (lem:qc-deadline). The constants and the
eventual index precede every frozen graph and seed sample. The actual
unrevealed undirected bits and the original exponential durations are sampled
only after fixing those data. All deterministic budgets follow from the
manuscript mask, the defining zero minimum, and fixed admissible constants. -/
theorem manuscript_deadline_uniform {d : ℕ → ℝ} {qmin c B J K₀ C_A a₀ C₀ C_m : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (Dp : 0<C_A)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (positive : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    PaperDeadlineUniform d qmin c B J K₀ C_A a₀ C₀ C_m := by
  let g := 2/c
  let Cut := c/qmin
  let C := Cut+1
  let T := 2*B/c^3
  let G := 2/c^3
  let errC := 2+g
  let A' := 5+C*errC
  have gp : 0<g := by dsimp [g]; positivity
  have cutp : 0<Cut := div_pos cp qp
  have rp : 0<C := by dsimp [C]; positivity
  have Tp : 0<T := by dsimp [T]; positivity
  have Gp : 0<G := by dsimp [G]; positivity
  have ep : 0<errC := by dsimp [errC]; positivity
  have Ap : 0<A' := by dsimp [A']; positivity
  have jp : 0<J+2 := by linarith only [Jp]
  obtain ⟨a,_,Z,Zp,bc,bp,CC,Cp,geometry⟩ := uniform_retained_centers cp qp Bp largeB positive lower upper
  let α := 1/(4*CC*(J+2)^2)
  let β := 1/(3*bc^2)
  have αp : 0<α := by dsimp [α]; positivity
  have βp : 0<β := by dsimp [β]; positivity
  obtain ⟨c₇,c7,c₈,c8,spend⟩ := original_deadline_uniform_cost (B:=B) (tC:=B) (bC:=B)
    (V₁:=B*G) (V₂:=C^2) (D₀:=C_A) Bp Bp Bp (mul_pos Bp Gp) (sq_pos_of_pos rp) Dp αp βp bp
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have sizes := deadline_uniform_growth 1 zero_lt_one positive lower upper
  have ranks := deadline_uniform_observer_ranks Bp Jp Kp Zp cutp qp positive lower upper
  have clocks := deadline_uniform_clock_payments Bp Jp Zp bp Cp Ap.le positive lower upper
  have caps := uniform_original_mass_cap (K:=errC) (T:=T) qp cp Bp Jp (by positivity) (show 0<1+2/c by positivity)
    ep.le Tp.le small smallc chooseJ positive lower upper
  have disc := deadline_all_discrete_budgets (G:=G) Bp rp gp.le positive lower upper
  refine ⟨6,by norm_num,c₇,c7,c₈,c8,?_⟩
  filter_upwards [ns.eventually_gt_atTop 1,sizes,geometry,ranks,clocks,caps,disc] with n nn size geo rankPay clockPay capPay discPay
  obtain ⟨d2,_,l2,_,edge,_,_,_,_⟩ := size
  have np := zero_lt_one.trans nn
  have d1 : 1≤d n := by linarith only [d2]
  have dp := zero_lt_one.trans_le d1
  have l1 : 1≤log n := by linarith only [l2]
  have lp := log_pos nn
  refine ⟨div_pos dp np,edge,?_⟩
  intro q qq k r pos H inst S ord scan walk kH F
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S.val (labelOrder ord)
  let z (j : H.ConnectedComponent) := (members M j).card
  let S₂ := ∑ j,(z j:ℝ)^2
  let S₃ := ∑ j,(z j:ℝ)^3
  let M₁ := ((univ.filter (fun v => r v=1)).card:ℝ)
  let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
  let L₂ := M.slow.filter (fun v => r v=2)
  let L₃ := M.slow.filter (fun v => r v≠2)
  let N := ((L₂ \ S.val).card:ℝ)
  let O := ((L₃ \ S.val).card:ℝ)
  let L := ((n:ℝ)-M₁)/n
  let p := d n/n
  let s := 1+p*S₂
  let γ := S₂/n
  let t := p^2*S₃
  let H₀ := B*n/(d n)^4
  let ℓ := log n
  let A := H₀/ℓ^5
  let Δ := H₀/ℓ^2
  let ρ := retainedMass s (γ*kH) t
  let k₀ := kH*M.slow.card/n
  let ψ (i : ℕ) := k₀+(L₂.card:ℝ)*p^2*(ρ i)^2/2-i
  let l := ⌊F-(J+1)*Δ⌋₊
  let b := ⌊F-J*Δ⌋₊
  let u := ⌈F-(J-1)*Δ⌉₊
  let τ := ∑ i∈range b,(ψ i)⁻¹
  let R := ⌈Cut*n/(d n)^3⌉₊
  let K := ⌈K₀*n/(q*(d n)^4)⌉₊
  let cap := ⌊(1-4/ℓ^2)*min (ρ F) (c*n/(q*(d n)^3))⌋₊
  let m := bc*H₀/ℓ^4
  let U := ℓ^6/(3*bc^2*H₀)
  let e := ℓ^2/(4*CC*(J+2)^2)
  let E₀ := (1+g)*d n*A
  have Hp : 0<H₀ := by dsimp [H₀]; positivity
  have Apos : 0<A := div_pos Hp (pow_pos lp 5)
  have Δp : 0<Δ := div_pos Hp (sq_pos_of_pos lp)
  dsimp only
  intro center mask ed
  obtain ⟨slow,eqTwo,excluded,count,sus,third,two,maxV,refS,ref₂⟩ := physical_mask_inputs r pos H S ord scan walk cp dp mask
  change (M.slow.card:ℝ)=(n:ℝ)-M₁ at slow
  change (L₂.card:ℝ)=M₂ at eqTwo
  change (L₂.card:ℝ)-N≤(S.val.card:ℝ) at excluded
  have center' : RetainedCenter L (M₂*p^2) s γ t H₀ kH F := by
    change RetainedCenter ((M.slow.card:ℝ)/n) (M₂*p^2) s γ t H₀ kH F at center
    rw [slow] at center
    exact center
  obtain ⟨j,F',_,uniq,_,_,loc,inner,stationary,sl,sl',tnF,tmax,envelope⟩ :=
    geo q M₁ M₂ S₂ S₃ qq.1 qq.2 (Nat.cast_nonneg _) count two sus third
  obtain ⟨rfl,rfl⟩ := uniq kH F center'
  have kp := center'.1
  have Lk : k₀=L*kH := by dsimp only [k₀,L]; rw [slow]; ring
  have qpos := qp.trans_le qq.1
  have bd := retained_rectangle_inputs np d2 cp qpos Bp count two sus third
  obtain ⟨_,half,γn,γmax,tn,_,_,_,_,_⟩ := bd
  have curve (i : ℕ) (hi : (i:ℝ)<F) : bc*(F-i)^2/H₀≤ψ i ∧ ψ i≤CC*(F-i)^2/H₀ := by
    change _≤k₀+(L₂.card:ℝ)*p^2*(ρ i)^2/2-i ∧ k₀+(L₂.card:ℝ)*p^2*(ρ i)^2/2-i≤_
    rw [Lk,eqTwo]
    exact envelope i (Nat.cast_nonneg _) hi.le
  obtain ⟨room,_,_,_,ufloor,uK,un,Rn,_,rm⟩ := rankPay q F qq.1 qq.2 loc inner.2.le
  obtain ⟨lu,up,uf,slack,low,vL,vU,left,right⟩ := clockPay F ψ loc inner.2.le curve
  have uH := uf.le.trans inner.2.le
  have atU := original_seed_errors_until M order (c:=c) (g:=g) (F:=F) u
    (by simpa only [Fintype.card_fin] using np) d1 Bp cm gp.le mask
  simp only [Fintype.card_fin] at atU
  have halfSlow : 1/2≤(M.slow.card:ℝ)/n := by rw [slow]; exact half
  obtain ⟨seeds,seedError,profile⟩ := atU halfSlow l1 γmax uH center
  have rn : 0≤F-(J-1)*Δ := by
    change 0≤F-(J+1)*Δ at room
    linarith only [room,Δp]
  have err : d n*A+E₀≤errC*d n*A := (by dsimp only [errC,E₀]; ring : d n*A+E₀=errC*d n*A).le
  obtain ⟨inCap,allRanks⟩ := capPay q M₂ S₂ S₃ F kH (d n*A+E₀) qq.1 qq.2 tn (mul_nonneg γn kp)
    tnF tmax sl sl' stationary ref₂ refS rn uf.le err
  have nN : 0≤N := Nat.cast_nonneg _
  have nO : 0≤O := Nat.cast_nonneg _
  have nm : N≤(L₂.card:ℝ) := by dsimp only [N]; exact_mod_cast card_le_card (sdiff_subset : L₂ \ S.val⊆L₂)
  have allCount (A : Finset (Fin n)) : (A.card:ℝ)≤n := by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin n)
  have s3n : 0≤S₃ := sum_nonneg (fun i _ => pow_nonneg (Nat.cast_nonneg (z i)) _)
  have s3max : S₃≤G*n*(d n)^2 := third.2.trans_eq (by dsimp only [G]; ring)
  have rmax : (R:ℝ)≤C*n/(d n)^3 := rm.trans_eq (by dsimp only [C]; ring)
  obtain ⟨shift,high,cost₁,cost₂⟩ := discPay u R (L₂.card:ℝ) N O S₃ nN nm (allCount L₂) nO
    (allCount _) s3n s3max (excluded.trans seeds) uH rmax
  have wt : B*n/((d n)^3*ℓ^5)=d n*A := by dsimp only [A,H₀]; field_simp; ring
  have wb : B*n/((d n)^4*ℓ^5)=A := by dsimp only [A,H₀]; ring
  let D := C_A*(d n)^2*ℓ
  have Dpos : 0<D := by dsimp only [D,ℓ]; positivity
  have mp : 0<m := by dsimp only [m,ℓ]; positivity
  have Up : 0<U := by dsimp only [U,ℓ]; positivity
  have epos : 0<e := by dsimp only [e,ℓ]; positivity
  have certified := spend r pos H S ord scan walk l u K cap R lu up uK un Rn (τ:=τ) (k₀:=k₀)
    (a:=A'*A) (e₀:=E₀) (s:=2*A) (m:=m) (U:=U) (e:=e) (D:=D) (fun h => ρ h) ed
    np d1 l1 Dpos mp Up epos slack (mul_nonneg Ap.le Apos.le)
  dsimp only at certified
  rw [wt,wb] at certified
  have success := certified low vL vU left right maxV profile seedError allRanks inCap shift high cost₁ cost₂
    le_rfl (show α*ℓ^2≤e by dsimp only [α,e]; apply le_of_eq; ring)
    (show U≤β*ℓ^6/H₀ by dsimp only [U,β]; apply le_of_eq; ring) le_rfl
  let ψ₀ (i : ℕ) := k₀+M₂*p^2*(ρ i)^2/2-i
  have time : τ=∑ i∈range b,(ψ₀ i)⁻¹ := by dsimp only [τ,ψ,ψ₀]; rw [eqTwo]
  rw [time] at success
  exact success

end GTAll.Service
