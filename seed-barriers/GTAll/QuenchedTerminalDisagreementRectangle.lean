import GTAll.QuenchedFullTapeTerminalDisagreement
import GTAll.QuenchedEmpiricalCutBounds
import GTAll.GraphDeadlineCoefficients
import GTAll.QueueGraphPowerIdentities
import GTAll.QueueEnvironmentStatistic
namespace GTAll.Service
open Finset Set Real MeasureTheory GTAll.ERCenter GTAll.Quenched GTAll.Marks GTAll.Path GTAll.Revealment GTAll.Clocks
open Classical
attribute [local instance 2000] minimumFinEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
attribute [local irreducible] fullTapeReferenceEvent fullTapeTerminalDisagreement earlyGraphSupremum graphFromObservation closure
set_option maxHeartbeats 1800000

/-- The finite same-trial terminal disagreement bound uses only the original four observed
populations, center geometry, horizon admission and the test displacement.
The tolerance u may be any function of this frozen observation. -/
theorem terminal_disagreement_on_cut_rectangle {n k : ℕ} (hk : k≤n) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (positive : ∀ v,0<r v) (o : EarlyServiceOrders r H) (delay0 : ∀ v,0≤o.delays v)
    {c q qmin d B ℓ X kH F u L : ℝ} (np : 0<(n:ℝ)) (d2 : 2≤d) (p1 : d/n<1)
    (cp : 0<c) (qp : 0<qmin) (qq : qmin≤q) (q1 : q≤1) (Bp : 0<B) (lg : 1≤ℓ) (Xn : 0≤X)
    (deg : d^7≤n) (Ln : 0≤L) (large : 8*c*(L+1)≤B) (bigD : 8*B/c^2≤d)
    (target : ℕ) (twoRank : 2≤B*n/d^4) (oneStrip : 1≤(B*n/d^4)/ℓ^2)
    (room : ⌊B*n/d^4⌋₊≤n) (apart : ⌊B*n/d^4⌋₊+(univ.filter (fun v => r v=1)).card<target) :
    let v : ReferenceCoefficients := ⟨(univ.filter (fun v => r v=1)).card,(univ.filter (fun v => r v=2)).card,ordinaryPower H 2,ordinaryPower H 3⟩
    let p := d/n
    let T := B*n/d^4
    let f := ⌊T⌋₊
    let w := sqrt (n/(q*d^3))
    let a := v.secondCount*p^2
    let s := 1+p*v.susceptibility
    let γ := v.susceptibility/n
    let t := p^2*v.third
    let lo := 1/(2*c)/2
    let U := 1+2/c
    let g := 2/c
    let A := 1/lo+g*X/qmin
    let C := X*(1+g*(1/lo+U*B))+g^2*X^2/(2*qmin)+U^2/2
    let T₃ := 2/c^3
    let R := retainedMass s (γ*kH) t F
    let coeff := a*retainedMass s (γ*k) t F
    inCoefficientBand c n d q v → RetainedCenter ((n-v.firstCount)/n) a s γ t T kH F →
    a*R*(s-t*F)=1 → 0≤R → lo*d≤s-t*T → t*R≤(lo*d)^2/2 → |(k:ℝ)-kH|≤X*w →
    let cells := randomEdges (univ.filter (fun z => 2≤r z))
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let Q := Measure.pi (fun _ : ↥cells => coin p p1.le)
    let P := Measure.pi (fun _ : ↥cells ⊕ I => coin p p1.le)
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
    let size (S : Finset (Fin n)) (b : ↥cells → Bool) := (closure (graphFromObservation r H b) r S).card
    let middle := (σ.prod Q).real {z | size z.1 z.2∈Set.Ico ⌊L*n/d^3⌋₊ target}
    let err := (σ.prod P).real {z | u*w<earlyGraphSupremum r H z.1 o.delays o.initialOrder o.outsideScan o.componentOrder f k p z.2}
    let cut := ((k:ℝ)-kH)/w
    let test := fullTapeReferenceEvent r H ⟨k,Nat.lt_succ_of_le hk⟩ (fun _ => o.delays) o.initialOrder o.outsideScan o.componentOrder f ⌊F⌋₊ p p1.le (coeff/w)
    let short := (32*B/c^3)*d^5/n
    let far := 16*(A+U*B)^2*B*T₃/(qmin*sqrt qmin*lo^2*B^2*d/(16*ℓ^4))^2
    let near := (128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T₃/ℓ
    fullTapeTerminalDisagreement r H ⟨k,Nat.lt_succ_of_le hk⟩ (fun _ => o.delays) o.initialOrder o.outsideScan o.componentOrder f ⌊F⌋₊ p p1.le (coeff/w) cut target≤middle+short+
      (far+err+near+test {z | |cut+z|≤u+C/d+1/sqrt ℓ}) := by
  intro v p T f w a s γ t lo U g A C T₃ R coeff band center stat mass slope curve budget cells I Q P σ size middle err cut test short far near
  let M := graphModel r H ∅ o.delays (labelOrder o.outsideScan) (graphWalk r H o.componentOrder) n (n+1) none
  have dp := zero_lt_two.trans_le d2
  have vp : 0≤v.firstCount := Nat.cast_nonneg _
  have vu : v.secondCount≤n := by simpa only [v,Nat.cast_le,Fintype.card_fin] using
    (show ((univ.filter (fun x => r x=2)).card:ℝ)≤(Fintype.card (Fin n):ℝ) by exact_mod_cast Finset.card_le_univ _)
  obtain ⟨w1,_,gn,tn,sn,amin,amax,smax,anchor,width⟩ :=
    empirical_cut_bounds (e:=u*w) (ℓ:=ℓ) v np d2 cp qp qq q1 Bp Xn vp vu band deg center.2.1 slope stat budget
  have wp : 0<w := zero_lt_one.trans_le w1
  have scal := graph_deadline_populations r positive H ∅ o.delays (labelOrder o.outsideScan) (graphWalk r H o.componentOrder) n (n+1) none
  have lm : (M.slow.card:ℝ)/n=(n-v.firstCount)/n := congrArg (fun x : ℝ => x/n) scal.1
  have am : ((M.slow.filter (fun x => M.threshold x=2)).card:ℝ)*p^2=a :=
    congrArg (fun F' : Finset (Fin n) => (F'.card:ℝ)*p^2) scal.2.1
  have cub : (∑ i : H.ConnectedComponent,((members M i).card:ℝ)^3)≤T₃*n*d^2 := by
    rw [original_service_component_power]
    exact band.2.2.2.2.trans_eq (by dsimp only [T₃]; ring)
  let D := X*w*(|(n-v.firstCount)/n-1|+γ*(1/(lo*d)+a*s*T))+a*γ^2*(X*w)^2/2
  have finite := original_full_tape_terminal_disagreement (kH:=kH) (F:=F) (e:=u*w) (m:=lo*d) hk r H positive
    o.delays delay0 o.initialOrder o.outsideScan o.componentOrder np dp p1 qp qq q1
    (show 0<lo by dsimp only [lo]; positivity) Bp lg deg le_rfl Xn (show 0≤A by dsimp only [A,lo,g]; positivity)
    (show 0≤U by dsimp only [U]; positivity) (show 0≤T₃ by dsimp only [T₃]; positivity)
    target cp Ln large bigD twoRank band.2.2.1.1 band.2.2.2.2 room apart
  dsimp only at finite
  change (M.slow.card:ℝ)/n=(n-v.firstCount)/n at lm
  simp only [M] at lm am cub
  rw [lm,am] at finite
  have pay := finite center stat gn tn sn slope mass curve budget amin amax smax cub center.2.1 oneStrip anchor
  apply pay.trans
  have mid : (σ.prod Q).real {z | ⌊L*n/d^3⌋₊<size z.1 z.2 ∧ size z.1 z.2<target}≤middle :=
    measureReal_mono (fun _ hz => ⟨hz.1.le,hz.2⟩)
  have aperture : (u*w+D+w/sqrt ℓ+a*s^2/2)/w≤u+C/d+1/sqrt ℓ := by
    change (u*w+D+w/sqrt ℓ+a*s^2/2)/w≤u*w/w+C/d+1/sqrt ℓ at width
    simpa only [mul_div_cancel_right₀ _ wp.ne'] using width
  have strip : test {z | |cut+z|≤(u*w+D+w/sqrt ℓ+a*s^2/2)/w}≤test {z | |cut+z|≤u+C/d+1/sqrt ℓ} := by
    unfold test fullTapeReferenceEvent
    apply measureReal_mono
    intro _ hz
    exact le_trans hz aperture
    exact measure_ne_top _ _
  exact add_le_add (add_le_add_right mid _) (add_le_add_left strip _)
end GTAll.Service
