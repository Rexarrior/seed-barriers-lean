import GTAll.QuenchedOriginalTerminalTwoNoisePrices
import GTAll.ConditionalTerminalL2
namespace GTAll.Service
open Finset Set Real MeasureTheory GTAll.ERCenter GTAll.Quenched GTAll.Marks GTAll.Path GTAll.Revealment GTAll.Clocks
open Classical
open scoped symmDiff
attribute [local instance 2000] minimumFinEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
attribute [local irreducible] earlyGraphSupremum graphFromObservation closure
set_option maxHeartbeats 1400000

/-- Finite comparison after drawing the actual uniform exact-size seed.
Only the middle terminal probability, stopped-queue residual and moving
reference strip are left as probabilities; all three use the original tape. -/
theorem exact_seed_terminal_sign_three_prices {n k : ℕ} (hk : k≤n) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (positive : ∀ v,0<r v) (delay : Fin n → ℝ) (delay0 : ∀ v,0≤delay v)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    {d q qmin lo m B ℓ kH F X e A U T₃ : ℝ} (np : 0<(n:ℝ)) (dp : 0<d) (p1 : d/n<1)
    (qp : 0<qmin) (qc : qmin≤q) (q1 : q≤1) (lp : 0<lo) (Bp : 0<B) (lg : 1≤ℓ)
    (high : d^7≤n) (deriv : lo*d≤m) (Xn : 0≤X) (An : 0≤A) (Un : 0≤U) (Tn : 0≤T₃)
    (target : ℕ) {c cutoff : ℝ} (cp : 0<c) (cn : 0≤cutoff)
    (big : 8*c*(cutoff+1)≤B) (deg : 8*B/c^2≤d) (size : 2≤B*n/d^4)
    (second : (n:ℝ)/(2*c)≤ordinaryPower H 2) (third : ordinaryPower H 3≤2*n*d^2/c^3)
    (room : ⌊B*n/d^4⌋₊≤n) (apart : ⌊B*n/d^4⌋₊+(Finset.univ.filter (fun v => r v=1)).card<target) :
    let p := d/n
    let T := B*n/d^4
    let f := ⌊T⌋₊
    let Δ := T/ℓ^2
    let w := sqrt (n/(q*d^3))
    let M (S : Finset (Fin n)) := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order (S : Finset (Fin n)) := graphInitial r H S (labelOrder ord)
    let seen S := (initial (order S) (∅ : Finset H.ConnectedComponent)).seen
    let z (i : H.ConnectedComponent) := (members (M ∅) i).card
    let L := ((M ∅).slow.card:ℝ)/n
    let a := (((M ∅).slow.filter (fun v => (M ∅).threshold v=2)).card:ℝ)*p^2
    let s := 1+p*ordinaryPower H 2
    let γ := ordinaryPower H 2/n
    let t := p^2*ordinaryPower H 3
    let α (h : ℝ) := a*retainedMass s (γ*k) t h
    let D := X*w*(|L-1|+γ*(1/m+a*s*T))+a*γ^2*(X*w)^2/2
    let cells := randomEdges (M ∅).slow
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥cells ⊕ I => coin p p1.le)
    let law := Measure.pi (fun _ : ↥cells => coin p p1.le)
    let actual (S : Finset (Fin n)) (b : ↥cells → Bool) := (closure (graphFromObservation r H b) r S).card
    let word S x := earlyGraphWord r H S delay ord scan walk f x
    let ref S x := α F*((ordinaryMass z (seen S) f (wordColumns (M S) (word S x)) ⌊F⌋₊:ℝ)-expectedMass (M S) (seen S) p ⌊F⌋₊)
    let residual S x := earlyGraphSupremum r H S delay ord scan walk f k p x
    RetainedCenter L a s γ t T kH F → a*retainedMass s (γ*kH) t F*(s-t*F)=1 →
    0≤γ → 0≤t → 0≤s → m≤s-t*T → 0≤retainedMass s (γ*kH) t F →
    t*retainedMass s (γ*kH) t F≤m^2/2 → |(k:ℝ)-kH|≤X*w →
    qmin*d^2/(2*n)≤a → a≤d^2/n → s≤U*d → (∑ i,(z i:ℝ)^3)≤T₃*n*d^2 →
    F∈Icc 0 T → 1≤Δ → |α F|≤A/d →
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
    let yes : Set (Finset (Fin n) × (↥cells ⊕ I → Bool)) := {y | target≤actual y.1 (fun i => y.2 (.inl i))}
    let signed : Set (Finset (Fin n) × (↥cells ⊕ I → Bool)) := {y | 0<(k:ℝ)-kH+ref y.1 y.2}
    let middle : Set (Finset (Fin n) × (↥cells → Bool)) := {y | ⌊cutoff*n/d^3⌋₊<actual y.1 y.2 ∧ actual y.1 y.2<target}
    let rem : Set (Finset (Fin n) × (↥cells ⊕ I → Bool)) := {y | e<residual y.1 y.2}
    let strip : Set (Finset (Fin n) × (↥cells ⊕ I → Bool)) := {y | |(k:ℝ)-kH+ref y.1 y.2|≤e+D+w/sqrt ℓ+a*s^2/2}
    let short := (32*B/c^3)*d^5/n
    let far := 16*(A+U*B)^2*B*T₃/(qmin*sqrt qmin*lo^2*B^2*d/(16*ℓ^4))^2
    let near := (128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T₃/ℓ
    (σ.prod P).real (yes ∆ signed)≤(σ.prod law).real middle+short+
      (far+(σ.prod P).real rem+near+(σ.prod P).real strip) := by
  intro p T f Δ w M order seen z L a s γ t α D cells I P law actual word ref residual center stat gn tn sn slope mass curve budget
    count cap sc cub fc delta anchor σ yes signed middle rem strip short far near
  letI : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  letI : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  letI : IsProbabilityMeasure law := by dsimp only [law]; infer_instance
  let row (S : Finset (Fin n)) := P.real {x | (S,x)∈yes ∆ signed}
  let mid (S : Finset (Fin n)) := law.real {x | (S,x)∈middle}
  let err (S : Finset (Fin n)) := P.real {x | (S,x)∈rem}
  let band (S : Finset (Fin n)) := P.real {x | (S,x)∈strip}
  have point (S : Finset (Fin n)) : row S≤mid S+short+(far+err S+near+band S) := by
    have physical := original_terminal_sign_with_rank_prices (k:=k) (kH:=kH) (F:=F) (e:=e)
      r H positive S delay delay0 ord scan walk np dp p1 qp qc q1 lp Bp lg high deriv Xn An Un Tn
      target cp cn big deg size second third room apart center stat gn tn sn slope mass curve budget count cap sc cub fc delta anchor
    exact physical
  rw [independent_section_probability σ P (yes ∆ signed),independent_section_probability σ law middle,
    independent_section_probability σ P rem,independent_section_probability σ P strip]
  change (∫ S,row S ∂σ)≤(∫ S,mid S ∂σ)+short+(far+(∫ S,err S ∂σ)+near+(∫ S,band S ∂σ))
  have b := integral_mono (μ:=σ) Integrable.of_finite Integrable.of_finite point
  change (∫ S,row S ∂σ)≤∫ S,mid S+short+(far+err S+near+band S) ∂σ at b
  simpa only [integral_add Integrable.of_finite Integrable.of_finite,integral_const,measureReal_univ_eq_one,one_smul] using b
end GTAll.Service
