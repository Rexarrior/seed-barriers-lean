import GTAll.QuenchedSeedTapeEventTransfer
import GTAll.QuenchedFullTapeReferenceEvent
namespace GTAll.Service
open Finset Set Real MeasureTheory GTAll.ERCenter GTAll.Quenched GTAll.Marks GTAll.Path GTAll.Revealment GTAll.Clocks
open Classical
open scoped symmDiff
attribute [local instance 2000] minimumFinEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
attribute [local irreducible] earlyGraphSupremum graphFromObservation closure ordinaryMass expectedMass earlyGraphWord
set_option maxHeartbeats 2000000

/-- Probability of disagreement on one and the same original
trial, with the normalized signed coordinate and the full completed word. -/
noncomputable def fullTapeTerminalDisagreement {n : ℕ} [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent] (k : Fin (n+1))
    (delay : Finset (Fin n) → Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ)
    (p : ℝ) (p1 : p≤1) (α : ℝ) (cut : ℝ) (target : ℕ) : ℝ :=
  let I := randomEdges (univ.filter (fun v => 2≤r v))
  let U := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥I ⊕ U => coin p p1)
  let M (S : Finset (Fin n)) := graphModel r H S (delay S) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let seen S := (initial (graphInitial r H S (labelOrder ord)) (∅ : Finset H.ConnectedComponent)).seen
  let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
  let hit : Set (Finset (Fin n) × Bits (↥I⊕U)) := {z | target≤(closure (graphFromObservation r H (fun i => z.2 (.inl i))) r z.1).card}
  let sign : Set (Finset (Fin n) × Bits (↥I⊕U)) := {z | -cut<α*((ordinaryMass (fun u => (members (M z.1) u).card) (seen z.1) f
      (wordColumns (M z.1) (earlyGraphWord r H z.1 (delay z.1) ord scan walk f z.2)) h:ℝ)
      -expectedMass (M z.1) (seen z.1) p h)}
  (σ.prod P).real (hit ∆ sign)

/-- Joint terminal-indicator analogue of the original frozen cut estimate. -/
theorem original_full_tape_terminal_disagreement {n k : ℕ} (hk : k≤n) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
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
    let residual S x := earlyGraphSupremum r H S delay ord scan walk f k p x
    RetainedCenter L a s γ t T kH F → a*retainedMass s (γ*kH) t F*(s-t*F)=1 →
    0≤γ → 0≤t → 0≤s → m≤s-t*T → 0≤retainedMass s (γ*kH) t F →
    t*retainedMass s (γ*kH) t F≤m^2/2 → |(k:ℝ)-kH|≤X*w →
    qmin*d^2/(2*n)≤a → a≤d^2/n → s≤U*d → (∑ i,(z i:ℝ)^3)≤T₃*n*d^2 →
    F∈Icc 0 T → 1≤Δ → |α F|≤A/d →
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
    let middle : Set (Finset (Fin n) × (↥cells → Bool)) := {y | ⌊cutoff*n/d^3⌋₊<actual y.1 y.2 ∧ actual y.1 y.2<target}
    let rem : Set (Finset (Fin n) × (↥cells ⊕ I → Bool)) := {y | e<residual y.1 y.2}
    let cut := ((k:ℝ)-kH)/w
    let width := (e+D+w/sqrt ℓ+a*s^2/2)/w
    let test := fullTapeReferenceEvent r H ⟨k,Nat.lt_succ_of_le hk⟩ (fun _ => delay) ord scan walk f ⌊F⌋₊ p p1.le (α F/w)
    let short := (32*B/c^3)*d^5/n
    let far := 16*(A+U*B)^2*B*T₃/(qmin*sqrt qmin*lo^2*B^2*d/(16*ℓ^4))^2
    let near := (128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T₃/ℓ
    fullTapeTerminalDisagreement r H ⟨k,Nat.lt_succ_of_le hk⟩ (fun _ => delay) ord scan walk f ⌊F⌋₊ p p1.le (α F/w) cut target≤(σ.prod law).real middle+short+
      (far+(σ.prod P).real rem+near+test {u | |cut+u|≤width}) := by
  intro p T f Δ w M z L a s γ t α D cells I P law actual residual center stat gn tn sn slope mass curve budget
    count cap sc cub fc delta anchor σ middle rem cut width test short far near
  let order (S : Finset (Fin n)) := graphInitial r H S (labelOrder ord)
  let seen S := (initial (order S) (∅ : Finset H.ConnectedComponent)).seen
  let word S x := earlyGraphWord r H S delay ord scan walk f x
  let ref S x := α F*((ordinaryMass z (seen S) f (wordColumns (M S) (word S x)) ⌊F⌋₊:ℝ)-expectedMass (M S) (seen S) p ⌊F⌋₊)
  let signed : Set (Finset (Fin n) × (↥cells ⊕ I → Bool)) := {y | 0<(k:ℝ)-kH+ref y.1 y.2}
  let strip : Set (Finset (Fin n) × (↥cells ⊕ I → Bool)) := {y | |(k:ℝ)-kH+ref y.1 y.2|≤e+D+w/sqrt ℓ+a*s^2/2}
  letI : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  have wp : 0<w := Real.sqrt_pos.mpr (div_pos np (mul_pos (qp.trans_le qc) (pow_pos dp 3)))
  let W (y : Finset (Fin n) × (↥cells ⊕ I → Bool)) := (α F/w)*
    ((ordinaryMass z (seen y.1) f (wordColumns (M y.1) (word y.1 y.2)) ⌊F⌋₊:ℝ)-expectedMass (M y.1) (seen y.1) p ⌊F⌋₊)
  have val (y) : W y=ref y.1 y.2/w := by dsimp only [W,ref]; ring
  let yes := {z : Finset (Fin n) × Bits (↥cells⊕I) | target≤actual z.1 (fun i => z.2 (.inl i))}
  have signLaw : fullTapeTerminalDisagreement r H ⟨k,Nat.lt_succ_of_le hk⟩ (fun _ => delay) ord scan walk f ⌊F⌋₊ p p1.le (α F/w) cut target=(σ.prod P).real (yes ∆ signed) := by
    apply congrArg ((σ.prod P).real)
    apply congrArg (fun s => yes ∆ s)
    ext y
    change -cut<W y ↔ 0<(k:ℝ)-kH+ref y.1 y.2
    rw [val,show -cut= -((k:ℝ)-kH)/w by dsimp [cut]; ring,div_lt_div_iff_of_pos_right wp]
    constructor <;> intro h <;> linarith
  have stripLaw : test {u | |cut+u|≤width}=(σ.prod P).real strip := by
    apply congrArg ((σ.prod P).real)
    ext y
    change |cut+W y|≤width ↔ |(k:ℝ)-kH+ref y.1 y.2|≤e+D+w/sqrt ℓ+a*s^2/2
    rw [val]
    dsimp only [cut,width]
    rw [←add_div,abs_div,abs_of_pos wp,div_le_div_iff_of_pos_right wp]
  rw [signLaw,stripLaw]
  have pay := exact_seed_terminal_sign_three_prices (kH:=kH) (F:=F) (e:=e) hk r H positive delay delay0 ord scan walk
    np dp p1 qp qc q1 lp Bp lg high deriv Xn An Un Tn target cp cn big deg size second third room apart
    center stat gn tn sn slope mass curve budget count cap sc cub fc delta anchor
  exact pay
end GTAll.Service
