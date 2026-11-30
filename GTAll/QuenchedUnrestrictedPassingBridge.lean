import GTAll.QuenchedUnlimitedJointTail
import GTAll.QuenchedPaperBridgeStatement
import GTAll.QueueGraphFrozenObservable
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Energy GTAll.Revealment GTAll.Marks
open Classical
attribute [local instance 2000] printedBridgeFinEq
set_option maxHeartbeats 3600000

/-- A joint scalar bridge to the very unrestricted graph word used in the
terminal queue argument, with its own physical horizon. -/
noncomputable def paperUnrestrictedScalarBridge {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {i // r i=1})
    [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (d q c B J K₀ kH F G C c₇ c₈ : ℝ)
    (edge : d/n<1) : Prop :=
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S.val (labelOrder ord)
  let z (i : H.ConnectedComponent) := (members M i).card
  let S₂ := ∑ i,(z i:ℝ)^2
  let S₃ := ∑ i,(z i:ℝ)^3
  let M₂ := ((univ.filter (fun i => r i=2)).card:ℝ)
  let p := d/n
  let ρ (a h : ℝ) := retainedMass (1+p*S₂) (S₂/n*a) (p^2*S₃) h
  let ψ (i : ℕ) := kH*M.slow.card/n+M₂*p^2*(ρ kH i)^2/2-i
  let ℓ := log n
  let Δ := B*n/d^4/ℓ^2
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let cap := ⌊(1-4/ℓ^2)*min (ρ kH F) (c*n/(q*d^3))⌋₊
  let K := ⌈K₀*n/(q*d^4)⌉₊
  let N := withCaps M cap K
  let I := randomEdges M.slow
  let f := ⌊B*n/d^4⌋₊
  let U := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := (Measure.pi (fun _ : ↥I⊕U => coin p edge.le)).prod (clockProduct n)
  let s := initial order ∅
  let α := M₂*p^2*ρ k F
  let w := sqrt (n/(q*d^3))
  let η := C*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+C*exp (-c₈*n/(d^4*ℓ^2))
  let β := 1/ℓ^2+ℓ^2/d^2
  let b (x : Bits (↥I⊕U)) := liftFree I (fun i => x (.inl i))
  let A (ω : Fin n → ℝ) := through (withDelay N ω) τ
  let X (y : Bits (↥I⊕U) × (Fin n → ℝ)) := originalField (A y.2) order (b y.1) τ p α
  let Z (y : Bits (↥I⊕U) × (Fin n → ℝ)) := (α/w)*((ordinaryMass z s.seen f (wordColumns (withDelay M y.2)
      (earlyGraphWord r H S.val y.2 ord scan walk f y.1)) ⌊F⌋₊:ℝ)-expectedMass M s.seen p ⌊F⌋₊)
  ∀ v : ℝ,0<v → P.real {y | v≤|X y/w-Z y|}≤G*β/v^2+η


private theorem scaled_difference (X α z w : ℝ) : |X/w-α/w*z|=|(X-α*z)/w| := by
  congr 1
  ring

private theorem original_field_at_deadline {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    (N : Model V C) (order : List (C×V)) (b : Edges V) (t p a : ℝ) :
    originalField (through N t) order b t p a=originalField N order b t p a := rfl

attribute [local irreducible] originalField physicalWord ordinaryMass retainedMass liftFree coin

theorem assemble_unrestricted_scalar_bridge {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {i // r i=1})
    [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ kH F G C c₇ c₈ D : ℝ) (hp : 0<d/n) (edge : d/n<1)
    (paid : paperDeadlineConclusion r H S ord scan walk d q c B J K₀ kH F C c₇ c₈ edge) :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let z (i : H.ConnectedComponent) := (members M i).card
    let S₂ := ∑ i,(z i:ℝ)^2
    let S₃ := ∑ i,(z i:ℝ)^3
    let M₂ := ((univ.filter (fun i => r i=2)).card:ℝ)
    let p := d/n
    let ρ (a h : ℝ) := retainedMass (1+p*S₂) (S₂/n*a) (p^2*S₃) h
    let ℓ := log n
    let Δ := B*n/d^4/ℓ^2
    let a := ⌊F⌋₊
    let l := ⌊F-(J+1)*Δ⌋₊
    let u := ⌈F-(J-1)*Δ⌉₊
    let α := M₂*p^2*ρ k F
    let w := sqrt (n/(q*d^3))
    let β := 1/ℓ^2+ℓ^2/d^2
    (∀ i,(z i:ℝ)≤D) → (∀ i,(survivalFactor p (z i) a)⁻¹≤2) → l≤a → u≤a → a≤⌊B*n/d^4⌋₊ →
    (∀ t : ℝ,2*(t*α/w)^2*(32*p*((a-l:ℕ):ℝ)*S₃+(2*(a:ℝ)*p*D)^2*((a:ℝ)*p)*S₃)≤t^2*G*β) →
    paperUnrestrictedScalarBridge r H S ord scan walk d q c B J K₀ kH F G C c₇ c₈ edge := by
  intro M z S₂ S₃ M₂ p ρ ℓ Δ a l u α w β size inv la ua room bound
  let order := graphInitial r H S.val (labelOrder ord)
  let ψ (i : ℕ) := kH*M.slow.card/n+M₂*p^2*(ρ kH i)^2/2-i
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let cap := ⌊(1-4/ℓ^2)*min (ρ kH F) (c*n/(q*d^3))⌋₊
  let K := ⌈K₀*n/(q*d^4)⌉₊
  let N := withCaps M cap K
  let η := C*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+C*exp (-c₈*n/(d^4*ℓ^2))
  let I := randomEdges M.slow
  let μ := (cube (fun _ : ↥I => p) (fun _ => ⟨hp,edge⟩)).prod (clockProduct n)
  have geo : Geometry N := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [N,M,withCaps,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [N,M,graphModel,graphWalk,withCaps,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have pos (i : Fin n) (h : i∈N.slow) : 0<N.threshold i := (show 0<1 by decide).trans ((mem_filter.mp h).2 : 1<r i)
  have uni := graph_initial_nodup r H S.val _ (labelOrder_unique ord)
  have fix : ∀ x∈order,N.component x.2=some x.1 := by
    rintro ⟨c,i⟩ h
    exact ((graph_initial_mem r H S.val _ i c).mp h).2.1
  have scanAll (i : Fin n) : i∈N.scan := labelOrder_covers scan i
  have del := deadline_pays_stopped_strip N geo order uni fix (fun i (ω : Fin n → ℝ) => ω i)
    (fun i => measurable_pi_apply i) τ η l u a ua μ paid
  have rank : l+(a-l)=a := Nat.add_sub_of_le la
  have inv' (i) : (survivalFactor p (z i) (l+(a-l)))⁻¹≤2 := rank.symm ▸ inv i
  let f := ⌊B*n/d^4⌋₊
  have room' : l+(a-l)≤f := rank.trans_le room
  unfold paperUnrestrictedScalarBridge
  dsimp only
  intro v vp
  have price := original_unrestricted_joint_scalar_tail N geo pos order uni fix scanAll (fun i (ω : Fin n → ℝ) => ω i)
    (fun i => measurable_pi_apply i) (clockProduct n) τ f l (a-l) room' hp edge size inv' w α v vp
  dsimp only at price
  have uncaps : {withCaps N (Fintype.card (Fin n)) (Fintype.card (Fin n)+1) with deadline:=none}=M := by
    simp only [Fintype.card_fin,N,M,withCaps,graphModel]
  rw [uncaps] at price
  rw [rank] at price
  have scalar := bound 1
  simp only [one_mul,one_pow] at scalar
  let bad := {y : Bits ↥I × (Fin n → ℝ) | let h := (N.slow∩labels (fullHistory (withDelay N y.2) order (liftFree I y.1) τ)).card
    h<l ∨ a<h}
  have gate : μ.real bad≤η := (measureReal_mono (fun _ h => Or.inr h)).trans del
  simp only [scaled_difference,original_field_at_deadline]
  dsimp only [earlyGraphWord]
  exact price.trans (add_le_add (div_le_div_of_nonneg_right scalar (sq_nonneg v)) gate)
end GTAll.Service
