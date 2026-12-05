import GTAll.QuenchedPaperBridgeStatement
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Energy GTAll.Revealment GTAll.Marks
open Classical
local instance (priority := 2000) bridgeAssemblyFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1000000

/-- At an exact passing seed set, assemble the physical clock-strip theorem
and the independently bounded numerical factors for both field comparisons. -/
theorem assemble_passing_bridge {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {i // r i=1})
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
    let K := ⌈K₀*n/(q*d^4)⌉₊
    let α := M₂*p^2*ρ k F
    let w := sqrt (n/(q*d^3))
    let β := 1/ℓ^2+ℓ^2/d^2
    (∀ i,(z i:ℝ)≤D) → (∀ i,(survivalFactor p (z i) a)⁻¹≤2) → l≤a → u≤a → a≤K →
    (∀ t : ℝ,2*(t*α/w)^2*(32*p*((a-l:ℕ):ℝ)*S₃+(2*(a:ℝ)*p*D)^2*((a:ℝ)*p)*S₃)≤t^2*G*β) →
    paperPassingBridge r H S ord scan walk d q c B J K₀ kH F G C c₇ c₈ edge := by
  intro M z S₂ S₃ M₂ p ρ ℓ Δ a l u K α w β size inv la ua ak bound
  let order := graphInitial r H S.val (labelOrder ord)
  let ψ (i : ℕ) := kH*M.slow.card/n+M₂*p^2*(ρ kH i)^2/2-i
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let cap := ⌊(1-4/ℓ^2)*min (ρ kH F) (c*n/(q*d^3))⌋₊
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
  have room : l+(a-l)≤N.serviceCap := rank.trans_le ak
  constructor
  · intro t
    have price := original_joint_bridge_price N geo pos order uni fix scanAll (fun i (ω : Fin n → ℝ) => ω i)
      (fun i => measurable_pi_apply i) (clockProduct n) τ l (a-l) room hp edge size inv' t w α
    dsimp only at price
    rw [rank] at price
    exact price.trans (add_le_add (bound t) (mul_le_mul_of_nonneg_left del (by norm_num)))
  · intro v vp
    have cost := original_joint_scalar_tail N geo pos order uni fix scanAll (fun i (ω : Fin n → ℝ) => ω i)
      (fun i => measurable_pi_apply i) (clockProduct n) τ l (a-l) room hp edge size inv' w α v vp
    dsimp only at cost
    rw [rank] at cost
    have scalar := bound 1
    simp only [one_mul,one_pow] at scalar
    exact cost.trans (add_le_add (div_le_div_of_nonneg_right scalar (sq_nonneg v)) del)
end GTAll.Service
