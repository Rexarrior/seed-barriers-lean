import GTAll.ClockReferenceSizes
import GTAll.TileUnion

namespace GTAll.ClockMargins
open Finset Filter MeasureTheory GTAll.Clocks GTAll.ClockQueue
set_option autoImplicit false

/-- The two reference stopping events in the original physical process obey the
    same error expression. The signed deterministic margins are on the actual
    mean profile. The crossing is tested only at the indicated reference size. -/
theorem physical_passage (L ε β ρ B C : ℝ) (lp : 0<L) (bp : 0<β) (b1 : β<1)
    (rp : 0<ρ) (Bp : 0<B) (Cp : 0≤C) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ᶠ d : ℝ in atTop,
    ∀ (n k : ℕ) [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (a : ℕ) (ha : a≤Fintype.card (Fin n)),
    d^5≤n → (endCount k:ℝ)=n*d → (∀ i,0<deg i) → (∀ i,(deg i:ℝ)≤2*d) →
    (∀ i,(ν i).real {1}≤C/d) → (∀ i,∀ᵐ j ∂ν i,0<j) → 0<a → (a:ℝ)≤B*n/d^4 →
    L/d^3≤ε/d → ε/d≤β →
    let P := inputLaw deg ν a ha
    let D := testDrift (k:=k) deg ν a
    let p := A*(1+d^2)*(1+Real.log d)*Real.exp (-c*(n/d^5))
    (∀ t∈Set.Icc 0 (clockTime (L/d^3)),D t≤ -8*(ρ*n/d^3) → P.real {x | t≤stopped idx x}≤p) ∧
    ((∀ u,0≤u → hitProb u≤L/d^3 → 8*(ρ*n/d^3)≤D u) →
      (∀ u s,0≤u → L/d^3≤hitProb u → hitProb u≤ε/d → 0≤s → s≤hitProb u → 8*(ρ*n*d^3*s^2)≤D u) →
      (∀ u,0≤u → ε/d≤hitProb u → hitProb u≤β → 8*(ρ*n*d)≤D u) →
      P.real {x | stopped idx x≤clockTime β}≤p) := by
  obtain ⟨A,c,Ap,cp,tile⟩ := physical_tile L β ρ B C lp bp b1 rp Bp Cp
  let H := 1+|Real.log (β/L)|/Real.log 2+3/Real.log 2
  have lg : 0<Real.log 2 := Real.log_pos (by norm_num)
  have Hp : 0<H := by dsimp [H]; positivity
  refine ⟨(H+2)*A,c,by positivity,cp,?_⟩
  filter_upwards [large_budgets ρ L rp lp,eventually_ge_atTop (1:ℝ)] with d enough d1
  intro n k _ _ _ _ deg ν _ idx a ha pop mass pos cap atom thres ap seed xb bb
  have dp : 0<d := by linarith
  have np := (pow_pos dp 5).trans_le pop
  let P := inputLaw deg ν a ha
  let D := testDrift (k:=k) deg ν a
  let τ := stopped idx
  let q := sampleQueue idx
  let cost := A*(1+d^2)*Real.exp (-c*(n/d^5))
  have c0 : 0≤cost := by dsimp [cost]; positivity
  have log0 := Real.log_nonneg d1
  have sign := sample_signs deg idx ν a ha ap pos
  have tileCost (w : Window) (h : Tile w.zone L β n d w.base w.left w.right) :
      P.real (windowFail q D τ ρ n d w)≤cost := by
    apply tile n k deg ν idx a ha w.zone d1 mass cap atom thres ap seed h
    rcases w with ⟨z,s,l,r⟩; cases z with
    | early => exact (enough n pop).1
    | middle => exact (enough n pop).2.1 _ h.shape.1
    | late => exact (enough n pop).2.2
  let J := ⌊Real.log (β/(L/d^3))/Real.log 2⌋₊+1
  have count : ((J+2:ℕ):ℝ)≤(H+2)*(1+Real.log d) := by
    have cnt := dyadic_log_cost lp d1 bp (xb.trans bb)
    change (J:ℝ)≤H*(1+Real.log d) at cnt
    push_cast; nlinarith only [cnt,log0]
  have full := mul_le_mul_of_nonneg_right count c0
  have capEq : (H+2)*(1+Real.log d)*cost=((H+2)*A)*(1+d^2)*(1+Real.log d)*Real.exp (-c*(n/d^5)) := by dsimp [cost]; ring
  rw [capEq] at full
  constructor
  · intro t ht drift
    have ep := (div_pos_iff_of_pos_right dp).mp ((div_pos lp (pow_pos dp 3)).trans_le xb)
    have u := lower_single P q D τ (enough n pop).1 ht (sign.mono (fun _ z => z.2)) drift
      (tileCost _ (window_tile (n:=n) lp dp ep xb bb b1).1)
    exact u.trans ((le_mul_of_one_le_left c0 (by exact_mod_cast (show 1≤J+2 by omega))).trans full)
  · intro early middle late
    exact (upper_union P q D τ lp dp rp np b1 xb bb (sign.mono (fun _ z => ⟨z.1.le,z.2.2⟩))
      early middle late tileCost).trans full
end GTAll.ClockMargins
