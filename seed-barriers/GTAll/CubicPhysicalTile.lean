import GTAll.CubicClockScale
import GTAll.PhysicalTile

namespace GTAll.CubicPassage
open MeasureTheory GTAll.ClockMargins GTAll.Clocks
set_option autoImplicit false

/-- Actual stopped queue on a cubic early or middle tile. Take x=1 with K=T
    on the early tile, and x=d²s with K=2 on a doubling tile starting at s. -/
theorem cubic_physical_tile {K ρ U B C H : ℝ} (kp : 0<K) (rp : 0<ρ) (up : 0≤U) (bp : 0≤B) (cp : 0≤C) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ (n k : ℕ) [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (a : ℕ) (ha : a≤Fintype.card (Fin n))
    {d x l r : ℝ},1≤d → (endCount k:ℝ)=n*d → 1≤x → 0≤l → l≤r → r≤H →
    hitProb r≤K*x/d^2 → r≤U*hitProb r → (∀ i,(deg i:ℝ)≤2*d) → (∀ i,(ν i).real {1}≤C/d) →
    (∀ i,∀ᵐ j ∂ν i,0<j) → 0<a → (a:ℝ)≤B*n/d^3 →
    let e := ρ*n*x^3/d^2
    1≤e → (inputLaw deg ν a ha).real (deviation idx ν a l r e)≤A*(1+d^2)*Real.exp (-c*(n/d^4)) := by
  let v := (8*C+2)*(K/ρ^2)+8*(K^2/ρ^2)
  let g := 2+16*U*K/ρ
  have vp : 0≤v := by dsimp [v]; positivity
  have gp : 0≤g := by dsimp [g]; positivity
  obtain ⟨A,c,Ap,cpos,cost⟩ := exponent_cost v (2/ρ) (8*B/ρ^2) (U*K/ρ^2) g H vp (by positivity) (by positivity) (by positivity) gp
  refine ⟨A,c,Ap,cpos,?_⟩
  intro n k _ _ _ _ deg ν _ idx a ha d x l r d1 mean x1 l0 lr rH zr ru cap atoms pos apos seeds
  dsimp only
  intro size
  let e := ρ*n*x^3/d^2
  have hn : 0<n := Fintype.card_fin n ▸ Fintype.card_pos
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have dp : 0<d := by linarith
  have mp : 0<(endCount k:ℝ) := mean.symm ▸ mul_pos np dp
  have z0 := (clock_time_hit (l0.trans lr)).1.1
  have t := cubic_clock_table np d1 x1 rp kp up bp z0 zr ru l0 lr a seeds
  let Z := e^2*d^4/n
  change _≤K/ρ^2*Z ∧ _≤K^2/ρ^2*Z ∧ _≤2/ρ*Z ∧ _≤8*B/ρ^2*Z ∧ _≤U*K/ρ^2*Z ∧ _ at t
  have var := vertex_budget deg ν d1 cp z0 cap atoms
  rw [Fintype.card_fin] at var
  have bound : varianceBudget deg ν (2*d) (hitProb r)≤v*Z := by
    apply var.trans
    dsimp [v]
    linear_combination (8*C+2)*t.1 + 8*t.2.1
  have grid := t.2.2.2.2.2
  have grid' : _≤g*(1+d^2) := grid.trans (by dsimp [g]; nlinarith only [sq_nonneg d,show 0≤16*U*K/ρ by positivity])
  have norm : e^2*d^5/((n:ℝ)*d)=Z := by dsimp [Z]; field_simp; ring
  have exponent : (n:ℝ)*d/d^5=n/d^4 := by field_simp; ring
  have small := cost (n:=(n:ℝ)*d) (d:=d) (e:=e) (k:=(a:ℝ)) (a=n) (zero_lt_one.trans_le size) mp (l0.trans lr) rH (mul_pos np dp) dp
    (by linarith : 1≤2*d) (variance_budget_nonneg (D:=2*d) deg ν z0) (by exact_mod_cast apos) (by positivity : 0≤((⌈4*(r-l)*(n*(2*d)^2)/e⌉₊+1:ℕ):ℝ))
  dsimp only at small
  rw [norm,exponent] at small
  have upper := queue_concentration deg ν k idx l0 lr (by positivity : 0<2*d) size cap pos apos ha
  change (inputLaw deg ν a ha).real (deviation idx ν a l r e)≤_ at upper
  simp only [Fintype.card_fin] at upper
  exact upper.trans (small bound t.2.2.1 t.2.2.2.1 (by simpa only [mean] using t.2.2.2.2.1) grid')
end GTAll.CubicPassage
