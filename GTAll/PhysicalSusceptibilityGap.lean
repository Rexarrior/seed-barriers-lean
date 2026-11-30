import GTAll.RootCollisionBalance
import GTAll.FiniteSusceptibilityBalance

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private theorem physical_push_integral (u : V) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (f : (Cell n V → Bool) → ℝ) :
    (∫ b,f (latent {u} (fun _ => 1) b) ∂Measure.pi (fun _ : Address n V => μ))=
      ∫ x,f x ∂Measure.pi (fun _ : Cell n V => μ) := by
  have law := latent_product (n:=n) ({u} : Finset V) (fun _ => 1) μ
  rw [←law,integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable f).aestronglyMeasurable]

private theorem collision_payment (u : V) (a : Cell n V) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let P := Measure.pi (fun _ : Cell n V => μ)
    (∫ x,rootCollision u x a ∂P)=μ.real {true}*(∫ x,rootOpportunity u x a ∂P) := by
  let P := Measure.pi (fun _ : Cell n V => μ)
  let W (x : Cell n V → Bool) := rootOpportunity u x a
  let g (b : Bool) : ℝ := if b=true then 1 else 0
  have past (x y) (h : ∀ c,c≠a → x c=y c) : W x=W y := by
    have eq := root_past u a.1.val x y (fun c lt => h _ (fun e => (Nat.lt_irrefl _) (e ▸ lt)))
    simp only [W,rootOpportunity,eq.1 a.1.val le_rfl,eq.2]
  have id (x) : rootCollision u x a=W x*g (x a) := by
    by_cases live : rootLive u x a.1.val <;> by_cases inside : a.2∈rootActive u x a.1.val <;> cases b : x a <;>
      simp [rootCollision,W,rootOpportunity,g,b,live,inside]
  have mean : (∫ b,g b ∂μ)=μ.real {true} := by
    have eq : g=({true} : Set Bool).indicator (fun _ => (1:ℝ)) := by funext b; cases b <;> simp [g,Set.indicator_apply]
    rw [eq,integral_indicator (measurableSet_singleton _),setIntegral_const]; simp
  change (∫ x,rootCollision u x a ∂P)=_
  simp_rw [id]
  exact (independent_free_bit μ a W g past).trans (by rw [mean,mul_comm])

/-- Two-sided finite susceptibility estimate and second root moment on
    the actual graph with every threshold one, every subcritical mp and
    all Bernoulli probabilities (including zero). -/
theorem physical_susceptibility_gap (u : V) (room : Fintype.card V≤n)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (subcrit : Fintype.card V*μ.real {true}<1) :
    let P := Measure.pi (fun _ : Address n V => μ)
    let p := μ.real {true}
    let δ := 1-Fintype.card V*p
    let T (b : Address n V → Bool) : ℝ := (closure (graph b) (fun _ => 1) {u}).card
    0≤1/δ-(∫ b,T b ∂P) ∧ 1/δ-(∫ b,T b ∂P)≤2*p/δ^4 ∧ (∫ b,(T b)^2 ∂P)≤2/δ^3 := by
  let P := Measure.pi (fun _ : Address n V => μ)
  let Q := Measure.pi (fun _ : Cell n V => μ)
  let x := latent (n:=n) {u} (fun _ => 1)
  let p := μ.real {true}
  let m : ℝ := Fintype.card V
  let T (b : Address n V → Bool) : ℝ := (closure (graph b) (fun _ => 1) {u}).card
  let Z (y : Cell n V → Bool) := ∑ a,rootInnovation u p a y
  let U (y : Cell n V → Bool) := ∑ a : Cell n V,rootCollision u y a
  let opp (y : Cell n V → Bool) := ∑ a : Cell n V,rootOpportunity u y a
  let pay (y : Cell n V → Bool) := ∑ a : Cell n V,rootGate u a y
  have push (f : (Cell n V → Bool) → ℝ) : (∫ b,f (x b) ∂P)=∫ y,f y ∂Q := physical_push_integral u μ f
  have budgets (b) : pay (x b)=m*T b ∧ opp (x b)≤(T b)^2 := physical_root_budget u room b
  have iso := stopped_tape_moments (n:=n) u μ
  have free : (∫ b,Z (x b) ∂P)=0 := (push Z).trans iso.1
  have epay : (∫ y,pay y ∂Q)=m*(∫ b,T b ∂P) := by
    rw [←push pay,←integral_const_mul]
    exact integral_congr_ae (.of_forall (fun b => (budgets b).1))
  have square : (∫ b,(Z (x b))^2 ∂P)=m*p*(1-p)*(∫ b,T b ∂P) := by
    exact (push (fun y => (Z y)^2)).trans (iso.2.trans (by change (∫ y,pay y ∂Q)*_=_
                                                           rw [epay]; ring))
  have cost : (∫ b,U (x b) ∂P)≤p*(∫ b,(T b)^2 ∂P) := by
    have eq : (∫ y,U y ∂Q)=p*(∫ y,opp y ∂Q) := by
      dsimp only [U,opp]
      simp only [integral_finset_sum _ (fun _ _ => Integrable.of_finite),mul_sum]
      exact sum_congr rfl (fun a _ => collision_payment u a μ)
    rw [push U,eq,←push opp]
    exact mul_le_mul_of_nonneg_left (integral_mono Integrable.of_finite Integrable.of_finite
      (fun b => (budgets b).2)) measureReal_nonneg
  exact finite_susceptibility_balance P T (fun b => Z (x b)) (fun b => U (x b))
    (Nat.cast_nonneg _) measureReal_nonneg measureReal_le_one subcrit
    (fun b => Nat.cast_nonneg _) (fun b => sum_nonneg (fun a _ => by dsimp [rootCollision]; split <;> norm_num))
    (fun b => physical_root_collision_identity u room b p) free square cost

end GTAll.Quenched
