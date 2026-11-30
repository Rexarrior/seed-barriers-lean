import GTAll.SeedAvoidance

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks
open Classical
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
local instance seedContactsFinsetSpace : MeasurableSpace (Finset V) := ⊤
local instance seedContactsFinsetDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

def seedHit (A : Finset V) : Set (Finset V) := {S | ¬Disjoint S A}

theorem disjoint_seed_hits (k : ℕ) (hk : k≤Fintype.card V) (A B : Finset V) (off : Disjoint A B) :
    let μ := seeds k hk
    μ.real (seedHit A ∩ seedHit B) ≤ μ.real (seedHit A)*μ.real (seedHit B) := by
  let μ := seeds k hk
  let a := {S : Finset V | Disjoint S A}
  let b := {S : Finset V | Disjoint S B}
  have same : seedHit A ∩ seedHit B=(a∪b)ᶜ := by ext S; simp [seedHit,a,b]
  have h := measureReal_union_add_inter (μ:=μ) (s:=a) (t:=b) MeasurableSet.of_discrete
  have corr := disjoint_seed_misses k hk A B off
  change μ.real (a∩b)≤μ.real a*μ.real b at corr
  change μ.real (seedHit A ∩ seedHit B)≤μ.real aᶜ*μ.real bᶜ
  rw [same,measureReal_compl MeasurableSet.of_discrete,measureReal_compl MeasurableSet.of_discrete,
    measureReal_compl MeasurableSet.of_discrete]
  rw [measureReal_univ_eq_one]
  nlinarith only [h,corr]

theorem seed_hit_union (k : ℕ) (hk : k≤Fintype.card V) (A : Finset V) :
    (seeds k hk).real (seedHit A) ≤ (k/(Fintype.card V:ℝ))*A.card := by
  let μ := seeds k hk
  have cover : seedHit A = ⋃ v∈A,{S : Finset V | v∈S} := by
    ext S; simp [seedHit,Finset.disjoint_left]; tauto
  rw [cover]
  apply (measureReal_biUnion_finset_le A _).trans_eq
  simp [uniform_seed_marginal,mul_comm]

noncomputable def seedContribution (A : Finset V) (S : Finset V) : ℝ :=
  if S∈seedHit A then A.card else 0

omit [DecidableEq V] in
private theorem seed_row_int (k : ℕ) (hk : k≤Fintype.card V) (A : Finset V) :
    (∫ S,seedContribution A S ∂seeds k hk) = (A.card:ℝ)*(seeds k hk).real (seedHit A) := by
  rw [show seedContribution A = (seedHit A).indicator (fun _ => (A.card:ℝ)) by rfl,
    integral_indicator MeasurableSet.of_discrete,setIntegral_const]; simp [mul_comm]

omit [DecidableEq V] in
private theorem seed_cross (k : ℕ) (hk : k≤Fintype.card V) (A B : Finset V) :
    (∫ S,seedContribution A S*seedContribution B S ∂seeds k hk)=
      (A.card:ℝ)*B.card*(seeds k hk).real (seedHit A∩seedHit B) := by
  have eq : (fun S => seedContribution A S*seedContribution B S)=
      (seedHit A∩seedHit B).indicator (fun _ => (A.card:ℝ)*B.card) := by
    funext S; by_cases a : S∈seedHit A <;> by_cases b : S∈seedHit B <;> simp [seedContribution,a,b,Set.indicator_apply]
  rw [eq,integral_indicator MeasurableSet.of_discrete,setIntegral_const]; simp [mul_comm]

/-- Variance of the total mass of the actually seeded ordinary components
    for fixed-size sampling without replacement. -/
theorem seeded_mass_variance (k : ℕ) (hk : k≤Fintype.card V) (A : C → Finset V)
    (separate : ∀ c d,c≠d → Disjoint (A c) (A d)) :
    let μ := seeds k hk
    variance (fun S => ∑ c,seedContribution (A c) S) μ ≤ (k/(Fintype.card V:ℝ))*∑ c : C,((A c).card:ℝ)^3 := by
  let μ := seeds k hk
  let γ : ℝ := k/(Fintype.card V:ℝ)
  let f (c : C) := seedContribution (A c)
  let m (c : C) := ∫ S,f c S ∂μ
  let cov (c d : C) := (∫ S,f c S*f d S ∂μ)-m c*m d
  have lb (c : C) (d : C) (ne : c≠d) : cov c d≤0 := by
    dsimp only [cov,m,f,μ]
    rw [seed_cross,seed_row_int,seed_row_int]
    have h := mul_le_mul_of_nonneg_left (disjoint_seed_hits k hk _ _ (separate c d ne))
      (show 0≤((A c).card:ℝ)*(A d).card by positivity)
    nlinarith only [h]
  have diag (c : C) : cov c c ≤ γ*((A c).card:ℝ)^3 := by
    have piece := mul_le_mul_of_nonneg_left (seed_hit_union k hk (A c)) (sq_nonneg ((A c).card:ℝ))
    dsimp only [cov,f,μ]
    rw [seed_cross,Set.inter_self]
    exact (sub_le_self _ (mul_self_nonneg _)).trans (by dsimp only [γ,μ]; nlinarith only [piece])
  have expand : variance (fun S => ∑ c,f c S) μ = ∑ c,∑ d,cov c d := by
    have expandSquare (g : C → ℝ) : (∑ c,g c)^2=∑ c,∑ d,g c*g d := by
      rw [pow_two,sum_mul]; simp only [mul_sum]
    rw [variance_def' (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable |>.mpr Integrable.of_finite)]
    change (∫ S,(∑ c,f c S)^2 ∂μ)-(∫ S,∑ c,f c S ∂μ)^2=_
    simp_rw [expandSquare]
    simp only [integral_finset_sum _ (fun _ _ => Integrable.of_finite),expandSquare,cov,m,sum_sub_distrib]
  change variance (fun S => ∑ c,f c S) μ ≤ γ*∑ c : C,((A c).card:ℝ)^3
  rw [expand,mul_sum]
  apply sum_le_sum; intro c _
  apply le_trans _ (diag c)
  calc ∑ d,cov c d ≤ ∑ d : C,if d=c then cov c c else 0 := by
            apply sum_le_sum; intro d _; by_cases eq : d=c
            · simp [eq]
            · simpa [eq] using lb c d (Ne.symm eq)
       _ = cov c c := by simp

end GTAll.Quenched
