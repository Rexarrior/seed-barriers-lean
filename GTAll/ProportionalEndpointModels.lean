import GTAll.ProportionalEndpointTail
namespace GTAll.Endpoints
open Finset Real Filter Topology MeasureTheory GTAll.Marks

/-- Equation (fm-proportional) for the ER floor and for every prescribed
degree list in the square-root band. The onset is chosen before the
number of vertices, each threshold law, and every degree realization. -/
theorem proportional_endpoint_both_models {ρ β : ℝ} (rp : 0<ρ) (gap : ρ<β) (C : ℝ) :
    ∀ᶠ d : ℝ in atTop,∀ (n : ℕ),0<n →
    ∀ (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] (μ : Measure Bool) [IsProbabilityMeasure μ],
    let bound := (∑ i,(ν i).real {r | ρ*d<(r:ℝ)})/n+exp (-((β-ρ)^2*d/(16*β)))
    let miss (k : Fin n → ℕ) := (∑ i,((ν i).prod (binomLaw (Fin (k i)) μ)).real {z | z.2<z.1})/n
    (μ.real {true}=d/n → miss (fun _ => ⌊β*n⌋₊)≤bound) ∧
    (μ.real {true}=β → ∀ k : Fin n → ℕ,(∀ i,|(k i:ℝ)-d|≤C*sqrt d) → miss k≤bound) := by
  let a := (β-ρ)/4
  let b := (β-ρ)^2/(16*β)
  have bp := rp.trans gap
  have positive : 0<β-ρ := sub_pos.mpr gap
  have ap : 0<a := div_pos positive (by norm_num)
  have bpos : 0<b := div_pos (sq_pos_of_pos positive) (by positivity)
  have sqr : Tendsto sqrt atTop atTop := by
    change Tendsto (fun x : ℝ => sqrt x) atTop atTop
    simpa only [sqrt_eq_rpow] using (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2))
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/a),eventually_ge_atTop (log 2/b),
    sqr.eventually_ge_atTop (β*|C|/a)] with d dp room large root
  intro n np ν _ μ _ bound miss
  have nn : 0<(n:ℝ) := by exact_mod_cast np
  have scale : log 2≤b*d := by simpa only [mul_comm] using (div_le_iff₀ bpos).mp large
  have sep : 1≤a*d := by simpa only [mul_comm] using (div_le_iff₀ ap).mp room
  have coeff : β*|C|≤a*sqrt d := by simpa only [mul_comm] using (div_le_iff₀ ap).mp root
  constructor
  · intro rate
    apply proportional_average rp gap dp np _ ν (fun _ => μ) _ _ scale
    · intro i
      have lo := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (β*n)).le (show 0≤μ.real {true} from measureReal_nonneg)
      have unit : (n:ℝ)*μ.real {true}=d := by rw [rate]; field_simp [nn.ne']
      rw [mul_assoc,unit,add_mul,one_mul] at lo
      dsimp only [a] at sep
      linarith only [sep,lo,show μ.real {true}≤1 from measureReal_le_one]
    · intro i
      have hi := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg bp.le nn.le))
        (show 0≤μ.real {true} from measureReal_nonneg)
      have eq : β*n*(μ.real {true})=β*d := by rw [rate]; field_simp [nn.ne']; ring
      rw [eq] at hi
      linarith only [hi,mul_nonneg bp.le dp.le]
  · intro rate k band
    have bandPrice : β*(C*sqrt d)≤a*d := calc
      _ ≤ (β*|C|)*sqrt d := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg _)) bp.le
      _ ≤ (a*sqrt d)*sqrt d := mul_le_mul_of_nonneg_right coeff (sqrt_nonneg _)
      _ = _ := by rw [mul_assoc,Real.mul_self_sqrt dp.le]
    apply proportional_average rp gap dp np k ν (fun _ => μ) _ _ scale
    · intro i
      rw [rate]
      have h := mul_le_mul_of_nonneg_left (abs_le.mp (band i)).1 bp.le
      dsimp only [a] at bandPrice
      nlinarith only [h,bandPrice]
    · intro i
      rw [rate]
      have h := mul_le_mul_of_nonneg_left (abs_le.mp (band i)).2 bp.le
      have ad : a*d≤β*d := mul_le_mul_of_nonneg_right (by dsimp [a]; linarith only [rp,bp]) dp.le
      nlinarith only [h,bandPrice,ad]
end GTAll.Endpoints
