import GTAll.FirstHitCellMoments
namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Set Finset Real Filter Topology
open Classical

def calendarShiftFiltration {Ω : Type*} [m : MeasurableSpace Ω] (f : Filtration NNReal m) (s : NNReal) : Filtration NNReal m where
  seq u := f (s+u)
  mono' _ _ h := f.mono (add_le_add_left h s)
  le' t := f.le (s+t)

theorem shifted_martingale_increment {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Filtration NNReal m) (Z : NNReal → Ω → ℝ) (mart : Martingale Z f P) (s : NNReal) :
    Martingale (fun u w => Z (s+u) w-Z s w) (calendarShiftFiltration f s) P := by
  let F := calendarShiftFiltration f s
  have a : Martingale (fun u => Z (s+u)) F P :=
    ⟨fun u => mart.adapted _,fun i j hij => mart.2 _ _ (add_le_add_left hij s)⟩
  have at0 : StronglyMeasurable[F ⊥] (Z s) := by simpa [F,calendarShiftFiltration] using mart.adapted s
  exact a.sub (martingale_const_fun F P at0 (mart.integrable s))

/-- Maximal cell price on the actual first-hit field. The start is arbitrary;
the variance and row endpoint bounds are derived on the original laws. -/
theorem original_first_hit_cell_price {n : ℕ} (j : Fin (n+1) → ℕ) (seed : Finset (Fin (n+1)))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (weight : Fin (n+1) → ℝ) (s r : NNReal)
    {b v a : ℝ} (bp : 0<b) (vp : 0<v) (ap : 0<a)
    (weights : ∀ i,i∉seed → |weight i|≤b)
    (shortCell : ∀ i,i∉seed → ν.real {1}*j i*r≤1)
    (budget : (∑ i∈Finset.univ \ seed,weight i^2*(ν.real {1}*j i))*(r:ℝ)≤v) :
    let P := Measure.pi fun i => clockRowLaw (j i) ν
    let q := ν.real {1}
    let M := fun (u : NNReal) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) =>
      ∑ i∈Finset.univ \ seed,weight i*firstRowNet (j i) q u (w i)
    P.real {w | ∃ u≤r,a < |M (s+u) w-M s w|}≤2*exp (-a^2/(2*(v+b*a/3))) := by
  intro P q M
  let μ := fun i => clockRowLaw (j i) ν
  let f := fun i => if i∈seed then ⊥ else rowHitFiltration (j i)
  let F := simultaneousRowFiltration f
  let X := fun i (u : NNReal) (z : (Fin (j i) → ℝ) × ℕ) => if i∈seed then 0 else
    weight i*(firstRowNet (j i) q (s+u) z-firstRowNet (j i) q s z)
  have stats i (u : NNReal) := first_hit_cell_moments (j i) ν s (s+u) (le_add_of_nonneg_right (zero_le u))
  have scaled (u w) : (∑ i,X i u (w i))=M (s+u) w-M s w := by
    dsimp only [X,M]
    rw [←sum_sub_distrib]
    simp_rw [←mul_sub]
    rw [show Finset.univ \ seed=Finset.univ.filter (fun i => i∉seed) by ext; simp,sum_filter]
    apply sum_congr rfl;intro i _;by_cases mem : i∈seed <;> simp [mem]
  have m (i) (u) : Measurable (X i u) := by
    by_cases yes : i∈seed
    · simp [X,yes]
    · simpa [X,yes] using measurable_const.mul (stats i u).1
  have zero i : (∫ z,X i r z ∂μ i)=0 := by
    by_cases yes : i∈seed <;> simp [X,yes,integral_const_mul,(stats i r).2.1,μ,q]
  have single i (u : NNReal) (z) : |X i u z|≤|weight i| *max 1 (q*j i*u) := by
    by_cases yes : i∈seed
    · simp [X,yes]
    · rw [show X i u z=weight i*(firstRowNet (j i) q (s+u) z-firstRowNet (j i) q s z) from if_neg yes,abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [NNReal.coe_add,add_sub_cancel_left] using (stats i u).2.2.2.1 z
  have cap u : ∃ C : ℝ,∀ i z,|X i u z|≤C := by
    refine ⟨∑ i,|weight i| *max 1 (q*j i*u),fun i z => (single i u z).trans ?_⟩
    apply single_le_sum _ (mem_univ i)
    exact fun k _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_left ..))
  have last i z : |X i r z|≤b := by
    by_cases yes : i∈seed
    · simpa [X,yes] using bp.le
    · have u := single i r z
      have sm : q*j i*r≤1 := shortCell i yes
      rw [max_eq_left sm,mul_one] at u
      exact u.trans (weights i yes)
  have var : ∑ i,variance (X i r) (μ i)≤v := by
    apply LE.le.trans _ budget
    rw [sum_mul,show Finset.univ \ seed=Finset.univ.filter (fun i => i∉seed) by ext;simp,sum_filter]
    apply sum_le_sum;intro i _
    by_cases yes : i∈seed
    · simp [X,yes];exact (variance_zero (μ i)).le
    · simp only [X,if_neg yes,if_pos yes]
      rw [variance_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_add,add_sub_cancel_left] using (stats i r).2.2.1) (sq_nonneg _)
  have orig := (original_nonseed_first_hit_martingales j seed ν weight).2.2
  have sm : Martingale M F P := by
    convert orig using 1
    funext t w
    dsimp only [M,firstRowNet]
    rw [show Finset.univ \ seed=Finset.univ.filter (fun i => i∉seed) by ext;simp,sum_filter]
    apply sum_congr rfl;intro i _;by_cases yes : i∈seed <;> simp [yes,q]
  have mm : Martingale (fun u w => ∑ i,X i u (w i)) (calendarShiftFiltration F s) P := by
    simpa only [scaled] using shifted_martingale_increment P F M sm s
  have right : ∀ᵐ w ∂P,∀ v : NNReal,ContinuousWithinAt (fun u => ∑ i,X i u (w i)) (Ici v) v := by
    apply Filter.Eventually.of_forall
    intro w t
    apply tendsto_finset_sum
    intro i _
    by_cases yes : i∈seed
    · simp [X,yes,continuousWithinAt_const]
    · have rc := (stats i r).2.2.2.2 (w i) (s+t)
      have comp := rc.comp (continuous_const.add continuous_id).continuousAt.continuousWithinAt (fun u (hu : t≤u) => add_le_add_left hu s)
      simpa only [X,if_neg yes] using (continuousWithinAt_const.mul (comp.sub continuousWithinAt_const))
  simpa only [scaled] using original_two_sided_independent_martingale_crossing μ (calendarShiftFiltration F s) X m r bp vp ap cap last zero var mm right
end GTAll.Clocks
