import GTAll.PrescribedCompactGridPassage
import GTAll.PrescribedGlobalSurvival
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory GTAll.Path

/-- Transfer first passage on finite meshes to the compact physical
field, which may jump. The meshes may be chosen after the tolerance,
before the system size. No continuity of the physical paths is required. -/
theorem compact_survival_from_meshes {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)] (P : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (P n)] (F : ∀ n,Ω n → ℝ → ℝ)
    {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q] (f : W → ℝ → ℝ)
    (coord : ∀ t,Measurable (fun ω => f ω t)) {R : ℝ} (rp : 0<R)
    (paths : ∀ᵐ ω ∂Q,ContinuousOn (f ω) (Icc 0 R)) (avoid : Q {ω | sInf (f ω '' Icc 0 R)=0}=0)
    {height : ℝ} (hp : 0<height)
    (meshLaw : ∀ N : ℕ,0<N → ∀ w : ℝ,|w|<height →
      Tendsto (fun n => (P n).real {ω | ∀ i : Fin (N+1),w<F n ω (i.val*(R/N))}) atTop
        (𝓝 (Q.real {ω | ∀ i : Fin (N+1),w<f ω (i.val*(R/N))})))
    (modulus : ∀ ε>0,∀ η>0,∃ N : ℕ,0<N ∧ ∀ᶠ n : ℕ in atTop,
      (P n).real {ω | ∃ s∈Icc 0 R,∃ t∈Icc 0 R,|t-s|≤R/N ∧ ε≤|F n ω t-F n ω s|}<η) :
    Tendsto (fun n => (P n).real {ω | 0<sInf (F n ω '' Icc 0 R)}) atTop
      (𝓝 (Q.real {ω | 0<sInf (f ω '' Icc 0 R)})) := by
  classical
  let ε (k : ℕ) := height/(k+2)
  have ep k : 0<ε k := by dsimp only [ε]; positivity
  have less k : ε k<height := (div_lt_self hp (by linarith only [Nat.cast_nonneg (α:=ℝ) k]))
  have vanish : Tendsto ε atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  choose N np osc using fun k => modulus (ε k) (ep k) (ε k) (ep k)
  let L k := k+N k
  have grow : Tendsto L atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right k (N k)) tendsto_id
  have lp k : 0<L k := by dsimp only [L]; have := np k; omega
  let G (k : ℕ) (w : ℝ) := {ω | ∀ i : Fin (L k+1),w<f ω (i.val*(R/L k))}
  let g (n k : ℕ) (w : ℝ) := {ω | ∀ i : Fin (L k+1),w<F n ω (i.val*(R/L k))}
  let A (n : ℕ) := {ω | 0<sInf (F n ω '' Icc 0 R)}
  let a := Q.real {ω | 0<sInf (f ω '' Icc 0 R)}
  have plus : Tendsto (fun k => Q.real (G k (ε k))) atTop (𝓝 a) :=
    compact_grid_persistence_limit Q f coord rp paths avoid L grow ε vanish
  have neg : Tendsto (fun k => Q.real (G k (-(ε k)))) atTop (𝓝 a) :=
    compact_grid_persistence_limit Q f coord rp paths avoid L grow _ (by simpa only [neg_zero] using vanish.neg)
  apply Metric.tendsto_nhds.mpr
  intro b bp
  have margin : 0<b/4 := by positivity
  obtain ⟨k,lo,hi,tiny⟩ := ((plus.eventually (Metric.ball_mem_nhds a margin)).and
    ((neg.eventually (Metric.ball_mem_nhds a margin)).and (vanish.eventually (gt_mem_nhds margin)))).exists
  have sharp := meshLaw (L k) (lp k) (ε k) (by rw [abs_of_pos (ep k)]; exact less k)
  have weak := meshLaw (L k) (lp k) (-(ε k)) (by rw [abs_neg,abs_of_pos (ep k)]; exact less k)
  filter_upwards [osc k,sharp.eventually (Metric.ball_mem_nhds _ margin),weak.eventually (Metric.ball_mem_nhds _ margin)]
    with n price above below
  let bad := {ω | ∃ s∈Icc 0 R,∃ t∈Icc 0 R,|t-s|≤R/N k ∧ ε k≤|F n ω t-F n ω s|}
  have inc : g n k (ε k)⊆A n∪bad := by
    intro ω mesh
    by_cases o : ω∈bad
    · exact Or.inr o
    apply Or.inl
    have bound := compact_minimum_vs_uniform_mesh (F n ω) rp (lp k) (fun s hs t ht gap => by
      have step : R/L k≤R/N k := div_le_div_of_nonneg_left rp.le (by exact_mod_cast np k)
        (by exact_mod_cast Nat.le_add_left (N k) k)
      exact (lt_of_not_ge (fun large => o ⟨s,hs,t,ht,gap.trans step,large⟩)).le)
    obtain ⟨i,_,mn⟩ := Finset.univ.exists_min_image (fun i : Fin (L k+1) => F n ω (i.val*(R/L k))) Finset.univ_nonempty
    have least : IsLeast (range (fun i : Fin (L k+1) => F n ω (i.val*(R/L k)))) (F n ω (i.val*(R/L k))) :=
      ⟨⟨i,rfl⟩,fun _ ⟨j,e⟩ => e ▸ mn j (Finset.mem_univ j)⟩
    exact (sub_pos.mpr ((mesh i).trans_eq least.csInf_eq.symm)).trans_le bound.1
  have upper : A n⊆g n k (-(ε k)) := by
    intro ω yes i
    have pos : 0<sInf (F n ω '' Icc 0 R) := yes
    have bd : BddBelow (F n ω '' Icc 0 R) := by
      by_contra no; exact (ne_of_gt pos) (Real.sInf_of_not_bddBelow no)
    have dpos : 0<(L k:ℝ) := by exact_mod_cast lp k
    have inside : i.val*(R/L k)∈Icc 0 R := by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg rp.le dpos.le),?_⟩
      rw [←mul_div_assoc,div_le_iff₀ dpos,mul_comm R]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.isLt) rp.le
    exact ((neg_lt_zero.mpr (ep k)).trans pos).trans_le (csInf_le bd ⟨_,inside,rfl⟩)
  have up := measureReal_mono (μ:=P n) upper
  have low := (measureReal_mono (μ:=P n) inc).trans (measureReal_union_le _ _)
  change (P n).real bad<ε k at price
  change dist ((P n).real (A n)) a<b
  change dist (Q.real (G k (ε k))) a<b/4 at lo
  change dist (Q.real (G k (-(ε k)))) a<b/4 at hi
  change dist ((P n).real (g n k (ε k))) (Q.real (G k (ε k)))<b/4 at above
  change dist ((P n).real (g n k (-(ε k)))) (Q.real (G k (-(ε k))))<b/4 at below
  rw [Real.dist_eq,abs_lt] at lo hi above below ⊢
  constructor <;> linarith only [lo.1,hi.2,above.1,below.2,up,low,price,tiny,bp]
end GTAll.Prescribed
