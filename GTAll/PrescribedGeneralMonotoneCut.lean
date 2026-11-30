import GTAll.PrescribedWindowAllBudgets
namespace GTAll.Prescribed
open Set Filter Topology
open Classical

/-- Monotone rows converge at a moving cut whenever the limit profile is continuous there. -/
theorem moving_continuous_cut {ι : Type*} {l : Filter ι} (G : ℝ → ℝ) (cg : Continuous G) (F : ι → ℝ → ℝ)
    (mono : ∀ i,Monotone (F i)) (fixed : ∀ x,Tendsto (fun i => F i x) l (𝓝 (G x)))
    {x : ι → ℝ} {v : ℝ} (limit : Tendsto x l (𝓝 v)) :
    Tendsto (fun i => F i (x i)) l (𝓝 (G v)) := by
  apply tendsto_order.mpr
  constructor
  · intro a av
    obtain ⟨δ,δp,mod⟩ := Metric.continuousAt_iff.mp (show ContinuousAt G v from cg.continuousAt) (G v-a) (sub_pos.mpr av)
    have close := mod (x:=v-δ/2) (show dist (v-δ/2) v<δ by rw [Real.dist_eq]; rw [show v-δ/2-v= -(δ/2) by ring,abs_neg,abs_of_pos (half_pos δp)]; linarith)
    rw [Real.dist_eq,abs_lt] at close
    have down : a<G (v-δ/2) := by linarith only [close.1]
    filter_upwards [(fixed _).eventually (lt_mem_nhds down),limit.eventually (lt_mem_nhds (show v-δ/2<v by linarith))] with i left side
    exact left.trans_le (mono i side.le)
  · intro a va
    obtain ⟨δ,δp,mod⟩ := Metric.continuousAt_iff.mp (show ContinuousAt G v from cg.continuousAt) (a-G v) (sub_pos.mpr va)
    have close := mod (x:=v+δ/2) (show dist (v+δ/2) v<δ by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos δp)]; linarith)
    rw [Real.dist_eq,abs_lt] at close
    have up : G (v+δ/2)<a := by linarith only [close.2]
    filter_upwards [(fixed _).eventually (gt_mem_nhds up),limit.eventually (gt_mem_nhds (show v<v+δ/2 by linarith))] with i right side
    exact (mono i side.le).trans_lt right

/-- Moving evaluations on a bounded interval, including oscillating sequences. -/
private theorem bounded_moving_continuous_cut (G : ℝ → ℝ) (cg : Continuous G) (F : ℕ → ℝ → ℝ) (mono : ∀ n,Monotone (F n))
    (fixed : ∀ y,Tendsto (fun n => F n y) atTop (𝓝 (G y))) (x : ℕ → ℝ) (X : ℝ)
    (bounded : ∀ᶠ n in atTop,|x n|≤X) :
    Tendsto (fun n => F n (x n)-G (x n)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns seq
  have compact := seq.eventually bounded
  have inside : ∃ᶠ i in atTop,x (ns i)∈Icc (-X) X := compact.frequently.mono (fun _ hi => abs_le.mp hi)
  obtain ⟨v,_,φ,inc,conv⟩ := isCompact_Icc.tendsto_subseq' inside
  refine ⟨φ,?_⟩
  have sub := seq.comp inc.tendsto_atTop
  have moves := moving_continuous_cut G cg (fun i => F (ns (φ i))) (fun i => mono _) (fun y => (fixed y).comp sub) conv
  simpa only [sub_self] using moves.sub (cg.continuousAt.tendsto.comp conv)

private theorem uniform_bounded_cut (G : ℝ → ℝ) (cg : Continuous G) (F : ℕ → ℝ → ℝ) (mono : ∀ n,Monotone (F n))
    (fixed : ∀ y,Tendsto (fun n => F n y) atTop (𝓝 (G y))) {X e : ℝ} (ep : 0<e) :
    ∀ᶠ n in atTop,∀ x,|x|≤X → |F n x-G x|<e := by
  by_cases pos : 0≤X
  · let fail n := ∃ x,|x|≤X ∧ e≤|F n x-G x|
    let y n := if h : fail n then h.choose else 0
    have bounded : ∀ n,|y n|≤X := by
      intro n
      by_cases h : fail n
      · simpa only [y,dif_pos h] using h.choose_spec.1
      · simpa only [y,dif_neg h,abs_zero] using pos
    have lim := bounded_moving_continuous_cut G cg F mono fixed y X (.of_forall bounded)
    have small := (Metric.tendsto_nhds.mp lim) e ep
    filter_upwards [small] with n hn
    intro x hx
    apply lt_of_not_ge
    intro hj
    have bad : fail n := ⟨x,hx,hj⟩
    have big := bad.choose_spec.2
    change dist (F n (y n)-G (y n)) 0<e at hn
    rw [Real.dist_eq,sub_zero,show y n=bad.choose from dif_pos bad] at hn
    exact (not_le.mpr hn) big
  · exact .of_forall (fun _ x h => (pos ((abs_nonneg x).trans h)).elim)

/-- Pointwise convergence of monotone probability rows to a continuous
profile with the two probability tails is uniform over every real cut. -/
theorem uniform_monotone_cut (G : ℝ → ℝ) (cg : Continuous G) (gm : Monotone G)
    (rangeG : ∀ x,G x∈Icc 0 1) (bot : Tendsto G atBot (𝓝 0)) (top : Tendsto G atTop (𝓝 1)) (F : ℕ → ℝ → ℝ) (mono : ∀ n,Monotone (F n))
    (prob : ∀ n x,F n x∈Icc 0 1) (fixed : ∀ y,Tendsto (fun n => F n y) atTop (𝓝 (G y))) :
    ∀ e>0,∀ᶠ n in atTop,∀ x,|F n x-G x|<e := by
  intro e ep
  obtain ⟨L,lo⟩ := (bot.eventually (gt_mem_nhds (half_pos ep))).exists
  obtain ⟨U,hi⟩ := (top.eventually (lt_mem_nhds (show 1-e/2<1 by linarith))).exists
  let X := max |L| |U|
  have xn : 0≤X := (abs_nonneg L).trans (le_max_left _ _)
  have neg : -X≤L := by linarith only [(abs_le.mp (le_max_left |L| |U|)).1]
  have pos : U≤X := (le_abs_self _).trans (le_max_right _ _)
  have gLo := (gm neg).trans_lt lo
  have gHi := hi.trans_le (gm pos)
  filter_upwards [uniform_bounded_cut (X:=X) G cg F mono fixed (half_pos ep)] with n small
  have l := abs_lt.mp (small (-X) (by rw [abs_neg,abs_of_nonneg xn]))
  have r := abs_lt.mp (small X (by rw [abs_of_nonneg xn]))
  intro x
  by_cases left : x < -X
  · have F0 := (prob n x).1
    have G0 : 0≤G x := (rangeG x).1
    exact abs_lt.mpr ⟨by linarith only [F0,(gm left.le).trans_lt gLo,ep],
      by linarith only [G0,mono n left.le,l.2,gLo]⟩
  by_cases right : X < x
  · have F1 := (prob n x).2
    have G1 : G x≤1 := (rangeG x).2
    exact abs_lt.mpr ⟨by linarith only [G1,mono n right.le,r.1,gHi],
      by linarith only [F1,gHi.trans_le (gm right.le),ep]⟩
  exact (small x (abs_le.mpr ⟨le_of_not_gt left,le_of_not_gt right⟩)).trans (by linarith)

end GTAll.Prescribed
