import GTAll.QuenchedCDFPhaseMesh
import Mathlib.Probability.CDF
namespace GTAll.Quenched
open Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Energy

/-- Deterministic truncation price at the original tail probabilities.
Point masses at mesh boundaries are allowed. -/
theorem phaseCutGrid_price (P : Measure ℝ) [IsProbabilityMeasure P] (t a h : ℝ) (hn : 0≤h) (N : ℕ) :
    ‖(∫ x,phaseCutGrid t a h N x ∂P)-charFun P t‖≤
      |t| * h+2*(P.real (Iic a)+(1-P.real (Iic (a+N*h)))) := by
  let G := phaseCutGrid t a h N
  let F := unitPhase t 1
  let b := a+(N:ℝ)*h
  have bound := phaseCutGrid_bounds t a h hn N
  have mF : Measurable F := by
    change Measurable (fun x : ℝ => Complex.exp ((↑(t*x/1):ℂ)*Complex.I))
    fun_prop
  have iF : Integrable F P := (integrable_const (1:ℝ)).mono' mF.aestronglyMeasurable (.of_forall (fun x => by
    simp [F,unitPhase,Complex.norm_exp]))
  have cf : charFun P t=∫ x,F x ∂P := by simp only [charFun_apply_real,F,unitPhase,div_one,Complex.ofReal_mul]
  let left := (Iic a).indicator (fun _ : ℝ => (1:ℝ))
  let right := (Ioi b).indicator (fun _ : ℝ => (1:ℝ))
  have il : Integrable left P := (integrable_const _).indicator measurableSet_Iic
  have ir : Integrable right P := (integrable_const _).indicator measurableSet_Ioi
  have point (x : ℝ) : ‖G x-F x‖≤|t| * h+2*(left x+right x) := by
    obtain ⟨y,eq⟩ := bound.1 x
    have cap : ‖G x-F x‖≤2 := by rw [show G x=unitPhase t 1 y from eq]; exact phase_distance_cap t 1 y x
    have cost := mul_nonneg (abs_nonneg t) hn
    have ln : 0≤left x := indicator_nonneg (fun _ _ => zero_le_one) x
    have rn : 0≤right x := indicator_nonneg (fun _ _ => zero_le_one) x
    by_cases low : x≤a
    · have id : left x=1 := indicator_of_mem (s:=Iic a) low _
      linarith only [cap,cost,id,rn]
    by_cases high : b<x
    · have id : right x=1 := indicator_of_mem (s:=Ioi b) high _
      linarith only [cap,cost,id,ln]
    linarith only [bound.2 x ⟨(lt_of_not_ge low).le,le_of_not_gt high⟩,ln,rn]
  rw [cf,←integral_sub (phaseCutGrid_integrable P t a h N) iF]
  have integ := (phaseCutGrid_integrable P t a h N).sub iF
  apply (norm_integral_le_integral_norm _).trans ((integral_mono integ.norm
    ((integrable_const _).add ((il.add ir).const_mul 2)) point).trans_eq ?_)
  have comp : P.real (Ioi b)=1-P.real (Iic b) := by
    simpa only [compl_Iic,measureReal_univ_eq_one] using (measureReal_compl (μ:=P) (s:=Iic b) measurableSet_Iic)
  simp only [Pi.add_apply] at ⊢
  have isum : Integrable (fun x => 2*(left x+right x)) P := (il.add ir).const_mul 2
  rw [integral_add (integrable_const _) isum,integral_const_mul (2:ℝ),integral_add il ir]
  have li : (∫ x,left x ∂P)=P.real (Iic a) := integral_indicator_one measurableSet_Iic
  have ri : (∫ x,right x ∂P)=P.real (Ioi b) := integral_indicator_one measurableSet_Ioi
  simp only [li,ri,integral_const,measureReal_univ_eq_one,one_smul,comp,b]

/-- Convergence of all cut probabilities gives convergence of the
characteristic function on any filter. The proof selects a finite grid
before the system size and uses no prior tightness of the input laws. -/
theorem phase_limit_of_all_cuts {I : Type*} (l : Filter I) (μ : I → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (cuts : ∀ x : ℝ,Tendsto (fun i => (μ i).real (Iic x)) l (𝓝 (P.real (Iic x)))) (t : ℝ) :
    Tendsto (fun i => charFun (μ i) t) l (𝓝 (charFun P t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε/32
  have dp : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨a,smallA⟩ := eventually_atBot.mp ((tendsto_cdf_atBot P).eventually (gt_mem_nhds dp))
  obtain ⟨b₀,smallB⟩ := eventually_atTop.mp ((tendsto_cdf_atTop P).eventually (lt_mem_nhds (show 1-δ<1 by linarith)))
  let b := max (a+1) b₀
  let h := δ/(|t|+1)
  have denom : 0 < |t| + 1 := by positivity
  have hp : 0<h := div_pos dp denom
  let N := ⌈(b-a)/h⌉₊
  let u := a+(N:ℝ)*h
  have room : b≤u := by
    have q := (div_le_iff₀ hp).mp (Nat.le_ceil ((b-a)/h))
    dsimp only [u,N]; linarith only [q]
  have left : P.real (Iic a)<δ := by simpa only [←cdf_eq_real] using smallA a le_rfl
  have right : 1-δ<P.real (Iic u) := by simpa only [←cdf_eq_real] using smallB u ((le_max_right _ _).trans room)
  have step : |t| * h≤δ := by
    have e : (|t|+1)*h=δ := by dsimp only [h]; field_simp
    linarith only [e,hp]
  have mesh := phaseCutGrid_limit l μ P t a h cuts N
  filter_upwards [(cuts a).eventually (gt_mem_nhds (show P.real (Iic a)<2*δ by linarith)),
    (cuts u).eventually (lt_mem_nhds (show 1-2*δ<P.real (Iic u) by linarith)),
    mesh.eventually (Metric.ball_mem_nhds _ dp)] with i low high close
  let Iμ := ∫ x,phaseCutGrid t a h N x ∂μ i
  let IP := ∫ x,phaseCutGrid t a h N x ∂P
  have first : dist Iμ (charFun (μ i) t)≤|t| * h+2*((μ i).real (Iic a)+(1-(μ i).real (Iic u))) := phaseCutGrid_price (μ i) t a h hp.le N
  have last : dist IP (charFun P t)≤|t| * h+2*(P.real (Iic a)+(1-P.real (Iic u))) := phaseCutGrid_price P t a h hp.le N
  change dist Iμ IP<δ at close
  rw [dist_comm Iμ] at first
  have v := dist_triangle (charFun (μ i) t) Iμ (charFun P t)
  have v' := dist_triangle Iμ IP (charFun P t)
  dsimp only [δ] at low high close left right step
  linarith only [first,last,v,v',low,high,close,left,right,step,ep]
end GTAll.Quenched
