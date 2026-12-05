import GTAll.PhysicalPredictableOriginalBracket
import GTAll.PhysicalFreeEndWeightedBracket
namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Pairing GTAll.ClockQueue

theorem original_stopped_jump_integrating_factor {E : Type*} (w : E → ℝ) (p : List (E × E))
    (t τ : ℝ) (before : ∀ e∈p,w e.2≤τ) :
    (p.map (fun e => if w e.2≤t then -2*Real.exp (2*w e.2) else 0)).sum=
      -2*jumpWeight w (min t τ) p := by
  induction p with
  | nil => simp [jumpWeight]
  | cons e p ih =>
    have maxTime := before e List.mem_cons_self
    have rest := ih fun a ha => before a (List.mem_cons_of_mem _ ha)
    by_cases hit : w e.2≤t <;>
      simp [jumpWeight,hit,maxTime,le_min_iff] at rest ⊢ <;> linarith

theorem physical_free_end_in_original_filtration {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V) :
    let n := k+1
    let N := endCount n
    let P := clockProduct N
    let f := markedRingFiltration owner R seed n
    ∃ Z B : NNReal → (Fin N → ℝ) → ℝ,Martingale Z f P ∧
      Martingale (fun t w => (Z t w)^2-B t w) f P ∧
      Measurable[physicalPredictableSpace f] (fun a : NNReal × (Fin N → ℝ) => B a.1 a.2) ∧
      ∀ᵐ w ∂P,
        let p := activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))
        let τ := haltTime owner R seed n w
        (∀ t : NNReal,let u := min (t:ℝ) τ
          Z t w=Real.exp (2*u)*((N:ℝ)-1-2*ringsBy w p u)-((N:ℝ)-1) ∧
          B t w=(∫ x in (0:ℝ)..u,(2*Real.exp (2*x))^2*((N:ℝ)-1-2*ringsBefore w p x)) ∧
          B t w≤4*Real.exp (4*t)*N*t) ∧
        B 0 w=0 ∧ Continuous (fun t => B t w) ∧ Monotone (fun t => B t w) := by
  intro n N P f
  have cg : Continuous (fun x : ℝ => -2*Real.exp (2*x)) := by fun_prop
  obtain ⟨df,dg⟩ := physical_exp_jump_primitives
  obtain ⟨Z,B,mz,sq,pr,_,paths⟩ := original_predictable_weighted_bracket k owner R seed cg df dg
  refine ⟨Z,B,mz,sq,pr,?_⟩
  filter_upwards [paths,stopped_exploration owner R seed n (endCount_eq n),clocks_positive N,clocks_injective N]
    with w hp run pos inj
  obtain ⟨τ,c,d,p,journey,_,same,_,qlive,_⟩ := run
  have stamps := journey_times owner R seed w pos inj journey ClockTrace.start
  have ht : haltTime owner R seed n w=τ := by rw [haltTime,←same,journey_finish journey]
  refine ⟨?_,hp.2⟩
  intro t
  let u := min (t:ℝ) τ
  let W := fun x => (N:ℝ)-1-2*ringsBefore w p x
  have non : 0≤u := le_min t.coe_nonneg stamps.1
  obtain ⟨zz,bb⟩ := hp.1 t
  dsimp only [actualJumpPay,actualExposure] at zz bb
  rw [←same,ht] at zz bb ⊢
  have J := original_stopped_jump_integrating_factor w p t τ (fun e mem => (stamps.2.1 e mem).2)
  have sign : (fun x => -2*Real.exp (2*x)*W x)=fun x => -(2*Real.exp (2*x)*W x) := by funext x;ring
  have sign2 : (fun x => (-2*Real.exp (2*x))^2*W x)=fun x => (2*Real.exp (2*x))^2*W x := by funext x;ring
  change Z t w=_-(∫ x in (0:ℝ)..u,-2*Real.exp (2*x)*W x) at zz
  change B t w=(∫ x in (0:ℝ)..u,(-2*Real.exp (2*x))^2*W x) at bb
  rw [J,sign,intervalIntegral.integral_neg] at zz
  rw [sign2] at bb
  have parts := stopped_integration_by_parts w ((N:ℝ)-1) p (fun e _ => (pos e.2).le) non
  refine ⟨?_,bb,?_⟩
  · change Z t w=Real.exp (2*u)*((N:ℝ)-1-2*ringsBy w p u)-((N:ℝ)-1)
    rw [parts];dsimp only [W,u] at zz;linarith
  · rw [bb]
    apply (stopped_bracket_bound W non (min_le_left _ _) (Nat.cast_nonneg N) ?_
      (left_weight_integrable w p _ u (fun x => (2*Real.exp (2*x))^2) (by fun_prop))).2
    intro x hx
    have q := qlive x hx.1.le (hx.2.trans_le (min_le_right _ _))
    have cnt := left_count_le_right w p x
    have lower : 1+2*ringsBefore w p x≤N := by change 0≤(N:ℤ)-1-2*(ringsBy w p x:ℤ)-_ at q;omega
    have realLower : (1:ℝ)+2*ringsBefore w p x≤N := by exact_mod_cast lower
    change (N:ℝ)-1-2*(ringsBefore w p x:ℝ)∈Set.Icc (0:ℝ) (N:ℝ)
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (ringsBefore w p x)]
end GTAll.Clocks
