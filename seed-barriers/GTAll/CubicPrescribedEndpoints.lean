import GTAll.FixedMarginTyped
import GTAll.CubicClockEndpoints

namespace GTAll.CubicPassage
open GTAll.ClockMargins GTAll.Clocks GTAll.GraphPorts GTAll.Endpoints Finset MeasureTheory
set_option autoImplicit false

noncomputable def cubicDelta {n : ℕ} (deg : Fin n → ℕ) (β : ℝ) :=
  (∑ i,(marksLaw (deg i) (clockTime β)).real {j | j<3})/(n:ℝ)

theorem prescribed_delta_bound {n : ℕ} [Nonempty (Fin n)] (deg : Fin n → ℕ) {d β : ℝ}
    (bp : 0<β) (b1 : β<1) (d8 : 8≤d) (lower : ∀ i,d/2≤deg i) (upper : ∀ i,(deg i:ℝ)≤2*d) :
    cubicDelta deg β≤4*(1+d^2)*Real.exp (-(β/4*d)) := by
  let μ := lifetime.map (expired (clockTime β))
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_map (expired_measurable _).aemeasurable
  have rate := (clock_beta_parameter bp.le b1).2
  have np : 0<(n:ℝ) := by exact_mod_cast (Fintype.card_fin n ▸ Fintype.card_pos (α:=Fin n))
  apply (div_le_iff₀ np).mpr
  apply (sum_le_sum (fun i _ => degree_fewer_three bp b1.le d8 (deg i) (lower i) (upper i) μ rate)).trans_eq
  simp [Fintype.card_fin]; ring

def CubicGraphConclusions {n k : ℕ} {deg : Fin n → ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
    (d γ β A B p : ℝ) := ∀ (a : ℕ) (ha : a≤Fintype.card (Fin n)),
    let P := graphLaw deg (fun _ => ν) idx a ha
    let T := fun w : (Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs (fun e => (idx e).1) =>
      ((graphTerminal w.2.val w.1.2 w.1.1).card:ℝ)
    ((a:ℝ)≤(1-γ)*n*A →
      P.real {w | B*n/d^2<T w}≤Real.exp (96*d^2)*(p+Real.exp (-(n/d^2)))) ∧
    ((1+γ)*n*A≤a →
      P.real {w | n*terminalMiss deg (fun _ => ν) β+(n:ℝ)^(2/3:ℝ)<(n:ℝ)-T w ∨
        T w<n*(ν.real {3}*(1-cubicDelta deg β))-(n:ℝ)^(2/3:ℝ)}≤
        Real.exp (96*d^2)*(p+2*Real.exp (-2*(n:ℝ)^(1/3:ℝ))))

theorem cubic_graph_transfer {n k : ℕ} [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    (deg : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
    {d γ β H L J p t : ℝ} (d1 : 1≤d) (tp : 0≤t) (jp : 0≤J) (exposure : hitProb t≤L/d^2)
    (simple : Real.exp (-(96*d^2))≤mass (fun e => (idx e).1) k)
    (pos : ∀ i,0<deg i) (cap : ∀ i,(deg i:ℝ)≤2*d) (zero : ν.real {0}=0) (one : ν.real {1}≤4/d)
    (lo hi : ℕ) (hl : lo≤Fintype.card (Fin n)) (hh : hi≤Fintype.card (Fin n)) (lp : 0<lo) (hp : 0<hi)
    (lowSize : (lo:ℝ)≤J*n/d^3)
    (targetsL : ∀ a : ℕ,(a:ℝ)≤(1-γ)*n*H → a≤lo) (targetsH : ∀ a : ℕ,(1+γ)*n*H≤a → hi≤a)
    (first : (inputLaw deg (fun _ => ν) lo hl).real {x | t≤stopped idx x}≤p)
    (last : (inputLaw deg (fun _ => ν) hi hh).real {x | stopped idx x≤clockTime β}≤p) :
    CubicGraphConclusions ν idx d γ β H (J+earlyCoefficient 4 L) p := by
  let law := fun _ : Fin n => ν
  let B := fun i => marksLaw (deg i) (clockTime β)
  haveI : IsProbabilityMeasure (lifetime.map (expired (clockTime β))) := isProbabilityMeasure_map (expired_measurable _).aemeasurable
  haveI (i : Fin n) : IsProbabilityMeasure (B i) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have np : 0<(n:ℝ) := by exact_mod_cast (Fintype.card_fin n ▸ Fintype.card_pos (α:=Fin n))
  have dp : 0<d := by linarith
  have low := cubic_lower_graph_tail deg law idx lo hl lp pos d1 tp (by norm_num : (0:ℝ)≤4) exposure cap (fun _ => zero) (fun _ => one) first
  have upper := level_upper_graph_tail deg law idx 3 hi hh hp pos (Real.rpow_pos_of_pos np (2/3)) last
  rw [endpoint_exponent np] at upper
  have id := iid_level_mean B (ν.real {3}) 3
  rw [Fintype.card_fin] at id
  have goalEq : n*(ν.real {3}*(1-cubicDelta deg β))=∑ i,ν.real {3}*(B i).real (Set.Ici 3) := by
    rw [show ν.real {3}*(1-cubicDelta deg β)=(∑ i,ν.real {3}*(B i).real (Set.Ici 3))/(n:ℝ) from id.symm]
    field_simp
  have miss : n*terminalMiss deg law β=∑ i,((B i).prod ν).real {w | w.1<w.2} := by dsimp [terminalMiss,B,law]; field_simp
  intro a ha
  constructor
  · intro h
    have den := div_le_div_of_nonneg_left (mul_nonneg jp np.le) (pow_pos dp 2) (pow_le_pow_right₀ d1 (show 2≤3 by decide))
    have shift : (lo:ℝ)+earlyCoefficient 4 L*(n/d^2)≤(J+earlyCoefficient 4 L)*n/d^2 := by
      linarith only [lowSize,den,show (J+earlyCoefficient 4 L)*n/d^2=J*n/d^2+earlyCoefficient 4 L*(n/d^2) by ring]
    apply ((graph_size_nesting law idx (targetsL a h) ha hl _ 0 0).1).trans
    exact (measureReal_mono (fun w big => shift.trans_lt big)).trans (decondition_tail simple measureReal_nonneg low)
  · intro h
    rw [goalEq,miss]
    apply ((graph_size_nesting law idx (targetsH a h) hh ha 0 _ _).2).trans
    exact decondition_tail simple measureReal_nonneg upper
end GTAll.CubicPassage
