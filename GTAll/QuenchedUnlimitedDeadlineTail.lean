import GTAll.QuenchedUnlimitedDeadlineMoment
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Path GTAll.Quenched GTAll.Revealment GTAll.Marks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- On the original unrestricted terminal trial the normalized scalar discrepancy is paid by its strip moment and by the actual deadline rank exception once. -/
theorem unrestricted_terminal_word_deadline_tail (M : Model V C) (g : Geometry M)
    (pos : ∀ i∈M.slow,0<M.threshold i) (order : List (C×V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (scan : ∀ i,i∈M.scan)
    (τ : ℝ) (f u v : ℕ) (room : u+v≤f)
    {p D : ℝ} (hp : 0<p) (p1 : p<1) (size : ∀ c,((members M c).card:ℝ)≤D)
    (bound : ∀ c,(survivalFactor p (members M c).card (u+v))⁻¹≤2) (w α τ₀ : ℝ) (tp : 0<τ₀) :
    let R := {withCaps M (Fintype.card V) (Fintype.card V+1) with deadline:=none}
    let I := randomEdges M.slow
    let P := Measure.pi (fun _ : ↥I ⊕ PhysicalCell V f (Fintype.card V) => coin p p1.le)
    let s := initial order ∅
    let z c := (members M c).card
    let b (x : (↥I ⊕ PhysicalCell V f (Fintype.card V)) → Bool) := liftFree I (fun e => x (.inl e))
    let U x := wordColumns R (physicalWord R (b x) f (Fintype.card V) s (fun i => x (.inr i)))
    let h x := (M.slow∩labels (fullHistory M order (b x) τ)).card
    let Z x := (ordinaryMass z s.seen f (U x) (u+v):ℝ)-expectedMass M s.seen p (u+v)
    let bad := {x | h x<u ∨ u+v<h x}
    P.real {x | τ₀≤|(originalField M order (b x) τ p α-α*Z x)/w|}≤
      (2*(α/w)^2*(32*p*v*(∑ c,(z c:ℝ)^3)+(2*((u+v:ℕ):ℝ)*p*D)^2*(((u+v:ℕ):ℝ)*p)*(∑ c,(z c:ℝ)^3)))/τ₀^2+P.real bad := by
  intro R I P s z b U h Z bad
  let delta x := (originalField M order (b x) τ p α-α*Z x)/w
  let Y := badᶜ.indicator (fun x => (delta x)^2)
  have cost := unrestricted_word_deadline_second_moment M g pos order uniq fixed scan τ f u v room hp p1 size bound w α
  change (∫ x,Y x ∂P)≤_ at cost
  have nn x : 0≤Y x := Set.indicator_nonneg (fun i _ => sq_nonneg (delta i)) x
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=Y) (.of_forall nn) Integrable.of_finite (τ₀^2)
  have bound := (le_div_iff₀ (sq_pos_of_pos tp)).mpr ((mul_comm ..).trans_le (mark.trans cost))
  have cover : {x | τ₀≤|delta x|}⊆{x | τ₀^2≤Y x}∪bad := by
    intro x h
    by_cases fail : x∈bad
    · exact Or.inr fail
    · apply Or.inl
      change τ₀^2≤Y x
      dsimp only [Y]
      rw [Set.indicator_of_mem (show x∈badᶜ from fail)]
      simpa only [sq_abs] using pow_le_pow_left₀ tp.le h 2
  exact (measureReal_mono (μ:=P) cover).trans ((measureReal_union_le _ _).trans (add_le_add_right bound _))
end GTAll.Service
