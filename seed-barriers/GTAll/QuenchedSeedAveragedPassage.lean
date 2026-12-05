import GTAll.QuenchedFrozenPassagePrice
import GTAll.ConditionalTerminalMoments
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Revealment
open scoped Classical
variable {n : ℕ}
local instance (priority := 2000) averagedPassageEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1200000

/-- The true terminal-versus-queue price after averaging the private seed.
The comparison may use arbitrary seed-dependent durations, while the two
events share the identical original free edges and the same exact seed. -/
theorem seed_averaged_frozen_terminal_vs_queue
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (r : Fin n → ℕ) (positive : ∀ v,0<r v) (H : SimpleGraph (Ordinary r))
    (σ : Measure (Finset (Fin n))) [IsProbabilityMeasure σ]
    (delay : Finset (Fin n) → Fin n → ℝ) (delay0 : ∀ S v,0≤delay S v)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (target : ℕ) {d c L B : ℝ} (np : 0<(n:ℝ)) (dp : 0<d) (cp : 0<c) (lp : 0≤L) (p1 : d/n<1)
    (big : 8*c*(L+1)≤B) (deg : 8*B/c^2≤d) (size : 2≤B*n/d^4)
    (second : (n:ℝ)/(2*c)≤ordinaryPower H 2) (third : ordinaryPower H 3≤2*n*d^2/c^3)
    (room : ⌊B*n/d^4⌋₊≤n) (apart : ⌊B*n/d^4⌋₊+(Finset.univ.filter (fun v => r v=1)).card<target)
    (F : Measure (PhysicalCell (Fin n) ⌊B*n/d^4⌋₊ (Fintype.card (Fin n)) → Bool)) [IsProbabilityMeasure F] :
    let f := ⌊B*n/d^4⌋₊
    let m := ⌊L*n/d^3⌋₊
    let D := randomEdges (Finset.univ.filter (fun i => 2≤r i))
    let P := Measure.pi (fun _ : ↥D => coin (d/n) p1.le)
    let A (S : Finset (Fin n)) (b : ↥D → Bool) := (closure (graphFromObservation r H b) r S).card
    let Q (S : Finset (Fin n)) (z : (↥D → Bool) × (PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool)) :=
      let M := graphModel r H S (delay S) (labelOrder scan) (graphWalk r H walk) n (n+1) none
      let s := initial (graphInitial r H S (labelOrder ord)) (∅ : Finset H.ConnectedComponent)
      let word := earlyGraphWord r H S (delay S) ord scan walk f (Sum.elim z.1 z.2)
      hybridQueue M.slow M.seed M.threshold (fun c => (members M c).card) s.seen (Fintype.card (Fin n)) f
        (wordColumns M word) (wordMarks word)
    |(σ.prod P).real {z | target≤A z.1 z.2}-(σ.prod (P.prod F)).real {z | ∀ j≤f,0<Q z.1 z.2 j}|≤
      (σ.prod P).real {z | m<A z.1 z.2 ∧ A z.1 z.2<target}+(32*B/c^3)*d^5/n := by
  intro f m D P A Q
  letI : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let goal (S : Finset (Fin n)) := P.real {b | target≤A S b}
  let live (S : Finset (Fin n)) := (P.prod F).real {z | ∀ j≤f,0<Q S z j}
  let mid (S : Finset (Fin n)) := P.real {b | m<A S b ∧ A S b<target}
  let fee := (32*B/c^3)*d^5/n
  have fixed (S : Finset (Fin n)) : |goal S-live S|≤mid S+fee :=
    frozen_terminal_probability_vs_queue r positive H S (delay S) (delay0 S) ord scan walk target np dp cp lp p1 big deg size
      second third room apart F
  rw [independent_section_probability σ P,independent_section_probability σ (P.prod F),independent_section_probability σ P]
  change |(∫ S,goal S ∂σ)-(∫ S,live S ∂σ)|≤(∫ S,mid S ∂σ)+fee
  rw [←integral_sub Integrable.of_finite Integrable.of_finite]
  apply abs_integral_le_integral_abs.trans ((integral_mono Integrable.of_finite Integrable.of_finite fixed).trans_eq ?_)
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,measureReal_univ_eq_one,one_smul]
end GTAll.Service
