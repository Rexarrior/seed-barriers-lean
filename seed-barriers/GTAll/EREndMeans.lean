import GTAll.EndpointCounts
import GTAll.EndpointPassage

set_option autoImplicit false

namespace GTAll.Endpoints
open Finset MeasureTheory GTAll.Marks GTAll.HitTimes

def refused (t : ℕ) (r : Row t) := decide (rowCount t r.2<r.1)
def eligibleTwo (t : ℕ) (r : Row t) := decide (r.1=2 ∧ 2≤rowCount t r.2)

theorem er_terminal_means (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let B := binomLaw (Fin t) μ
    (rowLaw t ν μ).real {r | refused t r=true}=(ν.prod B).real {k | k.2<k.1} ∧
      (rowLaw t ν μ).real {r | eligibleTwo t r=true}=ν.real {2}*B.real (Set.Ici 2) := by
  let B := binomLaw (Fin t) μ
  haveI : IsProbabilityMeasure B := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have hr : MeasurePreserving (rowCount (n:=t) t) _ B := ⟨measurable_of_countable _,row_count_law μ t le_rfl⟩
  have law := (MeasurePreserving.id ν).prod hr
  have eq₁ : {r | refused t r=true}=(Prod.map id (rowCount t)) ⁻¹' {k : ℕ × ℕ | k.2<k.1} := by
    ext r; simp [refused]
  have eq₂ : {r | eligibleTwo t r=true}=(Prod.map id (rowCount t)) ⁻¹' (({2}:Set ℕ) ×ˢ (Set.Ici 2)) := by
    ext r; simp [eligibleTwo]
  rw [eq₁,eq₂]
  refine ⟨congrArg ENNReal.toReal (law.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet),?_⟩
  exact (congrArg ENNReal.toReal (law.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet)).trans (measureReal_prod_prod _ _)

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def physicalRows (S : Finset V) (H : ℕ) (w : (V → ℕ) × Innovations n V) :=
  finiteRows H (w.1,prefixTape H (fullTape S w.1 w.2))

theorem physical_rows_law (S : Finset V) (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    MeasurePreserving (physicalRows (n:=n) S t)
      ((Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)) (Measure.pi (fun _ : V => rowLaw t ν μ)) := by
  let labels := Measure.pi (fun _ : V => ν)
  haveI : IsProbabilityMeasure labels := by dsimp [labels]; infer_instance
  have joint : MeasurePreserving (fun z : (V → ℕ) × Innovations n V => (z.1,fullTape S z.1 z.2))
      (labels.prod (innovationLaw n V μ)) (labels.prod (Measure.infinitePi (fun _ : ℕ × V => μ))) :=
    ⟨measurable_fst.prodMk (fullTape_measurable S),full_joint S labels μ⟩
  have pref : MeasurePreserving (prefixTape t) (Measure.infinitePi (fun _ : ℕ × V => μ))
      (Measure.pi (fun _ : Cell t V => μ)) := ⟨prefix_measurable _,prefix_product t μ⟩
  exact (finite_rows S t ν μ).comp (((MeasurePreserving.id labels).prod pref).comp joint)

theorem two_endpoint_counts (S : Finset V) (t : ℕ) (w : (V → ℕ) × Innovations n V) :
    let hit := totalHits w.1 (fullTape S w.1 w.2) t
    countTrue (fun _ : V => refused t) (physicalRows S t w)=hitᶜ.card ∧
    countTrue (fun _ : V => eligibleTwo t) (physicalRows S t w)=(hit.filter (fun v => w.1 v=2)).card := by
  classical
  have f : (univ.filter (fun v => refused t (physicalRows S t w v)=true))=(totalHits w.1 (fullTape S w.1 w.2) t)ᶜ := by
    ext v; simp [refused,physicalRows,finiteRows,totalHits,prefixTape,not_le]
  have h : (univ.filter (fun v => eligibleTwo t (physicalRows S t w v)=true))=(totalHits w.1 (fullTape S w.1 w.2) t).filter (fun v => w.1 v=2) := by
    ext v
    simp [eligibleTwo,physicalRows,finiteRows,totalHits,prefixTape]
    constructor <;> rintro ⟨a,b⟩ <;> simp_all
  simp only [countTrue,Finset.sum_boole,f,h,true_and,eq_self]

end GTAll.Endpoints
