import GTAll.StoppedRowIsometry

namespace GTAll.Energy
open Finset GTAll.Revealment
variable {ι τ C : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ] [DecidableEq C]

/-- Restrict tags to records that some actual input attains. Physical
    freshness and size statements then quantify only over genuine histories. -/
def attainedRecord (R : RowRecord ι τ) : RowRecord ι (Set.range R.tag) where
  tag := fun x => ⟨R.tag x,x,rfl⟩
  read := fun r => R.read r.val
  ref := fun r => R.ref r.val
  fiber := fun x y => (by simpa using R.fiber x y)

noncomputable def rowValue (p : ℝ) (R : RowRecord ι τ) (live : τ → Finset C)
    (block : τ → C → Finset ι) (a : τ → C → ℝ) (x : Bits ι) :=
  responseRow p (live (R.tag x)) (block (R.tag x)) (a (R.tag x)) x

/-- Conditioning on a random pre-row address/value record, including all
    non-row reveals, costs one unit of the variance budget only on reached
    rows. The bound also permits a reached row with an empty live set. -/
theorem row_cost_by_reach {p A S : ℝ} (hp : 0<p) (h1 : p<1) (R : RowRecord ι τ)
    (live : τ → Finset C) (block : τ → C → Finset ι) (a : τ → C → ℝ)
    (reach : τ → Bool) (padding : ∀ t,reach t=false → live t=∅)
    (free : ∀ t c,c∈live t → Disjoint (R.read t) (block t c))
    (off : ∀ t c,c∈live t → ∀ d∈live t,c≠d → Disjoint (block t c) (block t d))
    (bound : ∀ t c,c∈live t → |a t c|≤A*(block t c).card)
    (sizes : ∀ t,∑ c∈live t,((block t c).card:ℝ)^3 ≤ S) :
    GTAll.Revealment.expect (fun _ => p) (fun x => (rowValue p R live block a x)^2) ≤
      (A^2*p*S)*GTAll.Revealment.expect (fun _ => p) (fun x => if reach (R.tag x) then 1 else 0) := by
  simp only [rowValue]
  rw [predictable_row_second hp h1 R live block a free off]
  let tags := univ.image R.tag
  let wt (t : τ) := GTAll.Revealment.expect (fun _ => p) (recordIndicator (R.read t) (R.ref t))
  let var (t : τ) := ∑ c ∈ live t,a t c^2*(1-p)^(block t c).card*(1-(1-p)^(block t c).card)
  have est (t : τ) : var t ≤ (if reach t then A^2*p*S else 0) := by
    cases hit : reach t with
    | false => simp [var,padding t hit]
    | true =>
      rw [if_pos rfl]
      have vv := fresh_row_variance_bound (live t) (block t) (off t) (a t) hp h1 (bound t)
      rw [fresh_row_second (live t) (block t) (off t) (a t) hp h1] at vv
      exact vv.trans (mul_le_mul_of_nonneg_left (sizes t) (mul_nonneg (sq_nonneg A) hp.le))
  have atom (x : Bits ι) (t : τ) (ht : t∈tags) : recordIndicator (R.read t) (R.ref t) x =
      if R.tag x=t then 1 else 0 := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp ht
    by_cases eq : R.tag x=R.tag y
    · rw [recordIndicator,if_pos ((R.fiber y x).mp eq),if_pos eq]
    · rw [recordIndicator,if_neg (fun h => eq ((R.fiber y x).mpr h)),if_neg eq]
  have weighted : GTAll.Revealment.expect (fun _ => p) (fun x => if reach (R.tag x) then 1 else 0) =
      ∑ t∈tags,if reach t then wt t else 0 := by
    have single (x : Bits ι) : (if reach (R.tag x) then (1:ℝ) else 0)=
        ∑ t∈tags,if reach t then recordIndicator (R.read t) (R.ref t) x else 0 := by
      rw [sum_eq_single (R.tag x)]
      · simp [atom x _ (mem_image_of_mem _ (mem_univ x))]
      · intro t ht ne; simp [atom x _ ht,Ne.symm ne]
      · simp [tags]
    simp_rw [single]
    rw [GTAll.Service.finite_expect_sum]
    apply sum_congr rfl; intro t _
    cases reach t <;> simp [wt,GTAll.Revealment.expect]
  rw [weighted,mul_sum]
  apply sum_le_sum; intro t _
  have nwt : 0≤wt t := (record_positive (R.read t) (R.ref t) hp h1).le
  have paid := mul_le_mul_of_nonneg_left (est t) nwt
  cases h : reach t <;> simpa [h,wt,var,mul_assoc,mul_comm,mul_left_comm] using paid

/-- The number of reached additional rows is paid in expectation. Earlier
    increments need only be visible on the later pre-row records. -/
theorem adaptive_rank_bound {p A S : ℝ} (hp : 0<p) (h1 : p<1) (k : ℕ)
    (R : Fin k → RowRecord ι τ) (live : Fin k → τ → Finset C)
    (block : Fin k → τ → C → Finset ι) (a : Fin k → τ → C → ℝ) (reach : Fin k → τ → Bool)
    (padding : ∀ j t,reach j t=false → live j t=∅)
    (free : ∀ j t c,c∈live j t → Disjoint ((R j).read t) (block j t c))
    (off : ∀ j t c,c∈live j t → ∀ d∈live j t,c≠d → Disjoint (block j t c) (block j t d))
    (bound : ∀ j t c,c∈live j t → |a j t c|≤A*(block j t c).card)
    (sizes : ∀ j t,∑ c∈live j t,((block j t c).card:ℝ)^3 ≤ S)
    (earlier : ∀ i j : Fin k,i<j → ∃ w : τ → ℝ,∀ x,
      rowValue p (R i) (live i) (block i) (a i) x=w ((R j).tag x)) :
    GTAll.Revealment.expect (fun _ => p) (fun x =>
      (∑ j,rowValue p (R j) (live j) (block j) (a j) x)^2) ≤
      A^2*p*S * GTAll.Revealment.expect (fun _ => p)
        (fun x => ∑ j : Fin k,if reach j ((R j).tag x) then 1 else 0) := by
  let D j := rowValue p (R j) (live j) (block j) (a j)
  have orth (i j : Fin k) (lt : i<j) : GTAll.Revealment.expect (fun _ => p) (fun x => D i x*D j x)=0 := by
    obtain ⟨w,eq⟩ := earlier i j lt
    change GTAll.Revealment.expect (fun _ => p) (fun x => rowValue p (R i) (live i) (block i) (a i) x*D j x)=0
    simp_rw [eq]
    exact predictable_row_center hp h1 (R j) (live j) (block j) (a j) w (free j)
  change GTAll.Revealment.expect (fun _ => p) (fun x => (∑ j,D j x)^2) ≤ _
  rw [stopped_second_moment k _ D orth,GTAll.Service.finite_expect_sum,mul_sum]
  exact sum_le_sum (fun j _ => row_cost_by_reach hp h1 (R j) (live j) (block j) (a j)
    (reach j) (padding j) (free j) (off j) (bound j) (sizes j))

end GTAll.Energy
