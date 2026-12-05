import GTAll.RecordConditioning

namespace GTAll.Energy

open Finset GTAll.Revealment
variable {ι τ C : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ] [DecidableEq C]

noncomputable def responseRow (p : ℝ) (live : Finset C) (block : C → Finset ι)
    (weight : C → ℝ) (x : Bits ι) := ∑ c ∈ live,weight c*hitInnovation p (block c) x

omit [DecidableEq C] in
theorem responseRow_unread {p : ℝ} (I : Finset ι) (live : Finset C) (block : C → Finset ι)
    (a : C → ℝ) (free : ∀ c ∈ live,Disjoint I (block c)) (x y : Bits ι)
    (same : ∀ i ∉ I,x i=y i) : responseRow p live block a x = responseRow p live block a y := by
  apply sum_congr rfl; intro c hc
  have eq : (∀ i∈block c,x i=false) ↔ ∀ i∈block c,y i=false := by
    constructor <;> intro h i hi
    · rw [←same i (fun hI => disjoint_left.mp (free c hc) hI hi)]; exact h _ hi
    · rw [same i (fun hI => disjoint_left.mp (free c hc) hI hi)]; exact h _ hi
  simp [hitInnovation,noContact,eq]

omit [DecidableEq C] in
theorem responseRow_center {p : ℝ} (hp : 0<p) (h1 : p<1) (live : Finset C)
    (block : C → Finset ι) (a : C → ℝ) :
    GTAll.Revealment.expect (fun _ => p) (responseRow p live block a) = 0 := by
  unfold responseRow
  rw [GTAll.Service.finite_expect_sum]
  apply sum_eq_zero; intro c _
  have pull : GTAll.Revealment.expect (fun _ => p) (fun x => a c*hitInnovation p (block c) x) =
      a c*GTAll.Revealment.expect (fun _ => p) (hitInnovation p (block c)) := by
    simp only [GTAll.Revealment.expect,mul_sum]
    apply sum_congr rfl; intro x _; ring
  rw [pull,hit_center hp h1,mul_zero]

/-- One finite adaptive pre-row record. Attained record fibers are precisely
    the inputs agreeing with the observed address/value pairs. -/
structure RowRecord (ι τ : Type*) [Fintype ι] [DecidableEq ι] where
  tag : Bits ι → τ
  read : τ → Finset ι
  ref : τ → Bits ι
  fiber : ∀ x y,tag y=tag x ↔ ∀ i∈read (tag x),y i=ref (tag x) i

private theorem average_by_record (p : ℝ) (R : RowRecord ι τ) (F : τ → Bits ι → ℝ) :
    GTAll.Revealment.expect (fun _ => p) (fun x => F (R.tag x) x) =
      ∑ t ∈ univ.image R.tag,GTAll.Revealment.expect (fun _ => p)
        (fun x => recordIndicator (R.read t) (R.ref t) x * F t x) := by
  rw [←GTAll.Service.finite_expect_sum]
  apply congrArg (GTAll.Revealment.expect (fun _ => p))
  funext x
  have eq (t) (ht : t∈univ.image R.tag) :
      recordIndicator (R.read t) (R.ref t) x * F t x = if R.tag x=t then F t x else 0 := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp ht
    simp only [recordIndicator,←R.fiber y x]
    split <;> simp
  rw [sum_congr rfl eq]
  simp

omit [DecidableEq C] in
/-- Lower-record responses and intervening non-row reveals may enter any
    pre-row multiplier. The fresh increment is orthogonal to all of them. -/
theorem predictable_row_center {p : ℝ} (hp : 0<p) (h1 : p<1) (R : RowRecord ι τ)
    (live : τ → Finset C) (block : τ → C → Finset ι) (a : τ → C → ℝ) (w : τ → ℝ)
    (free : ∀ t c,c∈live t → Disjoint (R.read t) (block t c)) :
    GTAll.Revealment.expect (fun _ => p) (fun x => w (R.tag x) *
      responseRow p (live (R.tag x)) (block (R.tag x)) (a (R.tag x)) x) = 0 := by
  rw [average_by_record p R (fun t x => w t*responseRow p (live t) (block t) (a t) x)]
  apply sum_eq_zero; intro t _
  rw [unread_factorization _ _ hp h1 _ (fun x y agree => by
    rw [responseRow_unread _ _ _ _ (free t) x y agree])]
  have pull : GTAll.Revealment.expect (fun _ => p) (fun x => w t * responseRow p (live t) (block t) (a t) x) =
      w t*GTAll.Revealment.expect (fun _ => p) (responseRow p (live t) (block t) (a t)) := by
    simp only [GTAll.Revealment.expect,mul_sum]
    apply sum_congr rfl; intro x _; ring
  rw [pull,responseRow_center hp h1,mul_zero,mul_zero]

/-- Exact second moment summed over all attained pre-row records, with
    unreached rows represented by an empty live set. -/
theorem predictable_row_second {p : ℝ} (hp : 0<p) (h1 : p<1) (R : RowRecord ι τ)
    (live : τ → Finset C) (block : τ → C → Finset ι) (a : τ → C → ℝ)
    (free : ∀ t c,c∈live t → Disjoint (R.read t) (block t c))
    (off : ∀ t c,c∈live t → ∀ d∈live t,c≠d → Disjoint (block t c) (block t d)) :
    GTAll.Revealment.expect (fun _ => p) (fun x =>
      (responseRow p (live (R.tag x)) (block (R.tag x)) (a (R.tag x)) x)^2) =
      ∑ t ∈ univ.image R.tag,GTAll.Revealment.expect (fun _ => p) (recordIndicator (R.read t) (R.ref t)) *
        ∑ c ∈ live t,(a t c)^2*(1-p)^(block t c).card*(1-(1-p)^(block t c).card) := by
  rw [average_by_record p R (fun t x => (responseRow p (live t) (block t) (a t) x)^2)]
  apply sum_congr rfl; intro t _
  rw [unread_factorization _ _ hp h1 _ (fun x y agree => by
    rw [responseRow_unread _ _ _ _ (free t) x y agree])]
  exact congrArg _ (fresh_row_second (live t) (block t) (off t) (a t) hp h1)

/-- Padded stopped sum. Off-diagonal products cancel once, with no
    independence requirement between successive adaptive increments. -/
theorem stopped_second_moment (k : ℕ) (p : ι → ℝ) (D : Fin k → Bits ι → ℝ)
    (orth : ∀ i j : Fin k,i<j → GTAll.Revealment.expect p (fun b => D i b*D j b)=0) :
    GTAll.Revealment.expect p (fun b => (∑ i,D i b)^2) =
      ∑ i,GTAll.Revealment.expect p (fun b => (D i b)^2) := by
  have expand (b : Bits ι) : (∑ i,D i b)^2=∑ i,∑ j,D i b*D j b := by
    rw [sq,sum_mul]
    apply sum_congr rfl; intro i _; rw [mul_sum]
  simp_rw [expand]
  rw [GTAll.Service.finite_expect_sum]
  apply sum_congr rfl; intro i _
  rw [GTAll.Service.finite_expect_sum]
  rw [sum_eq_single i]
  · simp [sq]
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · simpa only [mul_comm] using orth j i lt
    · exact orth i j gt
  · simp

end GTAll.Energy
