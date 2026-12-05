import GTAll.ServiceEntryBound
import GTAll.ExceptionalCost

namespace GTAll.Energy

open Finset GTAll.Revealment
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem expect_pull (p : ι → ℝ) (c : ℝ) (f : Bits ι → ℝ) :
    GTAll.Revealment.expect p (fun x => c*f x)=c*GTAll.Revealment.expect p f := by
  simp only [GTAll.Revealment.expect,mul_sum]
  apply sum_congr rfl
  intro b _
  ring

/-- The cost of forcing a single edge on is counted by inserting the actual
    original edge in the full product expectation. The integrand is arbitrary. -/
theorem force_present {p : ℝ} (hp : 0<p) (h1 : p<1) (i : ι) (f : Bits ι → ℝ) :
    p*GTAll.Revealment.expect (fun _ => p) (fun x => f (Function.update x i true)) =
      GTAll.Revealment.expect (fun _ => p) (fun x => if x i then f x else 0) := by
  let J : Finset ι := {i}
  let g (b x : Bits ι) := f (Function.update b i true) * allPresent J x
  have upd (b : Bits ι) : Function.update (GTAll.Energy.exterior J b) i true =
      Function.update b i true := by
    funext j
    by_cases z : j=i
    · subst j; simp
    · simp [Function.update_of_ne z,GTAll.Energy.exterior,splice,J,z]
  have loc (b x y : Bits ι) (same : ∀ j ∈ J,x j=y j) : g b x=g b y := by
    simp [g,allPresent,J,same i (mem_singleton_self _)]
  have eq := integrate_incident J (fun _ => p) (fun _ => ⟨hp,h1⟩) g loc
  have self (x : Bits ι) : g (GTAll.Energy.exterior J x) x = if x i then f x else 0 := by
    by_cases xi : x i=true
    · have id : Function.update x i true=x := by simpa only [←xi] using Function.update_eq_self i x
      simp [g,upd,allPresent,J,xi,id]
    · simp [g,allPresent,J,xi]
  have avg (b : Bits ι) : GTAll.Revealment.expect (fun _ => p) (g (GTAll.Energy.exterior J b)) =
      p*f (Function.update b i true) := by
    change GTAll.Revealment.expect (fun _ => p) (fun x => f (Function.update (exterior J b) i true) * allPresent J x) = _
    rw [upd,expect_pull,integral_allPresent]
    simp [J,mul_comm]
  rw [←expect_pull]
  simpa only [self,avg] using eq.symm

/-- Conditional on the bit configuration, the failure probability may already
    average an arbitrary independent delay vector. One physical cap bound gives
    the manuscript's forced-coordinate cost simultaneously over the whole cube. -/
theorem forced_exceptional_cost {p η : ℝ} (hp : 0<p) (h1 : p<1) (n : ℕ) (edges : Finset ι)
    (hcount : 2*(edges.card:ℝ) ≤ (n:ℝ)^2) (fail : Bits ι → ℝ) (nonneg : ∀ b,0 ≤ fail b)
    (budget : GTAll.Revealment.expect (fun _ => p) fail ≤ η) :
    ∑ i ∈ edges,4*(p*(1-p))*GTAll.Revealment.expect (fun _ => p)
      (fun b => fail (Function.update b i true)) ≤ 2*(n:ℝ)^2*η := by
  have η0 : 0≤η := (sum_nonneg (fun b _ => mul_nonneg
    (mass_nonnegative (fun _ => p) (fun _ => ⟨hp,h1⟩) b) (nonneg b))).trans budget
  apply exceptionalCost edges p η n _ hp.le h1.le η0 _ hcount
  intro i _
  rw [force_present hp h1]
  exact (expect_mono _ (fun _ => ⟨hp,h1⟩) (fun x => by split <;> first | exact le_rfl | exact nonneg x)).trans budget

/-- The sum of the forced positive-edge counts is budgeted by the score
    statistic of the same physical upper graph whenever its witnesses cover
    the vertices absent in the corresponding lower process. -/
theorem integrate_witness_cost {p : ℝ} (hp : 0<p) (h1 : p<1) (edges : Finset ι)
    (J : ι → Bits ι → ℝ) (L : Bits ι → ℝ)
    (charged : ∀ x,(∑ i ∈ edges,if x i then J i x else 0) ≤ L x) :
    (∑ i ∈ edges,p*(1-p)*GTAll.Revealment.expect (fun _ => p)
      (fun x => J i (Function.update x i true))) ≤ (1-p)*GTAll.Revealment.expect (fun _ => p) L := by
  have rewrite (i : ι) : p*(1-p)*GTAll.Revealment.expect (fun _ => p) (fun x => J i (Function.update x i true)) =
      (1-p)*GTAll.Revealment.expect (fun _ => p) (fun x => if x i then J i x else 0) := by
    rw [mul_comm p (1-p),mul_assoc,force_present hp h1]
  simp_rw [rewrite]
  rw [←mul_sum,←GTAll.Service.finite_expect_sum]
  exact mul_le_mul_of_nonneg_left (expect_mono _ (fun _ => ⟨hp,h1⟩) charged) (sub_nonneg.mpr h1.le)

end GTAll.Energy
