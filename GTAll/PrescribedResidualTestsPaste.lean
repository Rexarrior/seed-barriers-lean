import GTAll.PrescribedResidualFillerRoom
namespace GTAll.Prescribed
open Filter Topology Set Real MeasureTheory

def residualTest {n : ℕ} (r : WindowPopulation n) (β κ : ℝ) (t : ℕ) (u : ℝ) : Prop :=
  0<u ∧ ⌈κ*n⌉₊≤t ∧ t≤⌈(n:ℝ)-n*binomialDeficiency r.degree β r.law-n*u⌉₊

/-- Extend the terminal targets and paid allowances on every skipped
population size. Selected sizes keep exactly their original test, tolerance
and graphical list. -/
theorem paste_graphical_residual_tests (φ : ℕ → ℕ) (inc : StrictMono φ)
    (r p : ∀ n,WindowPopulation n) (keep : ∀ i,p (φ i)=r (φ i))
    (c C q β κ : ℝ) (bp : 0<β) (bu : β<1) (kq : κ<q)
    (pg : Tendsto (fun n => (p n).d) atTop atTop)
    (ps : Tendsto (fun n : ℕ => (p n).d^4/n) atTop (𝓝 0)) (pv : ∀ᶠ n in atTop,(p n).valid c C q)
    (t : ℕ → ℕ) (u : ℕ → ℝ) (paid : Tendsto (fun n : ℕ => (n:ℝ)*(u n)^2/(r n).d^2) atTop atTop)
    (room : ∀ᶠ n in atTop,residualTest (r n) β κ (t n) (u n)) :
    ∃ a : ℕ → ℕ,∃ e : ℕ → ℝ,(∀ i,a (φ i)=t (φ i) ∧ e (φ i)=u (φ i)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)*(e n)^2/(p n).d^2) atTop atTop ∧
      (∀ᶠ n in atTop,residualTest (p n) β κ (a n) (e n)) := by
  classical
  let h := (q-κ)/4
  let a (n : ℕ) := if n∈range φ then t n else ⌈κ*n⌉₊
  let e (n : ℕ) := if n∈range φ then u n else h
  obtain ⟨hp,fp,fr⟩ := valid_population_baseline_room p c C q β κ bp bu kq pg ps pv
  refine ⟨a,e,(fun i => ⟨if_pos (mem_range_self i),if_pos (mem_range_self i)⟩),?_,?_⟩
  · have paid' := pasted_population_limit atTop φ inc (fun n : ℕ => (n:ℝ)*(u n)^2/(r n).d^2)
      (fun n : ℕ => (n:ℝ)*h^2/(p n).d^2) (paid.comp inc.tendsto_atTop) fp
    apply paid'.congr
    intro n
    by_cases cut : n∈range φ
    · obtain ⟨i,rfl⟩ := cut
      simp only [e,if_pos (mem_range_self i),keep]
    · simp only [e,if_neg cut]
  · filter_upwards [room,fr] with n good fill
    by_cases cut : n∈range φ
    · obtain ⟨i,rfl⟩ := cut
      simpa only [a,e,if_pos (mem_range_self i),keep] using good
    · simpa only [a,e,if_neg cut,residualTest] using And.intro hp (And.intro (le_refl ⌈κ*n⌉₊) fill)
end GTAll.Prescribed
