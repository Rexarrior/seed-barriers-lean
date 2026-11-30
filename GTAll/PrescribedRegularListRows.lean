import GTAll.PrescribedRegularClosureAllowance
import GTAll.PrescribedGaussianNearFull
namespace GTAll.Prescribed
open Filter Topology Real Finset

theorem regular_list_rows (D : ℕ → ℕ) (dg : Tendsto (fun n => (D n:ℝ)) atTop atTop) :
    ∀ᶠ n in atTop,(∀ _ : Fin n,0<D n) ∧ mean (fun _ : Fin n => (D n:ℝ))=D n ∧
      ∀ _ : Fin n,|(D n:ℝ)-D n|≤0*sqrt (D n) := by
  filter_upwards [dg.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n dp hn
  refine ⟨fun _ => by exact_mod_cast dp,?_,fun _ => by simp⟩
  have nz : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [mean,nz]
end GTAll.Prescribed
