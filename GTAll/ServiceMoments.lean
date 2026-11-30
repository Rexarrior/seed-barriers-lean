import GTAll.ServiceFastTarget

namespace GTAll.Service

open Finset GTAll.Revealment GTAll.Energy
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

private theorem expect_add {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (f g : Bits ι → ℝ) :
    GTAll.Revealment.expect p (fun x => f x+g x) =
      GTAll.Revealment.expect p f + GTAll.Revealment.expect p g := by
  simp [GTAll.Revealment.expect,mul_add,sum_add_distrib]

theorem finite_expect_sum {ι A : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (s : Finset A)
    (f : A → Bits ι → ℝ) :
    GTAll.Revealment.expect p (fun x => ∑ a ∈ s,f a x) =
      ∑ a ∈ s,GTAll.Revealment.expect p (f a) := by
  simp only [GTAll.Revealment.expect,mul_sum]
  exact sum_comm

theorem original_parent_moment (M : Model V C) (g : Geometry M) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ t ∈ order,M.component t.2=some t.1)
    (T : Deletion V C) (u : V) (hu : u ∈ M.slow) (k : ℕ) (r : M.threshold u=k+1)
    {p : ℝ} (hp : 0<p) (h1 : p<1) :
    GTAll.Revealment.expect (fun _ => p) (fun x => (scoreAt (finalHistory M order T x) u:ℝ)) ≤
      ((k+1:ℕ):ℝ)*M.massCap.choose (k+1)*p^(k+1) +
        ((M.massCap-1).choose k*p^(k+1)) * (maxExpected p (F M order)+maxExpected p (L M order)) := by
  let D := delSlow T u
  let J := incident ({u}:Finset V)
  let P (x : Edges V) := labels (candidates M order D x)
  let a (x : Edges V) (v : V) : ℝ := scoreAt (candidates M order D x) v
  have he (x : Edges V) (v : V) (_ : v ∈ P x) : edgeAt u v ∈ J :=
    mem_filter.mpr ⟨mem_univ _,u,mem_singleton_self _,Sym2.mem_mk_left _ _⟩
  have cost := incident_parent_cap (edgeAt u) J P a k M.massCap he
    (fun x => (prefix_budget M order D x).1) (fun _ _ _ => Nat.cast_nonneg _) hp h1
  have dom := expect_mono (fun _ : Sym2 V => p) (fun _ => ⟨hp,h1⟩)
    (fun x => slow_target_score M g order uniq fixed T x u hu k r)
  apply dom.trans (cost.trans _)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sub : ({u}:Finset V) ⊆ removed M D := by rw [removed_slow M T u hu]; exact subset_union_right
  calc
    _ ≤ GTAll.Revealment.expect (fun _ => p) (fun x => F M order D x + L M order D x) := by
      apply expect_mono _ (fun _ => ⟨hp,h1⟩)
      intro x
      have eq : candidates M order D (exterior J x) = candidates M order D x := by
        unfold candidates
        rw [simulation_external M order D {u} sub x]
      simpa only [P,a,eq] using (prefix_budget M order D x).2
    _ ≤ _ := by
      rw [expect_add]
      exact add_le_add (score_expect_bound p (F M order) D) (score_expect_bound p (L M order) D)

theorem original_component_moment (M : Model V C) (g : Geometry M) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ t ∈ order,M.component t.2=some t.1)
    (T : Deletion V C) (c : C) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    GTAll.Revealment.expect (fun _ => p) (fun x => ∑ v ∈ members M c,(scoreAt (finalHistory M order T x) v:ℝ)) ≤
      p*((members M c).card:ℝ)^2*(M.serviceCap + maxExpected p (L M order)) := by
  let D := delFast T c
  let Z := members M c
  let J := incident Z
  let U (x : Edges V) := sources M order D x
  let a (x : Edges V) (u : V) : ℝ := scoreAt (finalHistory M order D x) u
  have he (x : Edges V) (u : V) (_ : u ∈ U x) (v : V) (hv : v ∈ Z) : s(u,v) ∈ J :=
    mem_filter.mpr ⟨mem_univ _,v,hv,Sym2.mem_mk_right _ _⟩
  have cost := incident_component_cap (fun u v : V => s(u,v)) J U Z a M.serviceCap
    he (fun x => (source_budget M order D x).1) hp h1
  have dom := expect_mono (fun _ : Sym2 V => p) (fun _ => ⟨hp,h1⟩)
    (fun x => sum_le_sum (s:=Z) (fun v hv =>
      ordinary_target_score M g order uniq fixed T x v c (mem_filter.mp hv).2))
  simp only [sum_const,nsmul_eq_mul] at dom
  apply dom.trans (cost.trans _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  have sub : Z ⊆ removed M D := by rw [removed_fast]; exact subset_union_right
  apply le_trans _ (score_expect_bound p (L M order) D)
  apply expect_mono _ (fun _ => ⟨hp,h1⟩)
  intro x
  have eq := simulation_external M order D Z sub x
  have hb := (source_budget M order D (exterior J x)).2
  have id : L M order D (exterior J x) = L M order D x := by unfold L finalHistory; rw [show simulation M order D (exterior J x) = simulation M order D x from eq]
  exact hb.trans_eq id

end GTAll.Service
