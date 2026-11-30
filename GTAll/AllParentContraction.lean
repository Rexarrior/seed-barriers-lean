import GTAll.ServiceMoments

namespace GTAll.Service

open Finset GTAll.Revealment GTAll.Energy
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

noncomputable def gain (M : Model V C) (p : ℝ) : ℝ :=
  ∑ u ∈ M.slow,((M.massCap-1).choose (M.threshold u-1):ℝ)*p^(M.threshold u)

noncomputable def u₀ (M : Model V C) (p : ℝ) : ℝ := p * ∑ c : C,((members M c).card:ℝ)^2

theorem component_partition (M : Model V C) (partition : ∀ v,M.component v=none ↔ v∈M.slow)
    (a : V → ℝ) :
    ∑ c : C,∑ v ∈ members M c,a v = ∑ v ∈ univ \ M.slow,a v := by
  simp only [members,sum_filter]
  rw [sum_comm]
  have branch (v : V) : (∑ c : C,if M.component v=some c then a v else 0) =
      if v ∈ M.slow then 0 else a v := by
    cases eq : M.component v with
    | none => simp [eq,(partition v).mp eq]
    | some c =>
      have notSlow : v ∉ M.slow := fun h => (by simpa [eq] using (partition v).mpr h : False)
      simp [eq,notSlow]
  simp_rw [branch]
  rw [show univ \ M.slow = univ.filter (fun v => v ∉ M.slow) from by ext v; simp,sum_filter]
  simp

/-- Contraction over all completing parents, on the product of the original
    edge indicators. Maxima range over deterministic deletions *after* averaging.
    The same simulation accepts a fixed finite deadline or no deadline. -/
theorem all_parent_contraction (M : Model V C) (g : Geometry M)
    (partition : ∀ v,M.component v=none ↔ v∈M.slow)
    (threshold : ∀ v∈M.slow,2≤M.threshold v) (bpos : 0<M.massCap)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ t ∈ order,M.component t.2=some t.1) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let AF := maxExpected p (F M order)
    let AL := maxExpected p (L M order)
    let U := u₀ M p
    let G := gain M p
    AF ≤ U * (M.serviceCap + AL) ∧ AL ≤ M.massCap * G + G*(AF+AL) ∧
    (0 < 1-(1+U)*G →
      let bound := G*(M.massCap+U*M.serviceCap)/(1-(1+U)*G)
      AL ≤ bound ∧ AF ≤ U*(M.serviceCap+bound)) := by
  let AF := maxExpected p (F M order)
  let AL := maxExpected p (L M order)
  let U := u₀ M p
  let G := gain M p
  have fast : AF ≤ U*(M.serviceCap + AL) := by
    apply (sup'_le_iff _ _).mpr
    intro T _
    let f (c : C) (x : Edges V) := ∑ v ∈ members M c,(scoreAt (finalHistory M order T x) v:ℝ)
    have id (x : Edges V) : F M order T x = ∑ c,f c x := by
      simpa [F,ordinaryTotal,f,Nat.cast_sum] using
        (component_partition M partition (fun v => (scoreAt (finalHistory M order T x) v:ℝ))).symm
    rw [show F M order T = _ from funext id,finite_expect_sum]
    exact sum_component_gains (fun c => (members M c).card) _
      (fun c => original_component_moment M g order uniq fixed T c hp h1)
  have slow : AL ≤ M.massCap*G + G*(AF+AL) := by
    apply (sup'_le_iff _ _).mpr
    intro T _
    let k (u : V) := M.threshold u-1
    have ks (u : V) (hu : u∈M.slow) : k u+1=M.threshold u := by
      have := threshold u hu
      dsimp [k]
      omega
    let f (u : V) (x : Edges V) := (scoreAt (finalHistory M order T x) u:ℝ)
    have eq (x : Edges V) : L M order T x = ∑ u ∈ M.slow,f u x := by simp [L,slowTotal,f]
    rw [show L M order T = _ from funext eq,finite_expect_sum]
    have bound := sum_parent_gains bpos M.slow k (fun u => GTAll.Revealment.expect (fun _ => p) (f u))
      (A:=AF+AL) (p:=p) (fun u hu => original_parent_moment M g order uniq fixed T u hu (k u) (ks u hu).symm hp h1)
    have gainEq : (∑ u ∈ M.slow,((M.massCap-1).choose (k u):ℝ)*p^(k u+1)) = G :=
      sum_congr rfl (fun u hu => by rw [ks u hu])
    simpa only [gainEq] using bound
  have G0 : 0 ≤ G := sum_nonneg (fun u _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le _))
  have U0 : 0 ≤ U := mul_nonneg hp.le (sum_nonneg (fun c _ => sq_nonneg _))
  exact ⟨fast,slow,fun he => contraction_conclusion U M.serviceCap M.massCap G AF AL U0 G0 fast slow he⟩

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem gain_grouped (M : Model V C) (p : ℝ) :
    gain M p = ∑ r ∈ M.slow.image M.threshold,
      ((M.slow.filter (fun v => M.threshold v=r)).card:ℝ) * ((M.massCap-1).choose (r-1):ℝ)*p^r :=
  gain_by_threshold M.slow M.threshold M.massCap p

end GTAll.Service
