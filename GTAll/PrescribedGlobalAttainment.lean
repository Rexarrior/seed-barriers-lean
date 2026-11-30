import GTAll.PrescribedBrownianSurvivalUpper
namespace GTAll.Prescribed
open Filter Topology Set Real MeasureTheory

/-- On a continuous subquadratic path the parabolic minimum is attained,
and every sufficiently large integer horizon already gives its exact
value. The cutoff may depend on the path and on the drift. -/
theorem global_parabolic_minimum_attained (f : ℝ → ℝ) (x ℓ : ℝ)
    (ct : ContinuousOn f (Ici 0))
    (tail : Tendsto (fun t : ℝ => f t/t^2) atTop (𝓝 0)) :
    let g (t : ℝ) := x+f t-ℓ*t+t^2/2
    ∃ N : ℕ,∃ u∈Icc (0:ℝ) N, (∀ s∈Ici 0,g u≤g s) ∧
      sInf (g '' Ici 0)=g u ∧ ∀ k : ℕ,N≤k → sInf (g '' Icc 0 (k:ℝ))=g u := by
  intro g
  obtain ⟨T,hT⟩ := eventually_atTop.mp (tail.eventually (lt_mem_nhds (show -(1/4:ℝ)<0 by norm_num)))
  obtain ⟨N,hN⟩ := exists_nat_ge (max T (max (8*|ℓ|) (8*(|f 0|+1))))
  have room (s : ℝ) (hs : (N:ℝ)≤s) : g 0≤g s := by
    have t := (le_max_left _ _).trans (hN.trans hs)
    have all := (le_max_right T _).trans (hN.trans hs)
    have slope : 8*|ℓ|≤s := (le_max_left _ _).trans all
    have start : 8*(|f 0|+1)≤s := (le_max_right _ _).trans all
    have sp : 0<s := by linarith only [start,abs_nonneg (f 0)]
    have bound := (lt_div_iff₀ (sq_pos_of_pos sp)).mp (hT s t)
    have p₁ := mul_le_mul_of_nonneg_right slope sp.le
    have p₂ := mul_le_mul_of_nonneg_right (le_abs_self ℓ) sp.le
    have s1 : 1≤s := by linarith only [start,abs_nonneg (f 0)]
    have sq := mul_le_mul_of_nonneg_left s1 sp.le
    dsimp only [g]
    nlinarith only [bound,p₁,p₂,start,sq,le_abs_self (f 0)]
  have cont : ContinuousOn g (Icc 0 (N:ℝ)) := by
    have restricted := ct.mono (show Icc (0:ℝ) N ⊆ Ici 0 from fun _ h => h.1)
    exact ((continuousOn_const.add restricted).sub (continuous_const.mul continuous_id).continuousOn).add
      ((continuous_id.pow 2).div_const 2).continuousOn
  have zero : (0:ℝ)∈Icc 0 (N:ℝ) := ⟨le_rfl,Nat.cast_nonneg _⟩
  obtain ⟨u,um,mini⟩ := isCompact_Icc.exists_isMinOn ⟨0,zero⟩ cont
  have best (s : ℝ) (hs : 0≤s) : g u≤g s := by
    rcases le_total s (N:ℝ) with a|a
    · exact mini ⟨hs,a⟩
    · exact (mini zero).trans (room s a)
  have eq (S : Set ℝ) (us : u∈S) (inc : S⊆Ici 0) : sInf (g '' S)=g u := by
    have lb : g u∈lowerBounds (g '' S) := by
      rintro _ ⟨s,hs,rfl⟩
      exact best s (inc hs)
    exact le_antisymm (csInf_le ⟨g u,lb⟩ ⟨u,us,rfl⟩) (le_csInf ⟨g u,u,us,rfl⟩ lb)
  refine ⟨N,u,um,best,eq _ um.1 Subset.rfl,?_⟩
  intro k h
  exact eq _ ⟨um.1,um.2.trans (Nat.cast_le.mpr h)⟩ (fun _ hs => hs.1)

/-- The global minimum has no atom at zero as soon as each integer
compact minimum has no such atom. Attainment supplies the countable
cover, even when continuity and growth hold only almost surely. -/
theorem parabolic_global_zero_from_compacts {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ → Ω → ℝ) (x ℓ : ℝ)
    (paths : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0) ∧
      Tendsto (fun t => B t ω/t^2) atTop (𝓝 0))
    (compacts : ∀ k : ℕ,P {ω | sInf ((fun t : ℝ => x+B t ω-ℓ*t+t^2/2) '' Icc 0 ((k:ℝ)+1))=0}=0) :
    P {ω | sInf ((fun t : ℝ => x+B t ω-ℓ*t+t^2/2) '' Ici 0)=0}=0 := by
  have avoid (k : ℕ) : ∀ᵐ ω ∂P,sInf ((fun t : ℝ => x+B t ω-ℓ*t+t^2/2) '' Icc 0 ((k:ℝ)+1))≠0 := by
    rw [ae_iff]
    simpa only [not_not] using compacts k
  have good : ∀ᵐ ω ∂P,∀ k : ℕ,sInf ((fun t : ℝ => x+B t ω-ℓ*t+t^2/2) '' Icc 0 ((k:ℝ)+1))≠0 :=
    ae_all_iff.mpr avoid
  have all : ∀ᵐ ω ∂P,sInf ((fun t : ℝ => x+B t ω-ℓ*t+t^2/2) '' Ici 0)≠0 := by
    filter_upwards [paths,good] with ω p tested
    obtain ⟨N,u,_,_,glob,finite⟩ := global_parabolic_minimum_attained (fun t => B t ω) x ℓ p.1 p.2
    have force := finite (N+1) (by omega)
    rw [Nat.cast_add_one] at force
    exact fun hit => tested N (force.trans (glob.symm.trans hit))
  simpa only [not_not] using ae_iff.mp all
end GTAll.Prescribed
