import GTAll.WindowThresholdImmunity
import GTAll.EndpointCounts
import GTAll.PrescribedBrownianUnits
namespace GTAll.ERCenter
open MeasureTheory Finset GTAll.Endpoints Filter Topology Real Set
open Classical

theorem immutable_graph_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n → ℕ) (S : Finset (Fin n)) :
    (closure G r S).card≤S.card+(univ.filter (fun i => r i<n)).card := by
  apply (card_le_card (t:=S∪(univ.filter (fun i => r i<n))) ?_).trans (card_union_le ..)
  intro i active
  by_cases hi : r i<n
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
  · have deg : G.degree i<n := by simpa only [Fintype.card_fin] using G.degree_lt_card_verts i
    exact mem_union_left _ ((high_threshold_iff_seed G r S i (deg.trans_le (le_of_not_gt hi))).mp active)

/-- One threshold array simultaneously controls every graph and all seed sets of
size at most a. Thus graph or seed dependence cannot weaken this upper estimate. -/
theorem immutable_all_graphs_upper {n : ℕ} [Nonempty (Fin n)] (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (a : ℕ) {e : ℝ} (ep : 0<e) :
    (Measure.pi fun _ : Fin n => ν).real {r | ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
      S.card≤a ∧ (a:ℝ)+n*ν.real (Set.Iio n)+e ≤(closure G r S).card} ≤ exp (-2*e^2/n) := by
  let f (_ : Fin n) (z : ℕ) := decide (z<n)
  have price := endpoint_upper (fun _ : Fin n => ν) f (fun _ => measurable_of_countable _) ep
  rw [Fintype.card_fin] at price
  apply (measureReal_mono (μ:=Measure.pi fun _ : Fin n => ν) ?_).trans price
  rintro r ⟨G,S,card,large⟩
  have b := immutable_graph_card G r S
  have rb : ((closure G r S).card:ℝ)≤(a:ℝ)+(univ.filter (fun i => r i<n)).card :=
    by exact_mod_cast b.trans (Nat.add_le_add_right card _)
  have cnt : countTrue f r=((univ.filter (fun i => r i<n)).card:ℝ) := by simp [countTrue,f,Finset.sum_boole]
  have mean : expectedCount (fun _ : Fin n => ν) f=(n:ℝ)*ν.real (Set.Iio n) := by
    dsimp only [expectedCount,f];simp [Set.Iio,Set.setOf_app_iff]
  change e≤countTrue f r-expectedCount (fun _ : Fin n => ν) f
  rw [cnt,mean];linarith only [rb,large]

theorem immutable_atom_below_order {n : ℕ} (hn : 2<n) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (support : ∀ᵐ z ∂ν,z=1 ∨ z=2 ∨ z=n) :
    ν.real (Set.Iio n)=ν.real {1}+ν.real {2} := by
  let T : Set ℕ := {1}∪{2}
  have eq : Set.Iio n =ᵐ[ν] T := by
    filter_upwards [support] with z hz
    apply propext;change (z<n ↔ z=1 ∨ z=2);omega
  rw [measureReal_congr eq,show T=(({1}:Set ℕ)∪{2}) from rfl,measureReal_union (by simp) (measurableSet_singleton _)]

/-- For the printed law on {1,2,n}, the upper tail above q vanishes uniformly
over the entire family of simple graphs and admissible seed sets. -/
theorem immutable_stable_upper_limit {q c : ℝ} (cn : 0≤c) (d : ℕ → ℝ) (dg : Tendsto d atTop atTop)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (a : ℕ → ℕ)
    (thin : Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (𝓝 0))
    (laws : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n ∧ (ν n).real {2}=q ∧
      (∀ᵐ z ∂ν n,z=1 ∨ z=2 ∨ z=n)) :
    ∀ ε>0,Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν n).real
      {r | ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),S.card≤a n ∧
        q+ε≤((closure G r S).card:ℝ)/n}) atTop (𝓝 0) := by
  intro ε ep
  let θ := ε/3
  have tp : 0<θ := by dsimp [θ];positivity
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have grow : Tendsto (fun n : ℕ => (2*θ^2)*(n:ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have lim := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  apply squeeze_zero' (.of_forall (fun _ => measureReal_nonneg)) _ lim
  filter_upwards [laws,thin.eventually (gt_mem_nhds tp),inv.eventually (gt_mem_nhds tp),
      eventually_gt_atTop (2:ℕ),dg.eventually_gt_atTop 0] with n z tiny small hn dp
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have atoms := immutable_atom_below_order hn (ν n) z.2.2
  rw [z.1,z.2.1] at atoms
  have one : (1-c/d n)/d n≤θ := by
    apply (div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg cn dp.le)) dp.le).trans
    simpa only [one_div,Function.comp_apply] using small.le
  apply (measureReal_mono (μ:=Measure.pi fun _ : Fin n => ν n) ?_).trans
    ((immutable_all_graphs_upper (ν n) (a n) (mul_pos tp np)).trans_eq ?_)
  · rintro r ⟨G,S,ca,high⟩
    refine ⟨G,S,ca,?_⟩
    have ah := (div_lt_iff₀ np).mp tiny
    have hit := (le_div_iff₀ np).mp high
    rw [atoms]
    dsimp only [θ] at *
    linarith only [ah,hit,mul_le_mul_of_nonneg_left one np.le]
  · change exp (-2*(θ*n)^2/n)=exp (-(2*θ^2*(n:ℝ)))
    congr 1;field_simp;ring
end GTAll.ERCenter
