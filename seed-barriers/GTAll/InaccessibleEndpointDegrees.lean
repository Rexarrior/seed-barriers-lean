import GTAll.InducedGraphEvents
import GTAll.AnnealedBernsteinRank
namespace GTAll.Quenched
open Set Finset MeasureTheory Filter Topology Real GTAll.Marks GTAll.ERCenter
open Classical

/-- The genuine degree marginal on the unpadded unordered-pair graph. -/
theorem unordered_vertex_degree_law (n : ℕ) (v : Fin n)
    (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : PairIndex (Fin n) => μ)).map
      (fun b => Nat.card ((graphOfPairs b).neighborSet v))=binomLaw {u : Fin n // u≠v} μ := by
  let I := {u : Fin n // u≠v}
  let e : I ↪ PairIndex (Fin n) :=
    ⟨fun u => ⟨s(v,u.val), fun h => u.property (Sym2.mk_isDiag_iff.mp h).symm⟩,by
      intro x y h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h | h
      · exact Subtype.ext h.2
      · exact (y.property h.1.symm).elim⟩
  let pick (b : PairIndex (Fin n) → Bool) (u : I) := b (e u)
  let cnt (w : I → Bool) := (univ.filter (fun u => w u=true)).card
  have good (b : PairIndex (Fin n) → Bool) :
      Nat.card ((graphOfPairs b).neighborSet v)=cnt (pick b) := by
    let φ : (graphOfPairs b).neighborSet v ≃ {y : I // pick b y=true} :=
      ⟨fun y => ⟨⟨y.val, ((show (graphOfPairs b).Adj v y.val from y.property).ne.symm)⟩,y.property.choose_spec⟩,
       fun y => ⟨y.val.val,⟨y.val.property.symm,y.property⟩⟩, fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr φ,Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  simp_rw [good]
  change (Measure.pi _).map (cnt ∘ pick)=(Measure.pi _).map cnt
  rw [←Measure.map_map (measurable_of_countable cnt) (measurable_of_countable pick)]
  rw [show (Measure.pi (fun _ : PairIndex (Fin n) => μ)).map pick=Measure.pi (fun _ : I => μ) from independent_subset μ e]

/-- Simultaneous degree lower bound for the actual independent-edge graph.
No independence between the degrees is used. -/
theorem unordered_minimum_degree_lower (n : ℕ) (hn : 4≤n) {d : ℝ} (dp : 0<d)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (edge : μ.real {true}=d/n) :
    (Measure.pi (fun _ : PairIndex (Fin n) => μ)).real
      {b | ∃ v : Fin n,(Nat.card ((graphOfPairs b).neighborSet v):ℝ)<d/2}≤
      n*(2*exp (-d/48)) := by
  let Q := Measure.pi (fun _ : PairIndex (Fin n) => μ)
  let B (v : Fin n) := {b : PairIndex (Fin n) → Bool | (Nat.card ((graphOfPairs b).neighborSet v):ℝ)<d/2}
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have n4 : (4:ℝ)≤n := by exact_mod_cast hn
  let p := μ.real {true}
  have pn : 0≤p := measureReal_nonneg
  have pu : p≤1 := measureReal_le_one
  have identity : (n:ℝ)*p=d := by dsimp [p]; rw [edge]; field_simp
  have small : p≤d/4 := by dsimp [p]; rw [edge]; exact div_le_div_of_nonneg_left dp.le (by norm_num) n4
  have each (v : Fin n) : Q.real (B v)≤2*exp (-d/48) := by
    let I := {u : Fin n // u≠v}
    haveI : IsProbabilityMeasure (binomLaw I μ) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
    let m : ℝ := Fintype.card I
    have size : Fintype.card I=n-1 := by simp [I,Fintype.card_subtype_compl]
    have castSize : m=(n:ℝ)-1 := by dsimp only [m]; rw [size,Nat.cast_sub (by omega),Nat.cast_one]
    have average : m*p=d-p := by rw [castSize,sub_mul,one_mul,identity]
    let e := d/4
    have ep : 0<e := by dsimp [e]; positivity
    let K (b : PairIndex (Fin n) → Bool) := Nat.card ((graphOfPairs b).neighborSet v)
    have law : Q.map K=binomLaw I μ := unordered_vertex_degree_law n v μ
    change Q.real (K ⁻¹' {k : ℕ | (k:ℝ)<d/2})≤_
    rw [←map_measureReal_apply (measurable_of_countable K) MeasurableSet.of_discrete,law]
    apply (measureReal_mono (s₂:={k : ℕ | e≤|(k:ℝ)-m*p|}) ?_).trans ((binomial_count_tail I μ ep).trans ?_)
    · intro k hk
      change (k:ℝ)<d/2 at hk
      change e≤|(k:ℝ)-m*p|
      rw [average]
      exact (show e≤ -((k:ℝ)-(d-p)) by dsimp [e]; linarith only [small,hk]).trans (neg_le_abs _)
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      let den := 2*(m*p*(1-p)+e/3)
      have mn : 0≤m := Nat.cast_nonneg _
      have nn : 0≤1-p := sub_nonneg.mpr pu
      have pos : 0<den := by dsimp [den]; positivity
      have bound : den≤3*d := by
        have vv := mul_le_mul_of_nonneg_left (sub_le_self 1 pn) (mul_nonneg mn pn)
        dsimp only [den,e]; rw [average] at vv ⊢
        linarith only [vv,pn,dp]
      change -(e^2)/den≤ -d/48
      apply (div_le_iff₀ pos).mpr
      dsimp [e]; nlinarith only [mul_le_mul_of_nonneg_left bound dp.le]
  change Q.real {b | ∃ v,b∈B v}≤_
  rw [show {b | ∃ v,b∈B v}=⋃ v,B v by ext; simp]
  exact (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun v _ => each v)).trans_eq (by simp [nsmul_eq_mul]))

/-- The degree obstruction in the example goes to zero when d=(log n)^2. -/
theorem logarithmic_graph_minimum_degree (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (edge : ∀ᶠ n : ℕ in atTop,(μ n).real {true}=(log n)^2/n) :
    Tendsto (fun n : ℕ => (Measure.pi (fun _ : PairIndex (Fin n) => μ n)).real
      {b | ∃ v : Fin n,(Nat.card ((graphOfPairs b).neighborSet v):ℝ)<(log n)^2/2}) atTop (𝓝 0) := by
  have logs := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (.of_forall (fun _ => measureReal_nonneg)) _ (show Tendsto (fun n : ℕ => 2*(n:ℝ)⁻¹) atTop (𝓝 0) by simpa using inv.const_mul 2)
  filter_upwards [eventually_ge_atTop (4:ℕ),logs.eventually_ge_atTop 96,edge] with n hn hl he
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  change (96:ℝ)≤log (n:ℝ) at hl
  have lp : 0<log (n:ℝ) := by linarith only [hl]
  apply (unordered_minimum_degree_lower n hn (sq_pos_of_pos lp) (μ n) he).trans
  have order : -(log (n:ℝ))^2/48≤ -log (n:ℝ)+ -log (n:ℝ) := by nlinarith only [mul_nonneg lp.le (sub_nonneg.mpr hl)]
  have ex := exp_le_exp.mpr order
  rw [exp_add,exp_neg,exp_log np] at ex
  calc (n:ℝ)*(2*exp (-(log (n:ℝ))^2/48)) ≤ (n:ℝ)*(2*((n:ℝ)⁻¹*(n:ℝ)⁻¹)) := by gcongr
       _ = 2*(n:ℝ)⁻¹ := by field_simp;ring
end GTAll.Quenched
