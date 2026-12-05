import GTAll.TypedThreeAtomPopulation
namespace GTAll.TypedMargin
open Filter Topology Finset MeasureTheory Real GTAll.Prescribed GTAll.ERCenter
open Classical

private theorem falling_two_value (D : ℕ) (h : 1≤D) :
    ((D.descFactorial 2:ℕ):ℝ)=(D:ℝ)*(D-1) := by
  rw [Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,Nat.cast_sub h]; push_cast; ring

private theorem falling_three_value (D : ℕ) (h : 2≤D) :
    ((D.descFactorial 3:ℕ):ℝ)=(D:ℝ)*(D-1)*(D-2) := by
  rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub h,falling_two_value D (by omega)]; push_cast; ring

/-- Exact coefficients of the typed response on all 2m labelled vertices,
each with the actual three-atom law assigned to its degree class. -/
theorem equal_degree_class_actual_coefficients (m D : ℕ) (hm : 0<m) (hd : 3≤D) (q t : ℝ)
    (qn : 0≤q) :
    let d := (D:ℝ)
    let p := (1-1/d)/d
    let deg (i : Bool×Fin m) := if i.1 then D+1 else D-1
    let a (i : Bool×Fin m) := if i.1 then p+t/d else p-t/d
    let ν (i : Bool×Fin m) := thresholdThreeAtoms (a i) q
    let g (i : Bool×Fin m) := thresholdCDF (ν i)
    (∀ i,0≤a i ∧ a i+q≤1) →
    typedB deg d g=1-p*(d-1+1/d)-t*(2*d-1)/d^2 ∧
    typedK deg d g=(q-p)*(d^3-3*d^2+5*d-3)/d-3*t*(d-1)^2/d^2 := by
  intro d p deg a ν g valid
  haveI (i : Bool×Fin m) : IsProbabilityMeasure (ν i) := threshold_three_atoms_probability (valid i).1 qn (valid i).2
  have atoms i := threshold_three_atoms_masses (valid i).1 qn (valid i).2
  obtain ⟨bj,kj⟩ := weighted_atoms deg d ν (fun i => (atoms i).1)
  have mass1 (i) : (ν i).real {1}=a i := (atoms i).2.1
  have mass2 (i) : (ν i).real {2}=q := (atoms i).2.2.1
  have mpos : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have dpos : (D:ℝ)≠0 := by exact_mod_cast (show D≠0 by omega)
  have lo₂ := falling_two_value (D-1) (by omega)
  have hi₂ := falling_two_value (D+1) (by omega)
  have lo₃ := falling_three_value (D-1) (by omega)
  have hi₃ := falling_three_value (D+1) (by omega)
  change typedB deg d g=_ at bj
  change typedK deg d g=_ at kj
  rw [bj,kj]
  simp only [mass1,mass2,Fintype.sum_prod_type,Fintype.sum_bool,deg,a,Bool.false_eq_true,if_false,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,
    lo₂,hi₂,lo₃,hi₃,Nat.cast_sub (show 1≤D by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,d]
  constructor <;> field_simp <;> ring

/-- Both signed coefficients and their leading-barrier constants follow
along every diverging degree sequence, including oscillations in labels. -/
theorem equal_class_barrier_limits {d : ℕ → ℝ} (grow : Filter.Tendsto d Filter.atTop Filter.atTop)
    (q t : ℝ) (qp : 0<q) :
    let p n := (1-1/d n)/d n
    let b n := 1-p n*(d n-1+1/d n)-t*(2*d n-1)/(d n)^2
    let k n := (q-p n)*((d n)^3-3*(d n)^2+5*d n-3)/d n-3*t*(d n-1)^2/(d n)^2
    Filter.Tendsto (fun n => d n*b n) Filter.atTop (nhds (2-2*t)) ∧
    Filter.Tendsto (fun n => k n/(d n)^2) Filter.atTop (nhds q) ∧
    Filter.Tendsto (fun n => (d n)^4*((b n)^2/(2*k n))) Filter.atTop (nhds ((2-2*t)^2/(2*q))) := by
  intro p b k
  let h n := (d n)⁻¹
  have h0 : Filter.Tendsto h Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp grow
  have there := grow.eventually_gt_atTop 0
  have cn (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have base : Filter.Tendsto (fun n => 2-2*h n+(h n)^2-t*(2-h n)) Filter.atTop (nhds (2-2*t)) := by
    have row := ((((cn 2).sub (h0.const_mul 2)).add (h0.pow 2)).sub (((cn 2).sub h0).const_mul t))
    simpa [mul_comm t (2:ℝ)] using row
  have bk : Filter.Tendsto (fun n => d n*b n) Filter.atTop (nhds (2-2*t)) := base.congr' (there.mono (fun n dn => by dsimp only [b,p,h]; field_simp [dn.ne']; ring))
  have p0 : Filter.Tendsto p Filter.atTop (nhds 0) := by
    simpa only [p,h,one_div,div_eq_mul_inv,mul_zero,one_mul] using ((cn 1).sub h0).mul h0
  have rate : Filter.Tendsto (fun n => (q-p n)*(1-3*h n+5*(h n)^2-3*(h n)^3)-3*t*(h n)^2*(1-h n)^2) Filter.atTop (nhds q) := by
    have row := (((cn q).sub p0).mul ((((cn 1).sub (h0.const_mul 3)).add ((h0.pow 2).const_mul 5)).sub ((h0.pow 3).const_mul 3))).sub (((h0.pow 2).const_mul (3*t)).mul (((cn 1).sub h0).pow 2))
    simpa using row
  have kk : Filter.Tendsto (fun n => k n/(d n)^2) Filter.atTop (nhds q) :=
    rate.congr' (there.mono (fun n dn => by dsimp only [k,h]; field_simp [dn.ne']; ring))
  refine ⟨bk,kk,?_⟩
  exact ((bk.pow 2).div (kk.const_mul 2) (mul_ne_zero (by norm_num) qp.ne')).congr' (there.mono (fun n dn => by
    dsimp only; by_cases kz : k n=0
    · simp [kz]
    · field_simp [dn.ne',kz]; ring))
end GTAll.TypedMargin
