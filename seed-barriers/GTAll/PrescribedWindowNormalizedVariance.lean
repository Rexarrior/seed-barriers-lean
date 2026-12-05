import GTAll.PrescribedWindowVariancePrice

namespace GTAll.Prescribed
open Finset Filter Topology Real GTAll.Endpoints

/-- Deterministic finite two-sided price for the physical first-hit variance
in units σ² = n d² t_b. Seed identities enter only through their exact count. -/
theorem prescribed_normalized_variance {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) {d q z t : ℝ}
    (np : 0<(n:ℝ)) (dp : 0<d) (tp : 0<t) (qn : 0≤q) (q1 : q≤1) (thin : q*d≤1)
    (zn : 0≤z) (z1 : z≤1) (mx : ∀ i,(j i:ℝ)≤2*d) :
    let u i := q*(1-(1-z)^(j i))
    let V := ∑ i∈univ \ S,(j i:ℝ)^2*u i*(1-u i)
    let M := q/(n*d^2)*(∑ i,(j i:ℝ)^3)
    let N := (n:ℝ)*d^2*t
    0≤z/t*M-V/N ∧ z/t*M-V/N≤8*((S.card:ℝ)/n)*(z/t)+3*(d*z)*(z/t*M) := by
  intro u V M N
  have old := prescribed_rank_variance_price j S qn q1 zn z1 mx
  let A := q*z*∑ i,(j i:ℝ)^3
  change 0≤A-V ∧ A-V≤q*z*S.card*(2*d)^3+(3/2)*(2*d)*z*A at old
  have norm : 0<N := by dsimp [N]; positivity
  have eq : A/N=z/t*M := by dsimp [A,N,M]; field_simp; ring
  have seed : q*z*S.card*(2*d)^3/N≤8*((S.card:ℝ)/n)*(z/t) := by
    calc _ = (8*((S.card:ℝ)/n)*(z/t))*(q*d) := by dsimp [N]; field_simp; ring
         _ ≤ _ := mul_le_of_le_one_right (by positivity) thin
  rw [←eq,←sub_div]
  refine ⟨div_nonneg old.1 norm.le,(div_le_div_of_nonneg_right old.2 norm.le).trans ?_⟩
  rw [add_div]
  exact add_le_add seed (by apply le_of_eq; ring)

/-- In the physical normalization the variance tends to one uniformly along
every deterministic sequence of seed identities satisfying a/n→0, at any
rank z asymptotic to t_b with d z→0. The cubic moment follows from the actual
degree list and q₁, and is not an asymptotic assumption. -/
theorem prescribed_leading_variance_limit (c C : ℝ) (cp : 0<c) (j : ∀ n,Fin n → ℕ)
    (d t z : ℕ → ℝ) (S : ∀ n,Finset (Fin n)) (dg : Tendsto d atTop atTop)
    (avg : ∀ᶠ n in atTop,mean (fun i => (j n i:ℝ))=d n)
    (env : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (domain : ∀ᶠ n in atTop,0<t n ∧ 0≤z n ∧ z n≤1)
    (rank : Tendsto (fun n => z n/t n) atTop (𝓝 1)) (exposure : Tendsto (fun n => d n*z n) atTop (𝓝 0))
    (sparse : Tendsto (fun n : ℕ => ((S n).card:ℝ)/n) atTop (𝓝 0)) :
    let q n := (1-c/d n)/d n
    let u n i := q n*(1-(1-z n)^(j n i))
    Tendsto (fun n : ℕ => (∑ i∈univ \ S n,(j n i:ℝ)^2*u n i*(1-u n i))/((n:ℝ)*(d n)^2*t n)) atTop (𝓝 1) := by
  intro q u
  let M (n : ℕ) := q n/(n*(d n)^2)*(∑ i,(j n i:ℝ)^3)
  have err := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have er := err.const_mul (4*C^2+c)
  rw [mul_zero] at er
  have absSmall : Tendsto (fun n => |M n-1|) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n => abs_nonneg _) _ er
    filter_upwards [dg.eventually (gaussian_raw_cubic_mass c C cp),avg,env,eventually_gt_atTop (0:ℕ)] with n h m e nz
    simpa only [M,q,div_eq_mul_inv,Function.comp_apply] using h n nz (j n) m e
  have mass : Tendsto M atTop (𝓝 1) := tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using absSmall)
  have main := rank.mul mass
  rw [one_mul] at main
  have pay := ((sparse.mul rank).const_mul 8).add ((exposure.mul main).const_mul 3)
  simp only [zero_mul,mul_zero,add_zero] at pay
  let V (n : ℕ) := (∑ i∈univ \ S n,(j n i:ℝ)^2*u n i*(1-u n i))/(n*(d n)^2*t n)
  have limits : ∀ᶠ n in atTop,0≤z n/t n*M n-V n ∧ z n/t n*M n-V n≤
      8*(((S n).card:ℝ)/n*(z n/t n))+3*(d n*z n*(z n/t n*M n)) := by
    filter_upwards [dg.eventually (degree_band C),dg.eventually_ge_atTop c,env,domain,eventually_gt_atTop (0:ℕ)] with n band dc e zt nz
    have dp := cp.trans_le dc
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have lo : 0≤1-c/d n := sub_nonneg.mpr ((div_le_one dp).mpr dc)
    have hi : 1-c/d n≤1 := sub_le_self _ (div_nonneg cp.le dp.le)
    have qn : 0≤q n := div_nonneg lo dp.le
    have q1 : q n≤1 := (div_le_one dp).mpr (by linarith only [hi,band.1])
    have thin : q n*d n≤1 := by dsimp only [q]; rwa [div_mul_cancel₀ _ dp.ne']
    have price := prescribed_normalized_variance (j n) (S n) np dp zt.1 qn q1 thin zt.2.1 zt.2.2 (fun i => (band.2 _ (e i)).2)
    simpa only [M,u,V,mul_assoc] using price
  have diff := squeeze_zero' (limits.mono fun _ h => h.1) (limits.mono fun _ h => h.2) pay
  have res := main.sub diff
  rw [sub_zero] at res
  apply res.congr'
  exact .of_forall fun n => by change z n/t n*M n-(z n/t n*M n-V n)=V n; ring

end GTAll.Prescribed
