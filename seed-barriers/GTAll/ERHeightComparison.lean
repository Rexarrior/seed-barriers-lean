import GTAll.ERPoissonTheorem
import GTAll.ERGridTheorem
import GTAll.PoissonGrid

namespace GTAll.ERCenter

open Set Filter GTAll.Rows

theorem grid_response_bound {c q L d n : ℝ} {g : ℕ → ℝ}
    (law : ThresholdLaw c q d g) (geom : GridGeometry c q L d n g)
    (t : ℕ) (ht : t≤cutoff L n d) :
    let Q := bin (d/n) t g
    let F := response g (d*(t/n))
    0≤Q ∧ Q≤2*L/d^2 ∧ |Q-F|≤L/(n*d) := by
  have nn := geom.pop
  have dp : 0<d := by linarith [geom.dn]
  have p0 := div_nonneg dp.le nn.le
  have z := geom.zone t ht
  have d0 (j : ℕ) : |delta g j|≤2 := by
    dsimp [delta]; rw [abs_le]; constructor <;>
      linarith [(law.support j).1,(law.support j).2,(law.support (j+1)).1,(law.support (j+1)).2]
  have lip := bin_lipschitz p0 geom.rate.le g 2 d0 t
  rw [law.zero,sub_zero] at lip
  have low := (GTAll.Prescribed.bin_range p0 geom.rate.le t (fun j => (law.support j).1)
    (fun j => (law.support j).2)).1
  have fr := binomial_poisson p0 geom.rate.le t g law.support
  rw [show (t:ℝ)*(d/n)=d*(t/n) by ring] at fr
  refine ⟨low,((le_abs_self _).trans lip).trans ?_,fr.trans ?_⟩
  · convert mul_le_mul_of_nonneg_right z (by positivity : 0≤d*2) using 1 <;> field_simp [nn.ne',dp.ne'] <;> ring
  · convert mul_le_mul_of_nonneg_right z (by positivity : 0≤d^2/n) using 1 <;> field_simp [nn.ne',dp.ne'] <;> ring
    simp

theorem grid_seed_units {c q L d n : ℝ} {g : ℕ → ℝ}
    (law : ThresholdLaw c q d g) (geom : GridGeometry c q L d n g)
    (small : 2*L/d^2≤1/2) {z U V : ℝ} (peak : PhysicalPeak c L d g z U V)
    (t : ℕ) (ht : t≤cutoff L n d) :
    |height n (d/n) g t/n-physicalHeight d g (t/n)|≤4*L/(n*d) := by
  have nn := geom.pop
  have dp : 0<d := by linarith [geom.dn]
  let y := (t:ℝ)/n
  let Q := bin (d/n) t g
  let F := response g (d*y)
  have ym : y∈Icc 0 (L/d^3) := ⟨div_nonneg (Nat.cast_nonneg _) nn.le,geom.zone t ht⟩
  have y1 : y≤1 := (div_le_one nn).mpr ((show (t:ℝ)≤cutoff L n d by exact_mod_cast ht).trans geom.interior.le)
  obtain ⟨_,qs,fd⟩ := grid_response_bound law geom t ht
  have fq : F≤1/2 := (peak.responseBound y ym).2
  have qq : Q≤1/2 := qs.trans small
  have qd : 1/2≤1-Q := by linarith
  have ff : 1/2≤1-F := by linarith
  have den : 1/4≤(1-Q)*(1-F) := by nlinarith only [mul_le_mul qd ff (by norm_num : (0:ℝ)≤1/2) (by linarith : 0≤1-Q)]
  have he : height n (d/n) g t/n=gridValue 1 y Q := by
    change (((t:ℝ)-n*Q)/(1-Q))/n=(y-1*Q)/(1-Q)
    dsimp [y]; field_simp [nn.ne',show 1-Q≠0 by linarith]; ring; simp
  have ph : physicalHeight d g y=gridValue 1 y F := by simp [physicalHeight,barrier,gridValue,F]
  change |height n (d/n) g t/n-physicalHeight d g y|≤_
  rw [he,ph,compare_responses _ _ _ (by linarith) (by linarith),abs_div,abs_mul,abs_neg,
    abs_of_nonneg (sub_nonneg.mpr y1),abs_of_pos (by linarith : 0<(1-Q)*(1-F))]
  have factor : 1-y≤1 := by linarith only [ym.1]
  have prod := mul_le_mul factor fd (abs_nonneg _) zero_le_one
  have quo := div_le_div₀ (by linarith only [fd,abs_nonneg (Q-F)] : 0≤1*(L/(n*d))) prod
    (by norm_num : (0:ℝ)<1/4) den
  convert quo using 1; ring

theorem optimized_height {c q L d n : ℝ} {g : ℕ → ℝ}
    (law : ThresholdLaw c q d g) (geom : GridGeometry c q L d n g)
    (small : 2*L/d^2≤1/2) {z U V : ℝ} (peak : PhysicalPeak c L d g z U V)
    {t : ℕ} (best : Maximizes (height n (d/n) g) (cutoff L n d) t) :
    |height n (d/n) g t-n*physicalHeight d g z|≤4*L/d+16*d^2/n := by
  let H := physicalHeight d g
  let B := height n (d/n) g
  let k := ⌊n*z⌋₊
  have nn := geom.pop
  have dp : 0<d := by linarith [geom.dn]
  have km : k≤cutoff L n d := by
    apply Nat.floor_mono
    convert mul_le_mul_of_nonneg_left peak.interior.2.le nn.le using 1; ring
  have kzone : (k:ℝ)/n∈Icc 0 (L/d^3) := ⟨div_nonneg (Nat.cast_nonneg _) nn.le,geom.zone _ km⟩
  have dist : |(k:ℝ)/n-z|≤1/n := by
    have kl : (k:ℝ)≤n*z := Nat.floor_le (mul_nonneg nn.le peak.interior.1.le)
    have kh : n*z-1<(k:ℝ) := Nat.sub_one_lt_floor _
    rw [show (k:ℝ)/n-z=((k:ℝ)-n*z)/n by field_simp,abs_div,abs_of_pos nn]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) nn.le
  have lp := peak.loss _ kzone
  have sq := pow_le_pow_left₀ (abs_nonneg _) dist 2
  rw [sq_abs] at sq
  have loss := lp.trans (mul_le_mul_of_nonneg_left sq (by positivity))
  have upper : H ((t:ℝ)/n) ≤ H z := by
    by_cases eq : (t:ℝ)/n=z
    · rw [eq]
    · exact (peak.maximum _ ⟨div_nonneg (Nat.cast_nonneg _) nn.le,geom.zone _ best.1⟩ eq).le
  have b1 := (abs_le.mp (grid_seed_units law geom small peak t best.1)).2
  have b2 := (abs_le.mp (grid_seed_units law geom small peak k km)).1
  have b3 := (abs_le.mp loss).1
  change B t/n-H ((t:ℝ)/n)≤_ at b1
  change _≤ B k/n-H ((k:ℝ)/n) at b2
  change _≤ H ((k:ℝ)/n)-H z at b3
  have kmax : B k/n≤B t/n := div_le_div_of_nonneg_right (best.2 _ km) nn.le
  have bounds : |B t/n-H z|≤4*L/(n*d)+16*d^2*(1/n)^2 := by
    rw [abs_le]; constructor <;> linarith only [b1,b2,b3,kmax,upper,
      mul_nonneg (by positivity : 0≤16*d^2) (sq_nonneg (1/n))]
  have mul := mul_le_mul_of_nonneg_left bounds nn.le
  rw [show n*|B t/n-H z|=|n*(B t/n-H z)| by rw [abs_mul,abs_of_pos nn]] at mul
  change |B t-n*H z|≤_
  convert mul using 1
  · congr 1; field_simp
  · field_simp; ring

end GTAll.ERCenter
