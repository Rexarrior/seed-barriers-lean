import GTAll.PathGrid
import Mathlib.Analysis.SpecificLimits.Basic

namespace GTAll.Path

open Set Filter
open scoped Topology
variable {l r : ℝ}

abbrev Time (l r : ℝ) := Set.Icc l r
def start (h : l≤r) : Time l r := ⟨l,le_rfl,h⟩
def finish (h : l≤r) : Time l r := ⟨r,h,le_rfl⟩

noncomputable def mesh (h : l≤r) (n k : ℕ) : Time l r :=
  let q := (min k (n+1) : ℝ) / (n+1)
  have hn : (0:ℝ)<n+1 := by positivity
  have hq : q≤1 := by
    dsimp [q]; apply (div_le_one hn).mpr; exact min_le_right _ _
  ⟨l+(r-l)*q,by
    constructor
    · have hpos : 0≤q := by dsimp [q]; positivity
      linarith only [mul_nonneg (sub_nonneg.mpr h) hpos]
    · linarith only [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h)]⟩

theorem mesh_zero (h : l≤r) (n : ℕ) : mesh h n 0=start h := by
  apply Subtype.ext; simp [mesh,start, show (0:ℝ)≤n+1 by positivity]

theorem mesh_last (h : l≤r) (n : ℕ) : mesh h n (n+1)=finish h := by
  apply Subtype.ext; simp [mesh,finish,show (n:ℝ)+1≠0 by positivity]

theorem mesh_mono (h : l≤r) (n : ℕ) : Monotone (mesh h n) := by
  intro a b hab
  change l+(r-l)*_ ≤ l+(r-l)*_
  gcongr
  · exact sub_nonneg.mpr h

theorem mesh_approx (h : l≤r) (t : Time l r) :
    ∃ k : ℕ → ℕ, (∀ n,k n≤n+1) ∧ Tendsto (fun n => mesh h n (k n)) atTop (𝓝[Set.Ici t] t) := by
  rcases lt_or_eq_of_le h with hh|eq
  · let u := ((t:ℝ)-l)/(r-l)
    have w := sub_pos.mpr hh
    have u0 : 0≤u := div_nonneg (sub_nonneg.mpr t.property.1) w.le
    have u1 : u≤1 := (div_le_one w).mpr (sub_le_sub_right t.property.2 _)
    let k (n : ℕ) := ⌈u*(n+1 : ℝ)⌉₊
    have hk (n : ℕ) : k n ≤ n+1 := by
      apply Nat.ceil_le.mpr
      push_cast
      simpa using mul_le_mul_of_nonneg_right u1 (by positivity : (0:ℝ)≤n+1)
    have value (n : ℕ) : (mesh h n (k n):ℝ)=l+(r-l)*((k n:ℝ)/(n+1)) := by
      have bound : (k n:ℝ) ≤ n+1 := by exact_mod_cast hk n
      simp only [mesh,min_eq_left bound]
    have repr : l+(r-l)*u=t := by dsimp [u]; field_simp
    refine ⟨k,hk,tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr ?_,?_⟩⟩
    · have lim := (tendsto_nat_ceil_mul_div_atTop u0).comp
          ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
      have ratio : Tendsto (fun n : ℕ => (k n:ℝ)/(n+1)) atTop (𝓝 u) := by
        simpa [k,Function.comp_def] using lim
      simp only [Function.comp_def,value]
      rw [← repr]
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul ratio)
    · exact Filter.Eventually.of_forall (fun n => by
        change (t:ℝ) ≤ (mesh h n (k n):ℝ)
        rw [value,← repr]
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ w.le
        exact (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _))
  · have same (a b : Time l r) : a=b := Subtype.ext (by linarith [a.property.1,a.property.2,b.property.1,b.property.2])
    refine ⟨fun _ => 0,fun _ => Nat.zero_le _,?_⟩
    have iden : (fun n : ℕ => mesh h n 0) = fun _ => t := funext (fun _ => same _ _)
    rw [iden]
    exact tendsto_const_nhdsWithin (Set.mem_Ici.mpr le_rfl)

theorem mesh_sup (h : l≤r) (F : Time l r → ℝ) (hb : BddAbove (Set.range (fun t => |F t|)))
    (hc : ∀ (t : Time l r) (v : ℕ → Time l r), Tendsto v atTop (𝓝[Set.Ici t] t) →
      Tendsto (fun n => F (v n)) atTop (𝓝 (F t))) :
    Tendsto (fun n => running (fun k => F (mesh h n k)) (n+1)) atTop (𝓝 (⨆ t, |F t|)) := by
  letI : Nonempty (Time l r) := ⟨start h⟩
  apply tendsto_order.mpr
  constructor
  · intro b hb'
    obtain ⟨t,ht⟩ := exists_lt_of_lt_ciSup hb'
    obtain ⟨k,hk,tk⟩ := mesh_approx h t
    have lim := (hc t _ tk).norm
    filter_upwards [lim.eventually (lt_mem_nhds ht)] with n hn
    exact hn.trans_le (le_running (fun j => F (mesh h n j)) (hk n))
  · intro b hb'
    apply Filter.Eventually.of_forall; intro n
    obtain ⟨j,_,he⟩ := running_attained (fun k => F (mesh h n k)) (n+1)
    exact (he.trans_le (le_ciSup hb _)).trans_lt hb'

end GTAll.Path
