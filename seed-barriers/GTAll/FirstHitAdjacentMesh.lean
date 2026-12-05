import GTAll.FirstHitMeshUnion
namespace GTAll.Clocks
open MeasureTheory Set Finset Real GTAll.Prescribed
open Classical

/-- Neighbouring points lie in the same or adjacent closed cells. This holds
for all sample paths, including a hit exactly at a grid time. -/
theorem mesh_adjacent_departure {Ω : Type*} (Z : NNReal → Ω → ℝ) (R δ : NNReal) (dp : 0<δ)
    {ε : ℝ} (ep : 0≤ε) :
    {w | ∃ s≤R,∃ t≤R,s≤t ∧ t≤s+δ ∧ 3*ε < |Z t w-Z s w|} ⊆
      ⋃ i : Fin (⌊(R:ℝ)/δ⌋₊+1),{w | ∃ h≤δ,ε < |Z ((i.val:NNReal)*δ+h) w-Z ((i.val:NNReal)*δ) w|} := by
  rintro w ⟨s,sR,t,tR,st,near,large⟩
  by_contra no
  let k (x : NNReal) := ⌊(x:ℝ)/δ⌋₊
  let L (i : ℕ) := (i:NNReal)*δ
  have δr : 0<(δ:ℝ) := dp
  have good (i : ℕ) (hi : i≤k R) (x : NNReal) (hx : L i≤x) (hy : x≤L i+δ) :
      |Z x w-Z (L i) w|≤ε := by
    by_contra! big
    apply no;apply mem_iUnion.mpr
    refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,x-L i,tsub_le_iff_right.mpr ?_,?_⟩
    · simpa [add_comm] using hy
    · simpa only [← show L i=(i:NNReal)*δ from rfl,add_tsub_cancel_of_le hx] using big
  have index : Monotone k := fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right (show (_:ℝ)≤_ from h) δr.le)
  have bounds (x : NNReal) : L (k x)≤x ∧ x≤L (k x)+δ := by
    constructor
    · change ((k x:ℕ):ℝ)*(δ:ℝ)≤(x:ℝ)
      exact (le_div_iff₀ δr).mp (Nat.floor_le (div_nonneg x.coe_nonneg δr.le))
    · change (x:ℝ)≤((k x:ℕ):ℝ)*(δ:ℝ)+(δ:ℝ)
      have h := ((div_lt_iff₀ δr).mp (Nat.lt_floor_add_one ((x:ℝ)/δ))).le
      simpa [k,add_mul] using h
  have suc : k t≤k s+1 := by
    have h := div_le_div_of_nonneg_right (show (t:ℝ)≤(s:ℝ)+δ from near) δr.le
    rw [add_div,div_self δr.ne'] at h
    simpa only [k,Nat.floor_add_one (div_nonneg s.coe_nonneg δr.le)] using Nat.floor_mono h
  have ks := index st
  have a := good (k s) (index sR) s (bounds s).1 (bounds s).2
  have b := good (k t) (index tR) t (bounds t).1 (bounds t).2
  by_cases eq : k t=k s
  · rw [eq] at b
    have tri := abs_sub_le (Z t w) (Z (L (k s)) w) (Z s w)
    rw [abs_sub_comm (Z (L (k s)) w)] at tri
    linarith
  · have next : k t=k s+1 := by omega
    have endpt : L (k t)=L (k s)+δ := by rw [next];simp [L,add_mul]
    have mid := good (k s) (index sR) (L (k t)) (by rw [endpt];exact le_self_add) endpt.le
    have tri := abs_sub_le (Z t w) (Z (L (k t)) w) (Z s w)
    have tri' := abs_sub_le (Z (L (k t)) w) (Z (L (k s)) w) (Z s w)
    rw [abs_sub_comm (Z (L (k s)) w)] at tri'
    linarith

theorem printed_first_hit_modulus_price {n : ℕ} (j : Fin (n+1) → ℕ) (seed : Finset (Fin (n+1)))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {d K c Δ ε : ℝ} (dp : 0<d) (kp : 0<K) (cn : 0≤c)
    (atom : ν.real {1}=(1-c/d)/d) (cap : ∀ i,(j i:ℝ)≤2*d) (mx : ∀ i,i∉seed → (j i:ℝ)≤Δ)
    (Δp : 0<Δ) (ep : 0<ε) (R δ : NNReal) (δp : 0<δ)
    (short : 2*brownianClockUnit (n+1) K*δ≤1) :
    let N := n+1
    let a := brownianSeedUnit N K
    let u := brownianClockUnit N K
    let G := d*a
    let q := ν.real {1}
    let P := Measure.pi fun i => clockRowLaw (j i) ν
    let Z := fun (t : NNReal) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) =>
      ∑ i∈Finset.univ \ seed,((j i:ℝ)/G)*firstRowNet (j i) q ⟨u*t,mul_nonneg
        (by dsimp [u,brownianClockUnit];positivity) t.coe_nonneg⟩ (w i)
    P.real {w | ∃ s≤R,∃ t≤R,s≤t ∧ t≤s+δ ∧ 3*ε < |Z t w-Z s w|}
      ≤ ((R:ℝ)/δ+1)*(2*exp (-ε^2/(2*(8*δ+(Δ/G)*ε/3)))) := by
  intro N a u G q P Z
  exact (measureReal_mono (μ:=P) (mesh_adjacent_departure Z R δ δp ep.le)).trans
    (printed_first_hit_regular_mesh j seed ν dp kp cn atom cap mx Δp ep R δ δp short)
end GTAll.Clocks
