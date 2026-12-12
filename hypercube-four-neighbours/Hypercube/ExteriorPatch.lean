import Hypercube.ExtensionMarked

/-! The radius-eight variant of the eleven-coordinate exterior patch. -/
namespace Hypercube.ExteriorSections.Patch
open Extension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def sites : List Nat := Marked.patch.map (fun x => if x = 2044 then 1532 else x)

def seed (x : Nat) : Bool :=
  decide (x < 256) || Marked.star.contains (x % 256) || sites.contains x

-- Each leaf packs 32 infection ranks. Forks consume the low address bits.
private def ranks : Marked.Table :=
(.fork
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x493034004a3135004829010049280200322f3300333034002f2a020000000000)
(.leaf 0x48413d2a49323e2b47420001482903023f403c293e313d2a4041030200000000))
(.fork
(.leaf 0x4800000049000000470000004800000031000000320000003000000000000000)
(.leaf 0x47423e0048273f00464305004726040040413d003f263e004142040000000000)))
(.fork
(.fork
(.leaf 0x50514f184d444e054f504e174c454d0451523c1944433d0650513b1800000000)
(.leaf 0x4f504e2b4c454d2c4e4f4d164b464c0d50513d2a45443e2b4f503c1700000000))
(.fork
(.leaf 0x515250514c454d2450514f504b464c155253515245443e255152505100000000)
(.leaf 0x50514f504b464c2d4f504e4f4a474b165152505146453f2c50514f5000000000))))
(.fork
(.fork
(.fork
(.leaf 0x482f332249303421472e001348291312002e3223342f33222e2d151400000000)
(.leaf 0x47423e2948313f2a46431514472a141140413d283f303e294142161500000000))
(.fork
(.leaf 0x472c322348233322462d151447241413302b3124332432232f2c161500000000)
(.leaf 0x46433f2447004023454416154625151241423e2540253f244243171600000000)))
(.fork
(.fork
(.leaf 0x4f504e214c454d204e4f4d164b464c1150513b2245443c214f503a1700000000)
(.leaf 0x4e4f4d2a4b464c2b4d4e4c154a474b104f503e2946453f2a4e4f3b1600000000))
(.fork
(.leaf 0x50514f504b464c234f504e4f4a474b145152505146453d2450514f5000000000)
(.leaf 0x4f504e4f4a474b2c004f4d4e49484a1550514f504746402b4f504e4f00000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x4a3137044b323803490036014a27370233303405343135043229330200000000)
(.leaf 0x49403c2b4a333d2c48413500492836033e3f3b2a3d323c2b3f40340300000000))
(.fork
(.leaf 0x492838234a2739224827370c4926380b32293324332634233128320b00000000)
(.leaf 0x48413d2649283e254742360b4827370a3f403c273e273d264041330a00000000)))
(.fork
(.fork
(.leaf 0x515250194e434f0050514f184d444e0352533b1a43423c0551523a1900000000)
(.leaf 0x50514f2c4d444e2d4f504e174c454d0e51523c2b44433d2c50513b1800000000))
(.fork
(.leaf 0x525351524d444e23515250514c454d145354525344433d245253515200000000)
(.leaf 0x515250514c454d2e50514f504b464c155253515245443e2d5152505100000000))))
(.fork
(.fork
(.fork
(.leaf 0x493038214a313920482d371649283811322f332235303421312c321700000000)
(.leaf 0x48413d2a49323e2b47423615482937103f403c293e313d2a4041331600000000))
(.fork
(.leaf 0x482b392449003a21472c381748253912002a322534253324302b311800000000)
(.leaf 0x47423e2548273f24464337164726381140413d263f263e254142321700000000)))
(.fork
(.fork
(.leaf 0x50514f204d444e1f4f504e174c454d1051523a2144433b205051391800000000)
(.leaf 0x4f504e2b4c454d2c4e4f4d004b464c0f50513d2a45443e2b4f503a1700000000))
(.fork
(.leaf 0x515250514c454d0050514f504b464c135253515245443c255152505100000000)
(.leaf 0x50514f504b464c2d4f504e4f4a474b145152505146453f2c50514f5000000000))))))
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x4a433b004b423c00494438004a43390041423a0040413b004243370000000000)
(.leaf 0x49443c294a433d2a484537064944380540413b283f403c294142360500000000))
(.fork
(.leaf 0x49443c254a433d244845390a49443a0942433b2641423c254344380900000000)
(.leaf 0x48453d2649443e25474638074845390841423c2740413d264243370800000000)))
(.fork
(.fork
(.leaf 0x515250004e434f0050514f004d444e0052533b0043423c0051523a0000000000)
(.leaf 0x50514f2a4d444e2b4f504e0b4c454d0c51523c2944433d2a50513b0a00000000))
(.fork
(.leaf 0x525351524d444e25515250514c454d165354525344433d265253515200000000)
(.leaf 0x515250514c454d2c50514f504b464c175253515245443e2b5152505100000000))))
(.fork
(.fork
(.fork
(.leaf 0x49443a004a433b004845390049443a004243390041423a004344380000000000)
(.leaf 0x48453d2849443e29474638074845390841423c2740413d284243370800000000))
(.fork
(.leaf 0x48453b2449443c2347463a0b48453b0a43443a2542433b244445390a00000000)
(.leaf 0x47463e2548453f244847390047463a0942433d2641423e254344380900000000)))
(.fork
(.fork
(.leaf 0x50514f0c4d444e0d4f504e0b4c454d0c51523a0b44433b0c5051390a00000000)
(.leaf 0x4f504e294c454d2a4e4f4d004b464c0d50513d0045443e294f503a0900000000))
(.fork
(.leaf 0x515250514c454d2450514f504b464c155253515245443c255152505100000000)
(.leaf 0x50514f504b464c2b4f504e4f4a474b165152505146453f2a50514f5000000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x4b423a004c413b004a4337004b423800404139003f403a004142360000000000)
(.leaf 0x4a433b2a4b423c2b494400014a43370400403a293e3f3b2a4041350400000000))
(.fork
(.leaf 0x4a433b244b423c234944380b4a43390a41423a2540413b244243370a00000000)
(.leaf 0x49443c274a433d26484537004944380940413b283f403c274142360900000000)))
(.fork
(.fork
(.leaf 0x5253511a4f005001515250194e434f0253543a1b42413b025253391a00000000)
(.leaf 0x5152502b4e434f2c50514f184d444e0d52533b2a43423c2b51523a1900000000))
(.fork
(.leaf 0x535452534e434f24525351524d444e155455535443423c255354525300000000)
(.leaf 0x525351524d444e2d515250514c454d165354525344433d2c5253515200000000))))
(.fork
(.fork
(.fork
(.leaf 0x4a43391e4b423a1f494438174a43390c4142381d4041391e4243371800000000)
(.leaf 0x49443c294a433d2a484537164944380b40413b283f403c294142361700000000))
(.fork
(.leaf 0x49443a254a433b224845391849443a0b4243392641423a254344381900000000)
(.leaf 0x48453d2649443e00474638174845390a41423c2740413d264243371800000000)))
(.fork
(.fork
(.leaf 0x5152501d4e434f1e50514f184d444e0d5253001c43423a1d5152381900000000)
(.leaf 0x50514f2a4d444e2b4f504e174c454d0e51523c2944433d2a5051391800000000))
(.fork
(.leaf 0x525351524d444e23515250514c454d145354525344433b265253515200000000)
(.leaf 0x515250514c454d2c50514f504b464c155253515245443e2b5152505100000000)))))))

private theorem cert : Marked.checkBlock (Marked.verifyAt 11 seed ranks.get) 11 0 = true := by
  iterate 3 all_goals apply Bool.and_eq_true_iff.mpr; constructor
  all_goals decide +kernel

theorem active (x : ℕ) (hx : x < 2048) : Marked.Active 11 seed x :=
  Marked.certified cert x hx

private theorem encode_decode (h : n < 2048) : encode (decode n) = n := by
  simp only [decode,encode, Fin.val_ofNat]
  omega

theorem decode_encode (p : Z × Y) : decode (encode p) = p := by
  obtain ⟨⟨z,hz⟩,⟨y,hy⟩⟩ := p
  apply Prod.ext <;> apply Fin.ext <;> simp only [decode, encode, Fin.val_ofNat] <;> omega

private theorem decode_edge (hx : x < 2048) (hn : w ∈ Marked.neighbors 11 x) :
    Box gz gy (decode x) (decode w) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
  have hib := List.mem_range.mp hi
  have hxw : x ^^^ 2^i < 2048 := Nat.xor_lt_two_pow (n := 11) hx
    (Nat.pow_lt_pow_right (by decide) hib)
  have divEq : (x ^^^ 2^i)/256 = x/256 ^^^ (2^i / 256) := Nat.xor_div_two_pow (n := 8)
  have modEq : (x ^^^ 2^i)%256 = x%256 ^^^ (2^i % 256) := Nat.xor_mod_two_pow (n := 8)
  have zd : (decode x).1.val = x/256 := by simp only [decode,Fin.val_ofNat]; omega
  have wd : (decode (x ^^^ 2^i)).1.val = (x ^^^ 2^i)/256 := by
    simp only [decode,Fin.val_ofNat]; omega
  by_cases h : i < 8
  · have hh : 2^i < 256 := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    right
    refine ⟨Fin.ext ?_,⟨⟨i,h⟩,?_⟩⟩
    · rw [zd,wd,divEq,Nat.div_eq_of_lt hh,Nat.xor_zero]
    · change (x ^^^ 2^i)%256 = x%256 ^^^ 2^i
      simpa only [Nat.mod_eq_of_lt hh] using modEq
  · have hi8 : 2^i = 2^(i-8)*256 := by
      conv_lhs => rw [show i = (i-8)+8 by omega, pow_add]
      rfl
    left
    refine ⟨⟨⟨i-8,by omega⟩,?_⟩, Fin.ext ?_⟩
    · rw [wd,zd,divEq,hi8]
      simp
    · change x%256 = (x ^^^ 2^i)%256
      rw [modEq,hi8]
      simp

def contains (v : Z × Y) : Prop := encode v ∈ sites

theorem fills : Fills 4 (Box gz gy) (fun v => v.1 = 0 ∨ v.2 ∈ stars ∨ contains v) := by
  intro P hc hs v
  have claim {x} (ha : Marked.Active 11 seed x) : P (decode x) := by
    induction ha with
    | start hx h =>
      apply hs
      simp only [seed,Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
      rcases h with (h|h)|h
      · exact Or.inl (Fin.ext (by simp only [decode,Fin.val_ofNat,Fin.val_zero]; omega))
      · right; left
        simpa [decode,stars,Marked.star,Fin.ext_iff] using h
      · exact Or.inr (Or.inr (by simpa [contains,encode_decode hx] using h))
    | spread hx s hd hk hn _ ih =>
      have bound {w} (hw : w ∈ s) : w < 2048 := Marked.neighbor_bound hx (hn _ hw)
      apply hc _ (s.map decode) (hd.map_on ?_) (by simpa using hk)
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
        exact ⟨decode_edge hx (hn i hi),ih i hi⟩
      · intro i hi j hj eq
        simpa [encode_decode (bound hi),encode_decode (bound hj)] using congrArg encode eq
  have hv : encode v < 2048 := by have := v.1.isLt; have := v.2.isLt; unfold encode; omega
  simpa [decode_encode] using claim (active _ hv)

def points : Finset (Z × Y) := (sites.map Extension.decode).toFinset

theorem mem_points (p : Z × Y) : p ∈ points ↔ contains p := by
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have bound : ∀ n ∈ sites, n < 2048 := by decide
    simpa [contains, encode_decode (bound n hn)] using hn
  · intro h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨encode p,h,decode_encode p⟩)

theorem card_points : points.card = 21 := by decide

private theorem restrictions :
    sites.all (fun n => decide ((Extension.decode n).1 ∉ ([0,1,2,4] : List Z) ∧
                               (Extension.decode n).2 ∉ stars)) = true := by decide

theorem restricted {p : Z × Y} (h : contains p) :
    p.1 ∉ ([0,1,2,4] : List Z) ∧ p.2 ∉ stars := by
  simpa only [decode_encode] using of_decide_eq_true (List.all_eq_true.mp restrictions _ h)

end Hypercube.ExteriorSections.Patch
