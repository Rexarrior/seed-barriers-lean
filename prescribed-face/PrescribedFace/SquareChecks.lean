import PrescribedFace.Basic
import Hypercube.FiveBarrier
import Hypercube.MarkedCore

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
/-! Finite obstruction certificates for the free square in the five-cube.
The low 16-bit half contains the free square. Its first four bits are set.
Each block checks all masks in a consecutive interval of 4096 words. -/
namespace Hypercube.PrescribedFace.Square
abbrev Half := BitVec 16
abbrev Mask := BitVec 32
def valid (b : Mask) : Bool :=
  b != 0 && (List.range 32).all fun x =>
    !b.getLsbD x || decide (((List.range 5).filter (fun i => !b.getLsbD (x ^^^ 2^i))).length < 4)
def misses {w} (pool : List (BitVec w)) (c : BitVec w) := pool.any (fun b => c &&& b == 0)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def highGood : List Half := [5736#16, 10644#16, 18834#16, 24966#16, 26646#16, 34401#16, 37449#16, 37929#16]
def highPool : List Half := [15#16, 240#16, 238#16, 204#16, 61440#16, 3840#16, 60928#16, 57568#16, 219#16, 52224#16, 43520#16, 51400#16, 49344#16, 170#16, 189#16, 43176#16, 51#16, 41120#16, 34952#16, 126#16, 57456#16, 57454#16, 51276#16, 43050#16, 57447#16, 51291#16, 85#16, 43069#16, 59136#16, 58894#16, 50316#16, 41610#16, 58887#16, 17476#16, 8738#16, 57939#16, 58421#16, 50571#16, 1285#16, 58659#16, 17745#16, 58414#16, 41869#16, 771#16, 58181#16, 57934#16, 9009#16, 56064#16, 55858#16, 53424#16, 35490#16, 55827#16, 20560#16, 2570#16, 51783#16, 55325#16, 53667#16, 4369#16, 55563#16, 20805#16, 55354#16, 21760#16, 50343#16, 53403#16, 21525#16, 21566#16, 53645#16, 54154#16, 21326#16, 4914#16, 35761#16, 52049#16, 51826#16, 2829#16, 50609#16, 51106#16, 18290#16, 1806#16, 48384#16, 45264#16, 36036#16, 48149#16, 3084#16, 12336#16, 44071#16, 47131#16, 45509#16, 47373#16, 12579#16, 47196#16, 13056#16, 41671#16, 45213#16, 12819#16, 12894#16, 45451#16, 46476#16, 13614#16, 5460#16, 36305#16, 44337#16, 44148#16, 3339#16, 41937#16, 42948#16, 10100#16, 35539#16, 36021#16, 3591#16, 3702#16, 36259#16, 40368#16, 7482#16, 35781#16, 39888#16, 7004#16, 231#16, 2022#16, 5082#16, 5564#16, 32256#16, 28896#16, 19656#16, 29735#16, 23579#16, 31786#16, 29255#16, 10920#16, 14877#16, 31308#16, 20939#16, 12717#16, 28782#16, 29386#16, 29868#16, 30222#16, 20051#16, 11829#16, 28272#16, 17891#16, 3513#16, 19578#16, 9189#16, 3033#16, 10876#16, 26592#16, 18378#16, 10156#16, 20194#16, 23736#16, 24114#16, 23496#16, 21474#16, 7096#16, 12004#16, 15064#16, 15956#16, 15784#16, 13796#16, 7640#16]
theorem highValid : highPool.all (fun b => valid (b ++ 0#16)) = true := by decide +kernel
def highTest (n : ℕ) : Bool :=
  let v := BitVec.ofNat 16 n
  !(v &&& 0 == 0) || decide (v.cpop.toNat > 6) || misses highPool v ||
    (decide (v.cpop.toNat = 6) && highGood.contains v)
private theorem highBlock0 : Marked.checkBlock highTest 12 0 = true := by decide +kernel
private theorem highBlock1 : Marked.checkBlock highTest 12 4096 = true := by decide +kernel
private theorem highBlock2 : Marked.checkBlock highTest 12 8192 = true := by decide +kernel
private theorem highBlock3 : Marked.checkBlock highTest 12 12288 = true := by decide +kernel
private theorem highBlock4 : Marked.checkBlock highTest 12 16384 = true := by decide +kernel
private theorem highBlock5 : Marked.checkBlock highTest 12 20480 = true := by decide +kernel
private theorem highBlock6 : Marked.checkBlock highTest 12 24576 = true := by decide +kernel
private theorem highBlock7 : Marked.checkBlock highTest 12 28672 = true := by decide +kernel
private theorem highBlock8 : Marked.checkBlock highTest 12 32768 = true := by decide +kernel
private theorem highBlock9 : Marked.checkBlock highTest 12 36864 = true := by decide +kernel
private theorem highBlock10 : Marked.checkBlock highTest 12 40960 = true := by decide +kernel
private theorem highBlock11 : Marked.checkBlock highTest 12 45056 = true := by decide +kernel
private theorem highBlock12 : Marked.checkBlock highTest 12 49152 = true := by decide +kernel
private theorem highBlock13 : Marked.checkBlock highTest 12 53248 = true := by decide +kernel
private theorem highBlock14 : Marked.checkBlock highTest 12 57344 = true := by decide +kernel
private theorem highBlock15 : Marked.checkBlock highTest 12 61440 = true := by decide +kernel
theorem highChecked : Marked.checkBlock highTest 16 0 = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨highBlock0, highBlock1⟩), (Bool.and_eq_true_iff.mpr ⟨highBlock2, highBlock3⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨highBlock4, highBlock5⟩), (Bool.and_eq_true_iff.mpr ⟨highBlock6, highBlock7⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨highBlock8, highBlock9⟩), (Bool.and_eq_true_iff.mpr ⟨highBlock10, highBlock11⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨highBlock12, highBlock13⟩), (Bool.and_eq_true_iff.mpr ⟨highBlock14, highBlock15⟩)⟩)⟩)⟩)

def lowGood : List Half := [13391#16, 13455#16, 14415#16, 14479#16, 21039#16, 21135#16, 22575#16, 22671#16, 24863#16, 24879#16, 24911#16, 24975#16, 25119#16, 25231#16, 25631#16, 25743#16, 26655#16, 26671#16, 26703#16, 26767#16, 37167#16, 37199#16, 37407#16, 37423#16, 37455#16, 37519#16, 37919#16, 37935#16, 37967#16, 38031#16, 38959#16, 38991#16, 41247#16, 41295#16, 42015#16, 42063#16, 49439#16, 49455#16, 49695#16, 49711#16]
def lowPool : List Half := [240#16, 61440#16, 3840#16, 60928#16, 57568#16, 52224#16, 49344#16, 43520#16, 41120#16, 57456#16, 59136#16, 56064#16, 53424#16, 20560#16, 21760#16, 48384#16, 45264#16, 12336#16, 13056#16, 40400#16, 40368#16, 39888#16, 39856#16, 32256#16, 28896#16, 28384#16, 28272#16, 26592#16, 26480#16]
theorem lowValid : lowPool.all (fun b => valid (0#16 ++ b)) = true := by decide +kernel
def lowTest (n : ℕ) : Bool :=
  let v := BitVec.ofNat 16 n
  !(v &&& 15 == 15) || decide (v.cpop.toNat > 8) || misses lowPool v ||
    (decide (v.cpop.toNat = 8) && lowGood.contains v)
private theorem lowBlock0 : Marked.checkBlock lowTest 12 0 = true := by decide +kernel
private theorem lowBlock1 : Marked.checkBlock lowTest 12 4096 = true := by decide +kernel
private theorem lowBlock2 : Marked.checkBlock lowTest 12 8192 = true := by decide +kernel
private theorem lowBlock3 : Marked.checkBlock lowTest 12 12288 = true := by decide +kernel
private theorem lowBlock4 : Marked.checkBlock lowTest 12 16384 = true := by decide +kernel
private theorem lowBlock5 : Marked.checkBlock lowTest 12 20480 = true := by decide +kernel
private theorem lowBlock6 : Marked.checkBlock lowTest 12 24576 = true := by decide +kernel
private theorem lowBlock7 : Marked.checkBlock lowTest 12 28672 = true := by decide +kernel
private theorem lowBlock8 : Marked.checkBlock lowTest 12 32768 = true := by decide +kernel
private theorem lowBlock9 : Marked.checkBlock lowTest 12 36864 = true := by decide +kernel
private theorem lowBlock10 : Marked.checkBlock lowTest 12 40960 = true := by decide +kernel
private theorem lowBlock11 : Marked.checkBlock lowTest 12 45056 = true := by decide +kernel
private theorem lowBlock12 : Marked.checkBlock lowTest 12 49152 = true := by decide +kernel
private theorem lowBlock13 : Marked.checkBlock lowTest 12 53248 = true := by decide +kernel
private theorem lowBlock14 : Marked.checkBlock lowTest 12 57344 = true := by decide +kernel
private theorem lowBlock15 : Marked.checkBlock lowTest 12 61440 = true := by decide +kernel
theorem lowChecked : Marked.checkBlock lowTest 16 0 = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨lowBlock0, lowBlock1⟩), (Bool.and_eq_true_iff.mpr ⟨lowBlock2, lowBlock3⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨lowBlock4, lowBlock5⟩), (Bool.and_eq_true_iff.mpr ⟨lowBlock6, lowBlock7⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨lowBlock8, lowBlock9⟩), (Bool.and_eq_true_iff.mpr ⟨lowBlock10, lowBlock11⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨lowBlock12, lowBlock13⟩), (Bool.and_eq_true_iff.mpr ⟨lowBlock14, lowBlock15⟩)⟩)⟩)⟩)

def crossPool : List Mask := [3373386672#32, 17943376#32, 17941936#32, 3221274624#32, 2836508112#32, 17935664#32, 17933264#32, 2684395520#32, 2290124928#32, 2281736192#32, 2155905152#32, 17895696#32, 3758124544#32, 3355462656#32, 2818583040#32, 3758122752#32, 3355466496#32, 2818587904#32, 3288370176#32, 3288377088#32, 3489700608#32, 3225452736#32, 3525481376#32, 1409291520#32, 1145062464#32, 1140868096#32, 1077952576#32, 35791392#32, 1342197760#32, 1409302016#32, 2717944320#32, 2717959936#32, 71601344#32, 2952830208#32, 838865664#32, 570434048#32, 71582784#32, 538976288#32, 838884864#32, 805318656#32, 234882816#32, 234884608#32, 201329664#32, 7340256#32, 5242960#32, 167774720#32, 14680176#32, 12583104#32, 10485920#32, 1359006464#32, 1358972160#32, 822127872#32, 822092544#32, 143165568#32, 269488144#32, 285217024#32, 143150272#32, 1879076352#32, 3145776#32, 83887360#32, 11534544#32, 50332416#32, 13631664#32]
theorem crossValid : crossPool.all valid = true := by decide +kernel
theorem crossCheck : highGood.all (fun a => lowGood.all fun b => misses crossPool (a ++ b)) = true := by decide +kernel

end Hypercube.PrescribedFace.Square
