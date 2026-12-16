module

public import ProphetSecretary.Proofs.IID.UpperPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
open Real Set

namespace Sharp.IID.Upper

/-- inputs/secretary/iid/upper/quantile.json. -/
def base : ℕ := 100000000000000000
def size : ℕ := 1099511627776
def rate : ℕ := 40714698330848896
def anchor : ℕ := 82195942055079696
def e₁ : ℕ := 234549440524
def e₂ : ℕ := 947984945417

def cheb : ℕ → Coeffs
  | 0 => [1]
  | 1 => [-1,2]
  | n+2 => plus (times [-2,4] (cheb (n+1))) (scale (-1) (cheb n))

theorem cheb_step (n : ℕ) (x : ℝ) :
    val (cheb (n+2)) x = 2*(2*x-1)*val (cheb (n+1)) x - val (cheb n) x := by
  rw [cheb, val_plus, val_times, val_scale]
  simp [val]; ring

def decode : ℕ → Coeffs → Coeffs
  | _, [] => []
  | i, a::f => plus (scale a (cheb i)) (decode (i+1) f)

/-- Linear correction to match the next piece exactly. -/
def join (f g : Coeffs) := plus f [0, evalZ g 0 - evalZ f 1]

def raw0 : Coeffs :=
  [ 124458974293645680, 2082188586049930, 23943497696517, -18635955996,
    10268946649, -225048854, 9390515, -318043,
    11834, -434, -2, -2,
    19, -28, 4, -5,
    0, -8, 7, -11,
    8, 11, 5 ]

def raw1 : Coeffs :=
  [ 133550061618896928, 7105917689935262, 122296994796331, 1879918613425,
    506139822998, -27172655725, 3205067339, -247661786,
    22085206, -1813244, 153122, -12698,
    1078, -111, 11, 12,
    -1, 3, 7, -4,
    11, 8, 4 ]

def raw2 : Coeffs :=
  [ 142418796520246784, 1644865148745070, 6763934499028, 58071647288,
    931437721, -1266751, 168456, -1703,
    17, 1, -11, 6,
    14, -28, 12, 10,
    1, 1, 6, -10,
    3, 19, 3 ]

def q0 : Coeffs :=
  [ 122400758344964676, 3972153175676592, 194183982033776, -3514296327040,
    1679671092224, -226338476032, 434781224960, -3208539037696,
    20032402030592, -101026713174016, 415559997980672, -1396350646222848,
    3819304675966976, -8455799072358400, 15052194864693248, -21369479321616384,
    23936419676291072, -20832309372518400, 13768909236731904, -6668812900368384,
    2229809581129728, -459595860410368, 43980465111040 ]

def q1 : Coeffs :=
  [ 126565097794417892, 13249484659008959, 983140239071520, -114235320110688,
    130761299944320, -48979999412736, 21774137927680, -11811206332416,
    24961205403648, -110622681858048, 441401787547648, -1431521795768320,
    3759213905969152, -7991768255561728, 13710267632320512, -18856044058902528,
    20573591280025600, -17531343537700864, 11396403662159872, -5449729383071744,
    1804848336994304, -369435906932736, 35184372088832 ]

def q2 : Coeffs :=
  [ 140780638167228131, 3236634229497102, 51473718036080, 1617832446208,
    120652461312, 30939806720, -457031786496, 4292939726848,
    -28594739576832, 139733556396032, -510714230865920, 1407861361999872,
    -2916953572245504, 4442501536546816, -4650217462824960, 2566088877408256,
    986633444786176, -3699392770998272, 4026789538037760, -2596084392132608,
    1050583360339968, -248489627877376, 26388279066624 ]

theorem decode0 : join (decode 0 raw0) (decode 0 raw1) = q0 := by decide +kernel
theorem decode1 : join (decode 0 raw1) (decode 0 raw2) = q1 := by decide +kernel
theorem decode2 : decode 0 raw2 = q2 := by decide +kernel

theorem bern0 : bern 21 (derivative q0) := by decide +kernel
theorem bern1 : bern 21 (derivative q1) := by decide +kernel
theorem bern2 : bern 21 (derivative q2) := by decide +kernel

noncomputable section

def lam : ℝ := (rate:ℝ) / base
def d : ℝ := (anchor:ℝ) / base
def left (l : ℕ) : ℝ := (l:ℝ) / size
def piece (f : Coeffs) (x : ℝ) := val f x / base

theorem base_pos : 0 < (base:ℝ) := by norm_num [base]
theorem size_pos : 0 < (size:ℝ) := by norm_num [size]
theorem rate_pos : 0 < lam := by norm_num [lam,rate,base]
theorem d_pos : 0 < d := by norm_num [d,anchor,base]

theorem piece_strict {f : Coeffs} (h : bern 21 (derivative f)) :
    StrictMonoOn (piece f) (Icc 0 1) :=
  fun _ hx _ hy hxy => div_lt_div_of_pos_right (strict_of_bern h hx hy hxy) base_pos

theorem piece_cont (f : Coeffs) : Continuous (piece f) :=
  (val_cont _).div_const _

theorem starts : d < piece q0 0 := by
  norm_num [piece,d,base,anchor,q0,val]

theorem joins : piece q0 1 = piece q1 0 ∧ piece q1 1 = piece q2 0 := by
  have he (f : Coeffs) : val f 1 = (evalZ f 1 : ℝ) := by simpa using val_Z f 1
  have hz (f : Coeffs) : val f 0 = (evalZ f 0 : ℝ) := by simpa using val_Z f 0
  simp only [piece,he,hz,show evalZ q0 1 = evalZ q1 0 by decide +kernel,
    show evalZ q1 1 = evalZ q2 0 by decide +kernel,and_self]

end
end Sharp.IID.Upper
