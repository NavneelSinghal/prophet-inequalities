module

public import ProphetSecretary.Proofs.FO.RootNumbers

/-! Small kernel evaluation experiments. No theorem about J depends on these trials. -/
@[expose] public section
namespace Sharp.FO.Quad.Batch

def coeff (j : ℕ) := Nat.factorial 96 / j * (2*N)^(96-j)
set_option maxRecDepth 8192 in
def expanded (x : ℕ) := 
    x * (coeff 1 +
    x * (coeff 2 +
    x * (coeff 3 +
    x * (coeff 4 +
    x * (coeff 5 +
    x * (coeff 6 +
    x * (coeff 7 +
    x * (coeff 8 +
    x * (coeff 9 +
    x * (coeff 10 +
    x * (coeff 11 +
    x * (coeff 12 +
    x * (coeff 13 +
    x * (coeff 14 +
    x * (coeff 15 +
    x * (coeff 16 +
    x * (coeff 17 +
    x * (coeff 18 +
    x * (coeff 19 +
    x * (coeff 20 +
    x * (coeff 21 +
    x * (coeff 22 +
    x * (coeff 23 +
    x * (coeff 24 +
    x * (coeff 25 +
    x * (coeff 26 +
    x * (coeff 27 +
    x * (coeff 28 +
    x * (coeff 29 +
    x * (coeff 30 +
    x * (coeff 31 +
    x * (coeff 32 +
    x * (coeff 33 +
    x * (coeff 34 +
    x * (coeff 35 +
    x * (coeff 36 +
    x * (coeff 37 +
    x * (coeff 38 +
    x * (coeff 39 +
    x * (coeff 40 +
    x * (coeff 41 +
    x * (coeff 42 +
    x * (coeff 43 +
    x * (coeff 44 +
    x * (coeff 45 +
    x * (coeff 46 +
    x * (coeff 47 +
    x * (coeff 48 +
    x * (coeff 49 +
    x * (coeff 50 +
    x * (coeff 51 +
    x * (coeff 52 +
    x * (coeff 53 +
    x * (coeff 54 +
    x * (coeff 55 +
    x * (coeff 56 +
    x * (coeff 57 +
    x * (coeff 58 +
    x * (coeff 59 +
    x * (coeff 60 +
    x * (coeff 61 +
    x * (coeff 62 +
    x * (coeff 63 +
    x * (coeff 64 +
    x * (coeff 65 +
    x * (coeff 66 +
    x * (coeff 67 +
    x * (coeff 68 +
    x * (coeff 69 +
    x * (coeff 70 +
    x * (coeff 71 +
    x * (coeff 72 +
    x * (coeff 73 +
    x * (coeff 74 +
    x * (coeff 75 +
    x * (coeff 76 +
    x * (coeff 77 +
    x * (coeff 78 +
    x * (coeff 79 +
    x * (coeff 80 +
    x * (coeff 81 +
    x * (coeff 82 +
    x * (coeff 83 +
    x * (coeff 84 +
    x * (coeff 85 +
    x * (coeff 86 +
    x * (coeff 87 +
    x * (coeff 88 +
    x * (coeff 89 +
    x * (coeff 90 +
    x * (coeff 91 +
    x * (coeff 92 +
    x * (coeff 93 +
    x * (coeff 94 +
    x * (coeff 95 +
    x * (coeff 96 +
    0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def cost (x : ℕ) := expanded (x / (S/(2*N))) * S / (Nat.factorial 96 * (2*N)^96)
set_option maxRecDepth 8192 in
def expandedLoss (x : ℕ) :=
  let v1 := x
  let v2 := v1*x/S
  let v3 := v2*x/S
  let v4 := v3*x/S
  let v5 := v4*x/S
  let v6 := v5*x/S
  let v7 := v6*x/S
  let v8 := v7*x/S
  let v9 := v8*x/S
  let v10 := v9*x/S
  let v11 := v10*x/S
  let v12 := v11*x/S
  let v13 := v12*x/S
  let v14 := v13*x/S
  let v15 := v14*x/S
  let v16 := v15*x/S
  let v17 := v16*x/S
  let v18 := v17*x/S
  let v19 := v18*x/S
  let v20 := v19*x/S
  let v21 := v20*x/S
  let v22 := v21*x/S
  let v23 := v22*x/S
  let v24 := v23*x/S
  let v25 := v24*x/S
  let v26 := v25*x/S
  let v27 := v26*x/S
  let v28 := v27*x/S
  let v29 := v28*x/S
  let v30 := v29*x/S
  let v31 := v30*x/S
  let v32 := v31*x/S
  let v33 := v32*x/S
  let v34 := v33*x/S
  let v35 := v34*x/S
  let v36 := v35*x/S
  let v37 := v36*x/S
  let v38 := v37*x/S
  let v39 := v38*x/S
  let v40 := v39*x/S
  let v41 := v40*x/S
  let v42 := v41*x/S
  let v43 := v42*x/S
  let v44 := v43*x/S
  let v45 := v44*x/S
  let v46 := v45*x/S
  let v47 := v46*x/S
  let v48 := v47*x/S
  let v49 := v48*x/S
  let v50 := v49*x/S
  let v51 := v50*x/S
  let v52 := v51*x/S
  let v53 := v52*x/S
  let v54 := v53*x/S
  let v55 := v54*x/S
  let v56 := v55*x/S
  let v57 := v56*x/S
  let v58 := v57*x/S
  let v59 := v58*x/S
  let v60 := v59*x/S
  let v61 := v60*x/S
  let v62 := v61*x/S
  let v63 := v62*x/S
  let v64 := v63*x/S
  let v65 := v64*x/S
  let v66 := v65*x/S
  let v67 := v66*x/S
  let v68 := v67*x/S
  let v69 := v68*x/S
  let v70 := v69*x/S
  let v71 := v70*x/S
  let v72 := v71*x/S
  let v73 := v72*x/S
  let v74 := v73*x/S
  let v75 := v74*x/S
  let v76 := v75*x/S
  let v77 := v76*x/S
  let v78 := v77*x/S
  let v79 := v78*x/S
  let v80 := v79*x/S
  let v81 := v80*x/S
  let v82 := v81*x/S
  let v83 := v82*x/S
  let v84 := v83*x/S
  let v85 := v84*x/S
  let v86 := v85*x/S
  let v87 := v86*x/S
  let v88 := v87*x/S
  let v89 := v88*x/S
  let v90 := v89*x/S
  let v91 := v90*x/S
  let v92 := v91*x/S
  let v93 := v92*x/S
  let v94 := v93*x/S
  let v95 := v94*x/S
  let v96 := v95*x/S
  v1/1 + (
  v2/2 + (
  v3/3 + (
  v4/4 + (
  v5/5 + (
  v6/6 + (
  v7/7 + (
  v8/8 + (
  v9/9 + (
  v10/10 + (
  v11/11 + (
  v12/12 + (
  v13/13 + (
  v14/14 + (
  v15/15 + (
  v16/16 + (
  v17/17 + (
  v18/18 + (
  v19/19 + (
  v20/20 + (
  v21/21 + (
  v22/22 + (
  v23/23 + (
  v24/24 + (
  v25/25 + (
  v26/26 + (
  v27/27 + (
  v28/28 + (
  v29/29 + (
  v30/30 + (
  v31/31 + (
  v32/32 + (
  v33/33 + (
  v34/34 + (
  v35/35 + (
  v36/36 + (
  v37/37 + (
  v38/38 + (
  v39/39 + (
  v40/40 + (
  v41/41 + (
  v42/42 + (
  v43/43 + (
  v44/44 + (
  v45/45 + (
  v46/46 + (
  v47/47 + (
  v48/48 + (
  v49/49 + (
  v50/50 + (
  v51/51 + (
  v52/52 + (
  v53/53 + (
  v54/54 + (
  v55/55 + (
  v56/56 + (
  v57/57 + (
  v58/58 + (
  v59/59 + (
  v60/60 + (
  v61/61 + (
  v62/62 + (
  v63/63 + (
  v64/64 + (
  v65/65 + (
  v66/66 + (
  v67/67 + (
  v68/68 + (
  v69/69 + (
  v70/70 + (
  v71/71 + (
  v72/72 + (
  v73/73 + (
  v74/74 + (
  v75/75 + (
  v76/76 + (
  v77/77 + (
  v78/78 + (
  v79/79 + (
  v80/80 + (
  v81/81 + (
  v82/82 + (
  v83/83 + (
  v84/84 + (
  v85/85 + (
  v86/86 + (
  v87/87 + (
  v88/88 + (
  v89/89 + (
  v90/90 + (
  v91/91 + (
  v92/92 + (
  v93/93 + (
  v94/94 + (
  v95/95 + (
  v96/96 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem loss_eq (x : ℕ) : expandedLoss x = loss x := by rfl

def logLowExpanded (u : ℕ) :=
  let k := level 17 u
  k * expandedLoss (S/2) + expandedLoss (S-u*2^k)
def upperFast (i : ℕ) :=
  let u := node (2*i)
  let d := divisor 74544032 u (logLowExpanded u)
  (74544032 * S^3 + d - 1) / d
def lowerFast (i : ℕ) :=
  let u := node (2*i+1)
  74544034 * S^3 / divisor 74544034 u (logLowExpanded u + 289*(level 17 u+1))

lemma logLow_eq (u : ℕ) : logLowExpanded u = logLow u := by
  simp only [logLowExpanded, loss_eq, logLow]

lemma lowerFast_eq : lowerFast = mid := by
  funext i
  simp only [lowerFast, logLow_eq, mid, lower, logHigh]

lemma upperFast_eq (i : ℕ) : upperFast i = upper (node (2*i)) := by
  simp only [upperFast, logLow_eq, upper]

lemma trap_sum (k i : ℕ) : block trap k i + upperFast i =
    2 * block upperFast k i + upperFast (i + 2^k) := by
  induction k generalizing i with
  | zero =>
    simp only [block, pow_zero, upperFast_eq, trap]
    omega
  | succ k ih =>
    simp only [block]
    rw [pow_succ, mul_two, ← add_assoc i]
    have h₁ := ih i
    have h₂ := ih (i + 2^k)
    omega

def Pair (n i a b : ℕ) : Prop :=
  block upperFast n i = a ∧ block lowerFast n i = b

instance (n i a b : ℕ) : Decidable (Pair n i a b) := by unfold Pair; infer_instance

lemma join {n i a b c d : ℕ} (h : Pair n i a b) (h' : Pair n (i + 2^n) c d) :
    Pair (n+1) i (a+c) (b+d) := by
  simp only [Pair, block, h.1, h.2, h'.1, h'.2, and_self]

end Sharp.FO.Quad.Batch
