import RischTragerBronstein.Mixed.KXPellExample
import RischTragerBronstein.Mixed.KXPellDDecide

/-!
# Examples: the Mordell–Weil exception decided by the Manin certificate with `diff` steps

Tower `x`, `t = eˣ`.

* `θ² = t⁵ − t³ + x²`, integrand `θ / (x (t − 1))`, i.e. `∫ √(e⁵ˣ − e³ˣ + x²) / (x (eˣ − 1)) dx`.
  There is no algebraic functional (`kxPellOK` fails); the certificate `cert53` has four `diff`
  steps. **`not_elementary_pellD53`**.
* `θ² = t⁵ − t + x²`, integrand `θ / (x (t − 1)(t + 1))`, i.e.
  `∫ √(e⁵ˣ − eˣ + x²) / (x (e²ˣ − 1)) dx`: two poles in one class (residues `1/2`, `1/2`); the
  certificate `[s5_0, …, s5_4]`, `mu5` for the points above `0`, `1`, `−1` reads the point above
  `1`. **`not_elementary_pellD5two`**.

The certificates (with polynomial entries) were computed by `agents/a59/certgen.py` (sympy), the
same prolongation as `pellDSearch`; every check is `decide +kernel`. For the second example the
kernel checks the conditions of each step separately (`stepD_of`, `runD_step`, `pellDChk_of`):
the whole check in one reduction exceeds 6 GB.

`MTower.kxMNm_ne_zero`: under `kxOK`, `kxConst`, `kxRepOK` every pole has a non-zero
multiplicity `kxMNm` (which the kernel does not evaluate).
-/

set_option linter.style.longLine false

namespace PellManin

variable {α : Type*} (O : COps α)

lemma stepD_of (A T : GPoly α) (g n : ℕ) (rows : List (List α)) (s : StepD α)
    (h1 : (List.range n).all (fun k ↦
      O.isZero (O.add (phiC O s.2.1 (eq0 O A k)) (O.neg (comb O s.1 rows k)))) = true)
    (h2 : (List.range (g + 1)).all (fun k ↦ O.isZero (phiC O s.2.1 (eqQT O A T k))) = true)
    (h3 : (List.range n).all (fun k ↦ O.isZero (O.add
      (O.add (O.deriv (comb O s.1 rows k)) (phiC O s.2.1 (eqS O A k)))
      (O.neg (s.2.2.getD k O.zero)))) = true) :
    stepD O A T g n rows s = some s.2.2 := by
  unfold stepD
  rw [h1, h2, h3]
  rfl

lemma runD_step (A T : GPoly α) (g n : ℕ) (rows rows' : List (List α)) (s : StepD α)
    (ss : List (StepD α)) (r : List α) (h : stepD O A T g n rows s = some r)
    (hr : rows ++ [r] = rows') :
    runD O A T g n (s :: ss) rows = runD O A T g n ss rows' := by
  subst hr
  simp only [runD, h]

lemma pellDChk_of (A : GPoly α) (g : ℕ) (ts : List α) (c : α) (steps : List (StepD α))
    (mu : List α) (rows : List (List α))
    (hts : ts.all (fun t ↦ O.isZero (O.deriv t)) = true)
    (hrun : runD O A (prodT O ts) g (g + ts.length) steps [] = some rows)
    (hν : O.isZero (comb O mu rows 0) = false)
    (hfin : (List.range (g + ts.length)).all (fun k ↦
      O.isZero (O.add (comb O mu rows k) (O.neg (O.mul (comb O mu rows 0) (powC O c k))))) =
        true) :
    pellDChk O A g ts c steps mu = true := by
  unfold pellDChk
  rw [hts, hrun]
  simp only [hν, hfin, Bool.not_false, Bool.and_self]

lemma all5 (f : ℕ → Bool) (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true)
    (h3 : f 3 = true) (h4 : f 4 = true) : (List.range 5).all f = true := by
  simp [List.range_succ, h0, h1, h2, h3, h4]

end PellManin

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every pole has a non-zero multiplicity** (under the checks of `kxDecide`). -/
theorem MTower.kxMNm_ne_zero (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]
    (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOK Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (q : ℕ) (hq : q < cs.length) : kxMNm Fc ks m g A B kt l cs q ≠ 0 := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  intro h0
  obtain ⟨-, hκ, hc0'⟩ := kxRep_spec (Fc := Fc) (ks := ks) m g A B kt l cs hrep q hq
  have hm := kxMNm_eq (Fc := Fc) (ks := ks) m g A B kt l cs q hq hc0'
  rw [h0, Nat.cast_zero, eq_comm, mul_eq_zero] at hm
  rcases hm with h | h
  · exact (kxDenM_pos (Fc := Fc) (ks := ks) m g A B kt l cs).ne' (by exact_mod_cast h)
  · rw [h] at hκ; simp at hκ
    exact T.kxK_ne m MS.hyp hk A B kt l cs hok hcst q hq hκ

end Curves.MT

namespace Curves.MT.KXEx

open Curves Curves.LT Curves.MT CPoly Sup Polynomial Differential Tower.NestM PellManin

/-- `A(t) = t⁵ − t³ + x²`. -/
def A53 : GPoly (LC 0) := [x2, c0, c0, cm1, c0, c1]

-- No algebraic functional: `kxDecidePell` does not answer; the certificate with `diff` steps is
-- found.
#guard kxDecide Fc ks lv 0 xc A53 Bmw 0 0 [c1] [17, 19, 23] 30 (fun _ ↦ 2) = none
#guard !kxPellOK Fc ks lv 0 xc A53 Bmw 0 0 [c1]
#guard kxPellDOK Fc ks lv 0 xc A53 Bmw 0 0 [c1]
-- Two poles in one class.
#guard !kxPellOK Fc ks lv 0 xc A5 Bmw 0 0 [c1, cm1]
#guard kxPellDOK Fc ks lv 0 xc A5 Bmw 0 0 [c1, cm1]

set_option maxRecDepth 200000 in
lemma hsqc53 : GPoly.squarefreeCheck (MO Fc ks 0) A53 = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hdeg53 : degG (MO Fc ks 0) A53 = 5 := by decide +kernel

/-- The certificate for `A53`, the points above `0`, `1`, reading `1`: four `diff` steps
`(lam, w, row)` and the final combination. -/
def cert53 : List (StepD (LC 0)) × List (LC 0) :=
  ([
    ([],
      [[([-30, 0, -45], [1])], [([0, 0, -125], [1])], [([-18, 0, -27], [1])], [([0, 0, -75],
       [1])], [([0, 0, 0, 0, -200], [1])], [([0, 0, -45, 0, 45], [1])], [([0, 0, 0, 0, -75],
       [1])], [([0, 0, -27, 0, 72], [1])], []],
      [[([0, -60, 0, -90], [1])], [([0, 0, 0, -250], [1])], [([0, -36, 0, -54], [1])],
       [([0, 0, 0, -150], [1])]]),
    ([],
      [[([30], [1])], [([0, 0, 80], [1])], [([18], [1])], [([0, 0, 48], [1])],
       [([0, 0, -27, 0, 200], [1])], [([0, 0, 18], [1])], [([0, 0, -27, 0, 120], [1])], [],
       [([0, 0, -27, 0, 72], [1])]],
      [[([0, 60], [1])], [([0, 0, 0, 160], [1])], [([0, 36], [1])], [([0, 0, 0, 96], [1])]]),
    ([[([0, 300, 0, -352], [1])], [([0, 381, 0, -316], [1])]],
      [[([162, 0, -5508, 0, 13536], [1])], [([-972, 0, -2988, 0, 14880], [1])],
       [([-486, 0, -3132, 0, 11808], [1])], [([0, 0, -4212, 0, 11232], [1])],
       [([0, 0, -972, 0, 4032, 0, -3840], [1])], [([0, 0, -1944, 0, 4320, 0, 2304], [1])], [], [],
       []],
      [[([0, 10044, 0, -110376, 0, 217152], [1])], [([0, -1944, 0, -62136, 0, 254400], [1])],
       [([0, 4860, 0, -65880, 0, 137664], [1])], [([0, 0, 0, -42120, 0, 157248], [1])]]),
    ([[([-72, 0, 84, 0, -160], [1])], [([-72, 0, 3, 0, -196], [1])]],
      [[([0, -1026, 0, 36, 0, 7200], [1])], [([0, 108, 0, -2484, 0, 5856], [1])],
       [([0, 486, 0, -2916, 0, 4320], [1])], [([0, 0, 0, -1836, 0, 4896], [1])],
       [([0, 0, 0, -5076, 0, 12096, 0, 3840], [1])], [], [([0, 0, 0, -1944, 0, 4320, 0, 2304],
       [1])], [], []],
      [[([0, 0, 2808, 0, -48528, 0, 115200], [1])], [([0, 0, 19656, 0, -107568, 0, 72192], [1])],
       [([0, 0, 3888, 0, -34992, 0, 69120], [1])], [([0, 0, 11664, 0, -65232, 0, 46080], [1])]])],
    [[([168, 0, -1588, 0, 3488], [1])], [([168, 0, -1507, 0, 3524], [1])], [([0, 0, 1], [1])],
     [([0, 1], [1])]])

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
/-- **The certificate with `diff` steps for `t⁵ − t³ + x²`**, kernel-checked. -/
lemma hchk53 : pellDChk (MO Fc ks 0) A53 2 (kxPellTs Fc ks 0 [c1]) (kqC Fc ks 0 [c1] 0)
    cert53.1 cert53.2 = true := by decide +kernel

/-- Step 0 of the certificate for `A5`, the points above `0`, `1`, `−1`. -/
def s5_0 : StepD (LC 0) :=
  ([],
    [[([-80, 0, 0, 0, -125], [1])], [([0, 0, -96, 0, 0, 0, -150], [1])], [([-16, 0, 0, 0, -125],
     [1])], [([0, 0, -16, 0, 0, 0, -150], [1])], [([-16, 0, 0, 0, -25], [1])],
     [([0, 0, -16, 0, 0, 0, -25], [1])], [([-16, 0, 0, 0, -29, 0, 0, 0, 150], [1])],
     [([0, 0, 0, 0, 0, 0, -25], [1])], [([-16, 0, 0, 0, -9, 0, 0, 0, 150], [1])], []],
    [[([0, -160, 0, 0, 0, -250], [1])], [([0, 0, 0, -192, 0, 0, 0, -300], [1])],
     [([0, -32, 0, 0, 0, -250], [1])], [([0, 0, 0, -32, 0, 0, 0, -300], [1])],
     [([0, -32, 0, 0, 0, -50], [1])]])

/-- Step 1 of the certificate for `A5`, the points above `0`, `1`, `−1`. -/
def s5_1 : StepD (LC 0) :=
  ([],
    [[([0, 0, -80, 0, 0, 0, -125], [1])], [([-16, 0, 0, 0, -105], [1])],
     [([0, 0, -16, 0, 0, 0, -125], [1])], [([-16, 0, 0, 0, -25], [1])],
     [([0, 0, -16, 0, 0, 0, -25], [1])], [([-16, 0, 0, 0, -25, 0, 0, 0, 125], [1])],
     [([0, 0, 0, 0, 0, 0, -20], [1])], [([-16, 0, 0, 0, -9, 0, 0, 0, 125], [1])], [],
     [([-16, 0, 0, 0, -9, 0, 0, 0, 150], [1])]],
    [[([0, 0, 0, -160, 0, 0, 0, -250], [1])], [([0, -32, 0, 0, 0, -210], [1])],
     [([0, 0, 0, -32, 0, 0, 0, -250], [1])], [([0, -32, 0, 0, 0, -50], [1])],
     [([0, 0, 0, -32, 0, 0, 0, -50], [1])]])

/-- Step 2 of the certificate for `A5`, the points above `0`, `1`, `−1`. -/
def s5_2 : StepD (LC 0) :=
  ([[([0, 0, 32, 0, 0, 0, -442, 0, 0, 0, -2000], [1])], [([-112, 0, 0, 0, 397, 0, 0, 0, 2750], [1])]],
    [[([0, -8960, 0, 0, 0, -27040, 0, 0, 0, 71625, 0, 0, 0, 206250], [1])],
     [([0, 0, 0, -18432, 0, 0, 0, -42368, 0, 0, 0, 154800, 0, 0, 0, 300000], [1])],
     [([0, -1792, 0, 0, 0, -23008, 0, 0, 0, 4425, 0, 0, 0, 206250], [1])],
     [([0, 0, 0, -3072, 0, 0, 0, -33728, 0, 0, 0, 10800, 0, 0, 0, 300000], [1])],
     [([0, -1792, 0, 0, 0, 992, 0, 0, 0, 17925, 0, 0, 0, -18750], [1])],
     [([0, 0, 0, -3072, 0, 0, 0, -1728, 0, 0, 0, 28800], [1])],
     [([0, 0, 0, 0, 0, -2240, 0, 0, 0, -1260, 0, 0, 0, 21000], [1])], [], [], []],
    [[([0, 0, 20480, 0, 0, 0, 136320, 0, 0, 0, -1053000, 0, 0, 0, -2400000], [1])],
     [([3584, 0, 0, 0, -13504, 0, 0, 0, -949690, 0, 0, 0, -482100, 0, 0, 0, 10800000], [1])],
     [([0, 0, 4096, 0, 0, 0, 104064, 0, 0, 0, -131400, 0, 0, 0, -2400000], [1])],
     [([3584, 0, 0, 0, -46784, 0, 0, 0, -997210, 0, 0, 0, 789900, 0, 0, 0, 10800000], [1])],
     [([0, 0, 4096, 0, 0, 0, 40064, 0, 0, 0, -203400, 0, 0, 0, -600000], [1])]])

/-- Step 3 of the certificate for `A5`, the points above `0`, `1`, `−1`. -/
def s5_3 : StepD (LC 0) :=
  ([[([0, 0, 6656, 0, 0, 0, 41264, 0, 0, 0, 384865, 0, 0, 0, -612150, 0, 0, 0, -5880000], [1])],
 [([512, 0, 0, 0, -30320, 0, 0, 0, -611377, 0, 0, 0, 455550, 0, 0, 0, 7410000], [1])],
 [([0, 16, 0, 0, 0, 9, 0, 0, 0, -150], [1])]],
    [[([0, -102400, 0, 0, 0, 576000, 0, 0, 0, 2665200, 0, 0, 0, -11661300, 0, 0, 0, -16290000, 0, 0, 0, 60750000],
     [1])],
     [([0, 0, 0, 368640, 0, 0, 0, 1233920, 0, 0, 0, -5873760, 0, 0, 0, -18988800, 0, 0, 0, 23760000, 0, 0, 0, 72000000],
     [1])],
     [([0, -20480, 0, 0, 0, 668160, 0, 0, 0, 1155120, 0, 0, 0, -12525300, 0, 0, 0, -9090000, 0, 0, 0, 60750000],
     [1])],
     [([0, 0, 0, 61440, 0, 0, 0, 888320, 0, 0, 0, -210960, 0, 0, 0, -15748800, 0, 0, 0, -3240000, 0, 0, 0, 72000000],
     [1])],
     [([0, -20480, 0, 0, 0, 53760, 0, 0, 0, 463920, 0, 0, 0, -1199700, 0, 0, 0, -2610000, 0, 0, 0, 6750000],
     [1])],
     [([0, 0, 0, 61440, 0, 0, 0, 69120, 0, 0, 0, -1132560, 0, 0, 0, -648000, 0, 0, 0, 5400000],
     [1])], [], [], [], []],
    [[([0, 0, -2662400, 0, 0, 0, -7091200, 0, 0, 0, 168271200, 0, 0, 0, 177062400, 0, 0, 0, -1349280000, 0, 0, 0, -396000000],
     [1])],
     [([40960, 0, 0, 0, -2257920, 0, 0, 0, 3886240, 0, 0, 0, 161192520, 0, 0, 0, -374536800, 0, 0, 0, -1506060000, 0, 0, 0, 3744000000],
     [1])],
     [([0, 0, -532480, 0, 0, 0, -1745920, 0, 0, 0, 32364000, 0, 0, 0, 71654400, 0, 0, 0, -240480000, 0, 0, 0, -396000000],
     [1])],
     [([40960, 0, 0, 0, 199680, 0, 0, 0, 9415840, 0, 0, 0, 25285320, 0, 0, 0, -478216800, 0, 0, 0, -426060000, 0, 0, 0, 3744000000],
     [1])],
     [([0, 0, -532480, 0, 0, 0, -107520, 0, 0, 0, 36050400, 0, 0, 0, -18950400, 0, 0, 0, -309600000, 0, 0, 0, 324000000],
     [1])]])

/-- Step 4 of the certificate for `A5`, the points above `0`, `1`, `−1`. -/
def s5_4 : StepD (LC 0) :=
  ([[([0, 0, 425984, 0, 0, 0, 3713024, 0, 0, 0, 14432512, 0, 0, 0, -122386800, 0, 0, 0, -1691358000, 0, 0, 0, 1180620000, 0, 0, 0, 18072000000],
 [1])],
 [([32768, 0, 0, 0, -2238464, 0, 0, 0, -49251328, 0, 0, 0, 55069104, 0, 0, 0, 2451901200, 0, 0, 0, -545580000, 0, 0, 0, -22662000000],
 [1])], [([0, 1024, 0, 0, 0, 2304, 0, 0, 0, -56628, 0, 0, 0, -43200, 0, 0, 0, 450000], [1])],
 [([0, -16, 0, 0, 0, -9, 0, 0, 0, 150], [1])]],
    [[([0, -4915200, 0, 0, 0, -13209600, 0, 0, 0, 125280000, 0, 0, 0, 288219600, 0, 0, 0, -1097614800, 0, 0, 0, -1981260000, 0, 0, 0, 3321000000, 0, 0, 0, 4050000000],
     [1])], [],
     [([0, -983040, 0, 0, 0, -6574080, 0, 0, 0, 18420480, 0, 0, 0, 164503440, 0, 0, 0, -95806800, 0, 0, 0, -1398060000, 0, 0, 0, 81000000, 0, 0, 0, 4050000000],
     [1])], [],
     [([0, -983040, 0, 0, 0, -6574080, 0, 0, 0, 18420480, 0, 0, 0, 164503440, 0, 0, 0, -95806800, 0, 0, 0, -1398060000, 0, 0, 0, 81000000, 0, 0, 0, 4050000000],
     [1])], [], [], [], [], []],
    [[([0, 0, -39321600, 0, 0, 0, -211353600, 0, 0, 0, 3006720000, 0, 0, 0, 9223027200, 0, 0, 0, -43904592000, 0, 0, 0, -95100480000, 0, 0, 0, 185976000000, 0, 0, 0, 259200000000],
     [1])],
     [([1966080, 0, 0, 0, 65740800, 0, 0, 0, -331568640, 0, 0, 0, -4277089440, 0, 0, 0, 3257431200, 0, 0, 0, 58718520000, 0, 0, 0, -4050000000, 0, 0, 0, -234900000000],
     [1])],
     [([0, 0, -7864320, 0, 0, 0, -105185280, 0, 0, 0, 442091520, 0, 0, 0, 5264110080, 0, 0, 0, -3832272000, 0, 0, 0, -67106880000, 0, 0, 0, 4536000000, 0, 0, 0, 259200000000],
     [1])],
     [([1966080, 0, 0, 0, 65740800, 0, 0, 0, -331568640, 0, 0, 0, -4277089440, 0, 0, 0, 3257431200, 0, 0, 0, 58718520000, 0, 0, 0, -4050000000, 0, 0, 0, -234900000000],
     [1])],
     [([0, 0, -7864320, 0, 0, 0, -105185280, 0, 0, 0, 442091520, 0, 0, 0, 5264110080, 0, 0, 0, -3832272000, 0, 0, 0, -67106880000, 0, 0, 0, 4536000000, 0, 0, 0, 259200000000],
     [1])]])

/-- The final combination of the certificate for `A5`, reading the point above `1`. -/
def mu5 : List (LC 0) :=
  [[([0, 0, 24313856, 0, 0, 0, 298913792, 0, 19660800, 0, -242337536, 0, 33177600, 0, -21389961552, 0, -534297600, 0, -187393162800, 0, -618580800, 0, 346843548000, 0, 5009040000, 0, 8433479880000, 0, 2916000000, 0, -2360286000000, 0, -16200000000, 0, -75902400000000],
   [1])],
   [([5046272, 0, 0, 0, -138481664, 0, -19660800, 0, -3700488448, 0, -33177600, 0, 5874567504, 0, 534297600, 0, 372613206576, 0, 618580800, 0, 86051556000, 0, -5009040000, 0, -11830075560000, 0, -2916000000, 0, -967842000000, 0, 16200000000, 0, 95180400000000],
   [1])],
   [([0, 65536, 0, 0, 0, 294912, 0, 0, 0, -7593216, 0, 0, 0, -20596032, 0, 0, 0, 260416800, 0, 0, 0, 246240000, 0, 0, 0, -1890000000],
   [1])], [([0, -1024, 0, 0, 0, -2880, 0, 0, 0, 75504, 0, 0, 0, 59400, 0, 0, 0, -630000], [1])],
   [([0, -16, 0, 0, 0, -9, 0, 0, 0, 150], [1])]]

/-- The abscissae `0`, `1`, `−1`. -/
def ts5 : List (LC 0) := kxPellTs Fc ks 0 [c1, cm1]

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_0a : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_0.2.1 (eq0 (MO Fc ks 0) A5 k))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_0.1 [] k)))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_0b : (List.range (2 + 1)).all (fun k ↦ (MO Fc ks 0).isZero
    (phiC (MO Fc ks 0) s5_0.2.1 (eqQT (MO Fc ks 0) A5 (prodT (MO Fc ks 0) ts5) k))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_0c : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_0.1 [] k))
      (phiC (MO Fc ks 0) s5_0.2.1 (eqS (MO Fc ks 0) A5 k)))
      ((MO Fc ks 0).neg (s5_0.2.2.getD k (MO Fc ks 0).zero)))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_1a : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_1.2.1 (eq0 (MO Fc ks 0) A5 k))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_1.1 [s5_0.2.2] k)))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_1b : (List.range (2 + 1)).all (fun k ↦ (MO Fc ks 0).isZero
    (phiC (MO Fc ks 0) s5_1.2.1 (eqQT (MO Fc ks 0) A5 (prodT (MO Fc ks 0) ts5) k))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_1c : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_1.1 [s5_0.2.2] k))
      (phiC (MO Fc ks 0) s5_1.2.1 (eqS (MO Fc ks 0) A5 k)))
      ((MO Fc ks 0).neg (s5_1.2.2.getD k (MO Fc ks 0).zero)))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_2a : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_2.2.1 (eq0 (MO Fc ks 0) A5 k))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_2.1 [s5_0.2.2, s5_1.2.2] k)))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_2b : (List.range (2 + 1)).all (fun k ↦ (MO Fc ks 0).isZero
    (phiC (MO Fc ks 0) s5_2.2.1 (eqQT (MO Fc ks 0) A5 (prodT (MO Fc ks 0) ts5) k))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_2c : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_2.1 [s5_0.2.2, s5_1.2.2] k))
      (phiC (MO Fc ks 0) s5_2.2.1 (eqS (MO Fc ks 0) A5 k)))
      ((MO Fc ks 0).neg (s5_2.2.2.getD k (MO Fc ks 0).zero)))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3a_0 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_3.2.1 (eq0 (MO Fc ks 0) A5 0))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3a_1 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_3.2.1 (eq0 (MO Fc ks 0) A5 1))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3a_2 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_3.2.1 (eq0 (MO Fc ks 0) A5 2))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3a_3 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_3.2.1 (eq0 (MO Fc ks 0) A5 3))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] 3))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3a_4 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_3.2.1 (eq0 (MO Fc ks 0) A5 4))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] 4))) = true := by
  decide +kernel

lemma h5_3a : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_3.2.1 (eq0 (MO Fc ks 0) A5 k))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] k)))) = true :=
  all5 _ h5_3a_0 h5_3a_1 h5_3a_2 h5_3a_3 h5_3a_4

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3b : (List.range (2 + 1)).all (fun k ↦ (MO Fc ks 0).isZero
    (phiC (MO Fc ks 0) s5_3.2.1 (eqQT (MO Fc ks 0) A5 (prodT (MO Fc ks 0) ts5) k))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3c_0 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] 0))
      (phiC (MO Fc ks 0) s5_3.2.1 (eqS (MO Fc ks 0) A5 0)))
      ((MO Fc ks 0).neg (s5_3.2.2.getD 0 (MO Fc ks 0).zero))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3c_1 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] 1))
      (phiC (MO Fc ks 0) s5_3.2.1 (eqS (MO Fc ks 0) A5 1)))
      ((MO Fc ks 0).neg (s5_3.2.2.getD 1 (MO Fc ks 0).zero))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3c_2 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] 2))
      (phiC (MO Fc ks 0) s5_3.2.1 (eqS (MO Fc ks 0) A5 2)))
      ((MO Fc ks 0).neg (s5_3.2.2.getD 2 (MO Fc ks 0).zero))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3c_3 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] 3))
      (phiC (MO Fc ks 0) s5_3.2.1 (eqS (MO Fc ks 0) A5 3)))
      ((MO Fc ks 0).neg (s5_3.2.2.getD 3 (MO Fc ks 0).zero))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_3c_4 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] 4))
      (phiC (MO Fc ks 0) s5_3.2.1 (eqS (MO Fc ks 0) A5 4)))
      ((MO Fc ks 0).neg (s5_3.2.2.getD 4 (MO Fc ks 0).zero))) = true := by
  decide +kernel

lemma h5_3c : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_3.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2] k))
      (phiC (MO Fc ks 0) s5_3.2.1 (eqS (MO Fc ks 0) A5 k)))
      ((MO Fc ks 0).neg (s5_3.2.2.getD k (MO Fc ks 0).zero)))) = true :=
  all5 _ h5_3c_0 h5_3c_1 h5_3c_2 h5_3c_3 h5_3c_4

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4a_0 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_4.2.1 (eq0 (MO Fc ks 0) A5 0))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4a_1 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_4.2.1 (eq0 (MO Fc ks 0) A5 1))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4a_2 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_4.2.1 (eq0 (MO Fc ks 0) A5 2))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4a_3 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_4.2.1 (eq0 (MO Fc ks 0) A5 3))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] 3))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4a_4 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_4.2.1 (eq0 (MO Fc ks 0) A5 4))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] 4))) = true := by
  decide +kernel

lemma h5_4a : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (phiC (MO Fc ks 0) s5_4.2.1 (eq0 (MO Fc ks 0) A5 k))
      ((MO Fc ks 0).neg (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] k)))) = true :=
  all5 _ h5_4a_0 h5_4a_1 h5_4a_2 h5_4a_3 h5_4a_4

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4b : (List.range (2 + 1)).all (fun k ↦ (MO Fc ks 0).isZero
    (phiC (MO Fc ks 0) s5_4.2.1 (eqQT (MO Fc ks 0) A5 (prodT (MO Fc ks 0) ts5) k))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4c_0 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] 0))
      (phiC (MO Fc ks 0) s5_4.2.1 (eqS (MO Fc ks 0) A5 0)))
      ((MO Fc ks 0).neg (s5_4.2.2.getD 0 (MO Fc ks 0).zero))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4c_1 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] 1))
      (phiC (MO Fc ks 0) s5_4.2.1 (eqS (MO Fc ks 0) A5 1)))
      ((MO Fc ks 0).neg (s5_4.2.2.getD 1 (MO Fc ks 0).zero))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4c_2 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] 2))
      (phiC (MO Fc ks 0) s5_4.2.1 (eqS (MO Fc ks 0) A5 2)))
      ((MO Fc ks 0).neg (s5_4.2.2.getD 2 (MO Fc ks 0).zero))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4c_3 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] 3))
      (phiC (MO Fc ks 0) s5_4.2.1 (eqS (MO Fc ks 0) A5 3)))
      ((MO Fc ks 0).neg (s5_4.2.2.getD 3 (MO Fc ks 0).zero))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma h5_4c_4 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] 4))
      (phiC (MO Fc ks 0) s5_4.2.1 (eqS (MO Fc ks 0) A5 4)))
      ((MO Fc ks 0).neg (s5_4.2.2.getD 4 (MO Fc ks 0).zero))) = true := by
  decide +kernel

lemma h5_4c : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add ((MO Fc ks 0).add
      ((MO Fc ks 0).deriv (comb (MO Fc ks 0) s5_4.1 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] k))
      (phiC (MO Fc ks 0) s5_4.2.1 (eqS (MO Fc ks 0) A5 k)))
      ((MO Fc ks 0).neg (s5_4.2.2.getD k (MO Fc ks 0).zero)))) = true :=
  all5 _ h5_4c_0 h5_4c_1 h5_4c_2 h5_4c_3 h5_4c_4

lemma hrun5 : runD (MO Fc ks 0) A5 (prodT (MO Fc ks 0) ts5) 2 (2 + ts5.length)
    [s5_0, s5_1, s5_2, s5_3, s5_4] [] = some [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] := by
  rw [runD_step _ _ _ _ _ [] [s5_0.2.2] s5_0 _ _
      (stepD_of _ _ _ _ _ _ s5_0 h5_0a h5_0b h5_0c) rfl,
    runD_step _ _ _ _ _ [s5_0.2.2] [s5_0.2.2, s5_1.2.2] s5_1 _ _
      (stepD_of _ _ _ _ _ _ s5_1 h5_1a h5_1b h5_1c) rfl,
    runD_step _ _ _ _ _ [s5_0.2.2, s5_1.2.2] [s5_0.2.2, s5_1.2.2, s5_2.2.2] s5_2 _ _
      (stepD_of _ _ _ _ _ _ s5_2 h5_2a h5_2b h5_2c) rfl,
    runD_step _ _ _ _ _ [s5_0.2.2, s5_1.2.2, s5_2.2.2] [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] s5_3 _ _
      (stepD_of _ _ _ _ _ _ s5_3 h5_3a h5_3b h5_3c) rfl,
    runD_step _ _ _ _ _ [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2] [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] s5_4 _ _
      (stepD_of _ _ _ _ _ _ s5_4 h5_4a h5_4b h5_4c) rfl]
  rfl

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma hts5 : ts5.all (fun t ↦ (MO Fc ks 0).isZero ((MO Fc ks 0).deriv t)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma hnu5 : (MO Fc ks 0).isZero (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma hfin5_0 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 0)
      ((MO Fc ks 0).neg ((MO Fc ks 0).mul (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 0)
        (PellManin.powC (MO Fc ks 0) (kqC Fc ks 0 [c1, cm1] 0) 0)))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma hfin5_1 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 1)
      ((MO Fc ks 0).neg ((MO Fc ks 0).mul (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 0)
        (PellManin.powC (MO Fc ks 0) (kqC Fc ks 0 [c1, cm1] 0) 1)))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma hfin5_2 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 2)
      ((MO Fc ks 0).neg ((MO Fc ks 0).mul (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 0)
        (PellManin.powC (MO Fc ks 0) (kqC Fc ks 0 [c1, cm1] 0) 2)))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma hfin5_3 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 3)
      ((MO Fc ks 0).neg ((MO Fc ks 0).mul (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 0)
        (PellManin.powC (MO Fc ks 0) (kqC Fc ks 0 [c1, cm1] 0) 3)))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
lemma hfin5_4 : (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 4)
      ((MO Fc ks 0).neg ((MO Fc ks 0).mul (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 0)
        (PellManin.powC (MO Fc ks 0) (kqC Fc ks 0 [c1, cm1] 0) 4)))) = true := by
  decide +kernel

lemma hfin5 : (List.range (2 + ts5.length)).all (fun k ↦ (MO Fc ks 0).isZero
    ((MO Fc ks 0).add (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] k)
      ((MO Fc ks 0).neg ((MO Fc ks 0).mul (comb (MO Fc ks 0) mu5 [s5_0.2.2, s5_1.2.2, s5_2.2.2, s5_3.2.2, s5_4.2.2] 0)
        (PellManin.powC (MO Fc ks 0) (kqC Fc ks 0 [c1, cm1] 0) k))))) = true :=
  all5 _ hfin5_0 hfin5_1 hfin5_2 hfin5_3 hfin5_4

/-- **The certificate with `diff` steps for `t⁵ − t + x²` and the poles `1`, `−1`**, reading the
point above `1`; kernel-checked. -/
lemma hchk5two : pellDChk (MO Fc ks 0) A5 2 ts5 (kqC Fc ks 0 [c1, cm1] 0)
    [s5_0, s5_1, s5_2, s5_3, s5_4] mu5 = true :=
  pellDChk_of (MO Fc ks 0) A5 2 ts5 (kqC Fc ks 0 [c1, cm1] 0) _ mu5 _ hts5 hrun5 hnu5 hfin5

set_option maxRecDepth 200000 in
lemma hok53 : kxOK Fc ks 0 A53 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hcst53 : kxConst Fc ks 0 xc A53 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hrep53 : kxRepOK Fc ks 0 xc A53 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hz53 : kxZ Fc ks lv 0 A53 = some zz :=
  @of_decide_eq_true _ ((inferInstance : DecidableEq (Option (GPoly (GFrac ℚ))))
    (kxZ Fc ks lv 0 A53) (some zz)) (by decide +kernel)

set_option maxRecDepth 200000 in
lemma hok5two : kxOK Fc ks 0 A5 Bmw 0 0 [c1, cm1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hcst5two : kxConst Fc ks 0 xc A5 Bmw 0 0 [c1, cm1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hrep5two : kxRepOK Fc ks 0 xc A5 Bmw 0 0 [c1, cm1] = true := by decide +kernel

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- A passed `pellDChk` at the abscissae `kxPellTs` is the certificate of
`kx_not_elementary_pellD` in every realization. -/
lemma certD_of_chk (A : GPoly (LC 0)) (g : ℕ) (cs : List (LC 0)) (q1 : Fin cs.length)
    (steps : List (StepD (LC 0))) (mu : List (LC 0))
    (h : pellDChk (MO Fc ks 0) A g (kxPellTs Fc ks 0 cs) (kqC Fc ks 0 cs q1) steps mu = true)
    (T : MTower Fc ks Cc L) (hTm : T.Tr 0) :
    PellManin.CertD (GPoly.toPoly (T.MP 0 hTm) A) g
      (0 :: List.ofFn fun q : Fin cs.length ↦ (T.MP 0 hTm).sem (kqC Fc ks 0 cs q))
      ((T.MP 0 hTm).sem (kqC Fc ks 0 cs q1)) := by
  have := pellDChk_sound (T.MP 0 hTm) A g _ _ steps mu h
  rw [kxPellTs, List.map_cons, List.map_ofFn, (T.MP 0 hTm).sem_zero] at this
  exact this

/-- **`∫ √(e⁵ˣ − e³ˣ + x²) / (x (eˣ − 1)) dx` is not elementary** (the Mordell–Weil exception of
`kxDecide` in genus 2, with no algebraic functional: the certificate `hchk53` with `diff`
steps). -/
theorem not_elementary_pellD53 (T : MTower Fc ks Cc L) (hn : T.n = 1) (θ : L)
    (hθ : θ ^ 2 = T.evP 0 A53) (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F 1) {θ}) :
    ¬ HasElementaryIntegral (T.ev 1 ((Bmw, kxDen Fc ks 0 A53 0 0 [c1]) : LC 1) * θ) :=
  T.kx_not_elementary_pellD hmonMW.1 hmonMW.2 0 hn hcertMW rfl A53 hsqc53
    (by rw [hdeg53]; norm_num) (by rw [hdeg53]; norm_num) θ hθ hgen Bmw 0 0 [c1] hok53 hcst53
    hrep53 zz hz53 2 hdeg53 ⟨0, Nat.one_pos⟩
    (T.kxMNm_ne_zero hmonMW.1 hmonMW.2 0 hn hcertMW rfl A53 Bmw 0 0 [c1] hok53 hcst53 hrep53 0
      Nat.one_pos)
    (fun E _ _ _ TE _ hTm ↦ certD_of_chk A53 2 [c1] ⟨0, Nat.one_pos⟩ _ _ hchk53 TE hTm)

/-- **`∫ √(e⁵ˣ − eˣ + x²) / (x (eˣ − 1)(eˣ + 1)) dx` is not elementary** (two poles in one
class; the certificate `hchk5two`). -/
theorem not_elementary_pellD5two (T : MTower Fc ks Cc L) (hn : T.n = 1) (θ : L)
    (hθ : θ ^ 2 = T.evP 0 A5) (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F 1) {θ}) :
    ¬ HasElementaryIntegral (T.ev 1 ((Bmw, kxDen Fc ks 0 A5 0 0 [c1, cm1]) : LC 1) * θ) :=
  T.kx_not_elementary_pellD hmonMW.1 hmonMW.2 0 hn hcertMW rfl A5 hsqc5
    (by rw [hdeg5]; norm_num) (by rw [hdeg5]; norm_num) θ hθ hgen Bmw 0 0 [c1, cm1] hok5two
    hcst5two hrep5two zz hz5 2 hdeg5 ⟨0, Nat.succ_pos 1⟩
    (T.kxMNm_ne_zero hmonMW.1 hmonMW.2 0 hn hcertMW rfl A5 Bmw 0 0 [c1, cm1] hok5two hcst5two
      hrep5two 0 (Nat.succ_pos 1))
    (fun E _ _ _ TE _ hTm ↦
      certD_of_chk A5 2 [c1, cm1] ⟨0, Nat.succ_pos 1⟩ _ _ hchk5two TE hTm)

end Curves.MT.KXEx
