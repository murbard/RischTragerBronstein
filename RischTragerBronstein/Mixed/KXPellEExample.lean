import RischTragerBronstein.Mixed.KXPellDExample
import RischTragerBronstein.Mixed.KXPellEDecide

/-!
# Examples: a radicand of even degree, decided by the Manin certificate with `diff` steps

Tower `x`, `t = eˣ`.

* `θ² = t⁴ − t + x²` (genus 1; no root in `ℚ(x)`, so no Weierstrass model over the base by a
  change of `t`), integrand `θ / (x (t − 1))`, i.e. `∫ √(e⁴ˣ − eˣ + x²) / (x (eˣ − 1)) dx`. The
  residues at `(1, ±x)` are `±1`. A Liouville form needs a function with finite divisor
  `N ((1, x) − (1, −x)) + μ ((0, x) − (0, −x))`, `N > 0`, any orders at the two places at
  infinity; the certificate `cert4` (four `diff` steps, for `g = 2`: `deg S < 4`, `deg Q ≤ 2`)
  excludes it. **`not_elementary_pellE4`**.
* `θ² = t⁶ − t + x²` (genus 2), the same integrand: `cert6` (`g = 3`), one algebraic step.
  **`not_elementary_pellE6`**.

The certificates are the output of the search `pellDFind`; every check is `decide +kernel`.
-/

set_option linter.style.longLine false

/- Namespace `KXExPE`, not `KXEx`: this file and `KXMWExample4.lean` both define `A4`, `hsqc4`,
`hok4`, `hcst4`, `hrep4`, `hchk4`, and the root module imports both (found by the audit of
2026-12-18, a161; as `KXMWExample5` in 0451edf). -/
namespace Curves.MT.KXExPE

open Curves Curves.LT Curves.MT CPoly Sup Polynomial Differential Tower.NestM PellManin
open Curves.MT.KXEx

/-- `A(t) = t⁴ − t + x²`. -/
def A4 : GPoly (LC 0) := [x2, cm1, c0, c0, c1]

/-- `A(t) = t⁶ − t + x²`. -/
def A6 : GPoly (LC 0) := [x2, cm1, c0, c0, c0, c0, c1]

-- The whole check, as run by `kxDecidePellE`.
#guard kxPellEOK Fc ks 0 xc A4 Bmw 0 0 [c1]
#guard kxPellEOK Fc ks 0 xc A6 Bmw 0 0 [c1]

set_option maxRecDepth 200000 in
lemma hsqc4 : GPoly.squarefreeCheck (MO Fc ks 0) A4 = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hdeg4 : degG (MO Fc ks 0) A4 = 4 := by decide +kernel

set_option maxRecDepth 200000 in
lemma hsqc6 : GPoly.squarefreeCheck (MO Fc ks 0) A6 = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hdeg6 : degG (MO Fc ks 0) A6 = 6 := by decide +kernel

/-- The certificate for `A4`, the points above `0`, `1`, reading `1`: four `diff` steps
`(lam, w, row)` and the final combination. -/
def cert4 : List (StepD (LC 0)) × List (LC 0) :=
  ([([], [[([-36, 0, -48, 0, -64], [1])], [([-9, 0, -48, 0, -64], [1])], [([-9, 0, -12, 0, -64],
  [1])], [([-9, 0, -12, 0, -16], [1])], [([-9, 0, -12, 0, -16, 0, 64], [1])], [([-9, 0, -3, 0,
  -16, 0, 64], [1])], [([-9, 0, -3, 0, -4, 0, 64], [1])], [([-9, 0, -3, 0, -4, 0, 80], [1])],
  []], [[([0, -72, 0, -96, 0, -128], [1])], [([0, -18, 0, -96, 0, -128], [1])], [([0, -18, 0,
  -24, 0, -128], [1])], [([0, -18, 0, -24, 0, -32], [1])]]), ([[([-9, 0, -3, 0, -4, 0, 80], [0,
  1])]], [[([-972, 0, -2808, 0, -6048, 0, -4224, 0, -2048], [1])], [([-405, 0, -1728, 0, -4104,
  0, -4224, 0, -2048], [1])], [([-81, 0, -864, 0, -2520, 0, -4512, 0, -2048], [1])], [([-81, 0,
  -216, 0, -1296, 0, -2304, 0, -4352], [1])], [([-81, 0, -216, 0, -432, 0, -672, 0, -1408, 0,
  -3072], [1])], [([0, 0, 0, 0, -36, 0, -744, 0, -1408, 0, -3072], [1])], [([0, 0, 0, 0, 216, 0,
  -264, 0, -544, 0, -3072], [1])], [], []], [[([0, 216, 0, 1296, 0, -42048, 0, -65792, 0,
  -106496], [1])], [([0, 1026, 0, 2592, 0, -12240, 0, -65792, 0, -106496], [1])], [([0, 378, 0,
  3456, 0, -10800, 0, -20288, 0, -106496], [1])], [([0, 378, 0, 1296, 0, -10080, 0, -18944, 0,
  -34304], [1])]]), ([[], [([0, -9, 0, -3, 0, -4, 0, 80], [1])]], [[([11664, 0, 59292, 0, 46008,
  0, -628992, 0, -2214720, 0, -4128000, 0, -3322880, 0, -1949696], [1])], [([0, 0, 14337, 0,
  73548, 0, -172800, 0, -1122624, 0, -3227712, 0, -3322880, 0, -1949696], [1])], [([0, 0, 3645,
  0, 23004, 0, 47520, 0, -494496, 0, -1761216, 0, -3712256, 0, -1949696], [1])], [([0, 0, 1701,
  0, 10692, 0, -15552, 0, -44352, 0, -899328, 0, -1734656, 0, -3682304], [1])], [([0, 0, 1701,
  0, 8100, 0, -31968, 0, -128448, 0, -299136, 0, -585472, 0, -1045504, 0, -2310144], [1])],
  [([0, 0, -972, 0, -4536, 0, 23112, 0, 28584, 0, 67488, 0, -682816, 0, -1045504, 0, -2310144],
  [1])], [([0, 0, 0, 0, -9072, 0, 4104, 0, 23832, 0, 264672, 0, -205120, 0, -568576, 0,
  -2310144], [1])], [], []], [[([0, 19440, 0, 69336, 0, 2334096, 0, 4584960, 0, 9847680, 0,
  -41630208, 0, -74369024, 0, -140214272], [1])], [([0, -18468, 0, -76950, 0, 736776, 0,
  5258880, 0, 11876352, 0, -11213952, 0, -74369024, 0, -140214272], [1])], [([0, -6804, 0,
  -121662, 0, 557928, 0, 1946304, 0, 12401088, 0, -9082752, 0, -24183296, 0, -140214272], [1])],
  [([0, -6804, 0, -47790, 0, 533304, 0, 1775232, 0, 5006976, 0, -9331200, 0, -22765568, 0,
  -51273728], [1])]]), ([[], [], [([0, -9, 0, -3, 0, -4, 0, 80], [1])]], [[([-314928, 0,
  -2326968, 0, -901044, 0, 53796312, 0, 241468128, 0, 357823872, 0, -404607744, 0, -2577059328,
  0, -4787767296, 0, -4198277120, 0, -2762473472], [1])], [([0, 0, -258066, 0, -2241675, 0,
  11757312, 0, 88089120, 0, 331070976, 0, 120218688, 0, -1027416576, 0, -4019028480, 0,
  -4198277120, 0, -2762473472], [1])], [([0, 0, -65610, 0, -436671, 0, -7776, 0, 34517664, 0,
  143627904, 0, 358090560, 0, -297348096, 0, -1979923968, 0, -4795492352, 0, -2762473472],
  [1])], [([0, 0, -30618, 0, -302535, 0, 1833192, 0, 8343648, 0, 71414784, 0, 115437312, 0,
  261537792, 0, -967464960, 0, -2066604032, 0, -4897046528], [1])], [([0, 0, -30618, 0, -255879,
  0, 2012040, 0, 10798272, 0, 36516096, 0, 19153152, 0, -61999872, 0, -222283776, 0, -716658688,
  0, -1258528768, 0, -2846097408], [1])], [([0, 0, 17496, 0, 195372, 0, -929232, 0, -2594592, 0,
  -10344672, 0, 78621120, 0, 120517248, 0, 287492352, 0, -865962496, 0, -1258528768, 0,
  -2846097408], [1])], [([0, 0, 0, 0, 320760, 0, -44712, 0, -1272672, 0, -27809568, 0, 12504672,
  0, 78946176, 0, 511331328, 0, -191302144, 0, -788457472, 0, -2846097408], [1])], [], []],
  [[([0, -979776, 0, -7383312, 0, -129557880, 0, -268319952, 0, -578798784, 0, 6877847808, 0,
  14893435392, 0, 33875813376, 0, -56596893696, 0, -116169850880, 0, -252302065664], [1])],
  [([0, 332424, 0, 2475684, 0, -42440922, 0, -382164480, 0, -1141490880, 0, 1900578816, 0,
  15306790272, 0, 37625158656, 0, -11260007424, 0, -116169850880, 0, -252302065664], [1])],
  [([0, 122472, 0, 4330260, 0, -28648242, 0, -154001088, 0, -1225098432, 0, 1263942144, 0,
  5630151552, 0, 37211645952, 0, -7726242816, 0, -37067116544, 0, -252302065664], [1])], [([0,
  122472, 0, 1740852, 0, -28379970, 0, -139774896, 0, -546761664, 0, 1397108736, 0, 5199115776,
  0, 16005365760, 0, -10963955712, 0, -36456218624, 0, -100035854336], [1])]])], [[([-3888, 0,
  44064, 0, 304560, 0, 704448, 0, 1092744, 0, 50282176, 0, 14133632, 0, -7541760, 0, 286361600],
  [1])], [([-648, 0, -1026, 0, -3456, 0, -18204, 0, 13536, 0, 96192, 0, -2499840], [1])],
  [([-54, 0, -33, 0, -80, 0, 3432], [1])], [([-1], [1])]])

/-- The certificate for `A6`, the points above `0`, `1`, reading `1`. -/
def cert6 : List (StepD (LC 0)) × List (LC 0) :=
  ([([], [[([-625, 0, -125, 0, -150, 0, -180, 0, -216], [1])], [([0, 0, -750, 0, -150, 0, -180,
  0, -216], [1])], [([0, 0, 0, 0, -900, 0, -180, 0, -216], [1])], [([0, 0, 0, 0, 0, 0, -1080, 0,
  -216], [1])], [([0, 0, 0, 0, 0, 0, 0, 0, -1296], [1])], [([0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  -1296], [1])], [([0, 0, -125, 0, -25, 0, -30, 0, -36, 0, 216], [1])], [([0, 0, 0, 0, -150, 0,
  -30, 0, -36, 0, 216], [1])], [([0, 0, 0, 0, 0, 0, -180, 0, -36, 0, 216], [1])], [([0, 0, 0, 0,
  0, 0, 0, 0, -216, 0, 216], [1])], [], []], [[([0, -1250, 0, -250, 0, -300, 0, -360, 0, -432],
  [1])], [([0, 0, 0, -1500, 0, -300, 0, -360, 0, -432], [1])], [([0, 0, 0, 0, 0, -1800, 0, -360,
  0, -432], [1])], [([0, 0, 0, 0, 0, 0, 0, -2160, 0, -432], [1])], [([0, 0, 0, 0, 0, 0, 0, 0, 0,
  -2592], [1])]]), ([], [[([625, 0, 125, 0, 150, 0, 180], [1])], [([0, 0, 750, 0, 150, 0, 180],
  [1])], [([0, 0, 0, 0, 900, 0, 180], [1])], [([0, 0, 0, 0, 0, 0, 1080], [1])], [([0, 0, 0, 0,
  0, 0, 0, 0, 1080], [1])], [([0, 0, 0, 0, 0, 0, 0, 0, -216, 0, 1296], [1])], [([0, 0, 125, 0,
  25, 0, 30, 0, -180], [1])], [([0, 0, 0, 0, 150, 0, 30, 0, -180], [1])], [([0, 0, 0, 0, 0, 0,
  180, 0, -180], [1])], [], [([0, 0, 0, 0, 0, 0, 0, 0, -216, 0, 216], [1])], []], [[([0, 1250,
  0, 250, 0, 300, 0, 360], [1])], [([0, 0, 0, 1500, 0, 300, 0, 360], [1])], [([0, 0, 0, 0, 0,
  1800, 0, 360], [1])], [([0, 0, 0, 0, 0, 0, 0, 2160], [1])], [([0, 0, 0, 0, 0, 0, 0, 0, 0,
  2160], [1])]])], [[([-1], [1])], [([-1], [1])]])

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
/-- **The certificate with `diff` steps for `t⁴ − t + x²`**, kernel-checked. -/
lemma hchk4 : pellDChk (MO Fc ks 0) A4 2 (kxPellTs Fc ks 0 [c1]) (kqC Fc ks 0 [c1] 0)
    cert4.1 cert4.2 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- a kernel computation
set_option maxRecDepth 200000 in
/-- **The certificate for `t⁶ − t + x²`**, kernel-checked. -/
lemma hchk6 : pellDChk (MO Fc ks 0) A6 3 (kxPellTs Fc ks 0 [c1]) (kqC Fc ks 0 [c1] 0)
    cert6.1 cert6.2 = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hok4 : kxOK Fc ks 0 A4 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hcst4 : kxConst Fc ks 0 xc A4 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hrep4 : kxRepOK Fc ks 0 xc A4 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hok6 : kxOK Fc ks 0 A6 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hcst6 : kxConst Fc ks 0 xc A6 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hrep6 : kxRepOK Fc ks 0 xc A6 Bmw 0 0 [c1] = true := by decide +kernel

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`∫ √(e⁴ˣ − eˣ + x²) / (x (eˣ − 1)) dx` is not elementary**: a radicand of even degree with
no root in the base field; the pole class is independent of `P₊ − P₋` above `t = 0` and of the
difference of the two places at infinity (the certificate `hchk4`). -/
theorem not_elementary_pellE4 (T : MTower Fc ks Cc L) (hn : T.n = 1) (θ : L)
    (hθ : θ ^ 2 = T.evP 0 A4) (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F 1) {θ}) :
    ¬ HasElementaryIntegral (T.ev 1 ((Bmw, kxDen Fc ks 0 A4 0 0 [c1]) : LC 1) * θ) :=
  T.kx_not_elementary_pellE hmonMW.1 hmonMW.2 0 hn hcertMW rfl A4 hsqc4
    (by rw [hdeg4]; norm_num) θ hθ hgen Bmw 0 0 [c1] hok4 hcst4 hrep4 2 (by rw [hdeg4]; norm_num)
    ⟨0, Nat.one_pos⟩
    (T.kxMNm_ne_zero hmonMW.1 hmonMW.2 0 hn hcertMW rfl A4 Bmw 0 0 [c1] hok4 hcst4 hrep4 0
      Nat.one_pos)
    (fun E _ _ _ TE _ hTm ↦ certD_of_chk A4 2 [c1] ⟨0, Nat.one_pos⟩ _ _ hchk4 TE hTm)

/-- **`∫ √(e⁶ˣ − eˣ + x²) / (x (eˣ − 1)) dx` is not elementary** (genus 2, even degree; the
certificate `hchk6`). -/
theorem not_elementary_pellE6 (T : MTower Fc ks Cc L) (hn : T.n = 1) (θ : L)
    (hθ : θ ^ 2 = T.evP 0 A6) (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F 1) {θ}) :
    ¬ HasElementaryIntegral (T.ev 1 ((Bmw, kxDen Fc ks 0 A6 0 0 [c1]) : LC 1) * θ) :=
  T.kx_not_elementary_pellE hmonMW.1 hmonMW.2 0 hn hcertMW rfl A6 hsqc6
    (by rw [hdeg6]; norm_num) θ hθ hgen Bmw 0 0 [c1] hok6 hcst6 hrep6 3 (by rw [hdeg6]; norm_num)
    ⟨0, Nat.one_pos⟩
    (T.kxMNm_ne_zero hmonMW.1 hmonMW.2 0 hn hcertMW rfl A6 Bmw 0 0 [c1] hok6 hcst6 hrep6 0
      Nat.one_pos)
    (fun E _ _ _ TE _ hTm ↦ certD_of_chk A6 3 [c1] ⟨0, Nat.one_pos⟩ _ _ hchk6 TE hTm)

end Curves.MT.KXExPE
