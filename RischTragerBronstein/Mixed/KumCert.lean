import RischTragerBronstein.Mixed.KumSubst
import RischTragerBronstein.Mixed.KumQuotTree
import RischTragerBronstein.Mixed.KumRescale
import RischTragerBronstein.Mixed.KumPolesO
import RischTragerBronstein.Mixed.KumFast
import RischTragerBronstein.Mixed.KumGenus0
import RischTragerBronstein.Mixed.KumConic

/-!
# One function and one theorem for the expressions in `x` and one radical `ⁿ√p(x)`

A `KumCert` names one of the verified routes on a radical curve `yⁿ = p(x)` together with the
data that the route does not compute itself (a number field, a branch point, a bound, a change
of variables, an antiderivative candidate). `KumCert.run c n p e` runs the route on the
expression tree `e`; every check is made inside it.

**`KumCert.sound`**: if `c.run n p e = some ans`, then in every realization of the curve
generating its field, `ans = true` iff `⟦e⟧` has an elementary integral. The certificate may
come from anywhere (it is found by tool code): the theorem is about `run`.

**`kumDecide cs n p e`** tries a list of certificates; **`kumDecide_spec`** is the same
statement. **`kumDecideTotal`** is a total Boolean decision for expressions in `x`, the
radical, `exp` and `log` (certificates first, then the total integrator `integrateKum`), and
**`kumDecideTotal_spec`** is the iff for it. So for this class the program is: find certificates (unverified), run them
(verified); an answer is always right, and "no answer" means that no certificate of the list
applied.

The routes:

* `fast`: the residue-free class (`kumFast_spec`);
* `genus0 a b c`: conics `y² = a x² + b x + c` (`kum_genus0`), `conic`: `kumConic_spec`;
* `front f`: the number-field front ends (`kumSupPts_spec`, `kumSupMob_spec`, `kumHypPts_spec`,
  `kumHypMob_spec`);
* `sub …`: a birational change of the curve, then a front end (`kum_subst`);
* `quot …`: a change of variables onto a quotient curve, then a front end (`kum_quot`);
* `ratSub …`: a change of variables to a rational integrand (`kum_ratSub`);
* `quotT … e' c'`: a change of variables onto a curve `v^{n'} = p'(u)` (birational, or onto a
  quotient: `x^{kx}`, `y^{ky}` rational in `u`, `v`), then **any certificate `c'`** for the
  expression `e'` on the new curve (`kum_quotT`). So changes of variables compose: a power
  substitution, then the parametrisation of a conic, then a front end;
* `anti A`, `antiR A`: a checked antiderivative (`antiCheck_elementary`,
  `antiCheckR_elementary`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC

universe u

/-- A number-field front end with its parameters: the field `ℚ[θ]/(M)`, the branch point `e₀`
of the Möbius change, the bound `B` on the primes of the torsion test. -/
inductive FrontSel
  | supPts (M : CPoly ℚ) (B : ℕ)
  | supMob (M e₀ : CPoly ℚ) (B : ℕ)
  | hypPts (M : CPoly ℚ) (B : ℕ)
  | hypMob (M e₀ : CPoly ℚ) (B : ℕ)
  /-- `supPts`, `supMob` with the torsion oracle before the search (only as `front`). -/
  | supPtsO (M : CPoly ℚ) (B : ℕ)
  | supMobO (M e₀ : CPoly ℚ) (B : ℕ)

/-- A certificate for an expression on a radical curve. -/
inductive KumCert
  | fast
  | genus0 (a b c : ℚ)
  | conic
  | front (f : FrontSel)
  | sub (U V C RX RY : EE) (n' : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ)
      (f : FrontSel)
  | quot (U V C RV RX RY : EE) (kx ky n' : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ)
      (f : FrontSel)
  | ratSub (U C : EE) (A D : CPoly ℚ)
  | quotT (U V C RX RY : EE) (kx ky n' : ℕ) (p' : CPoly ℚ) (e' : EE) (inner : KumCert)
  | anti (A : KAnti)
  | antiR (A : KAntiR)

/-- **Run a certificate** on the expression `e` of the curve `yⁿ = p(x)`. -/
def KumCert.run : KumCert → ℕ → CPoly ℚ → EE → Option Bool
  | .fast, n, p, e => kumFast n p e
  | .genus0 a b c, n, p, _ =>
    if n = 2 ∧ p = [c, b, a] ∧ a ≠ 0 ∧ b ^ 2 - 4 * a * c ≠ 0 then some true else none
  | .conic, n, p, e => if n = 2 then kumConic p e else none
  | .front (.supPts M B), n, p, e => kumSupPts M p n e B
  | .front (.supMob M e₀ B), n, p, e => kumSupMob M e₀ p n e B
  | .front (.hypPts M B), n, p, e => if n = 2 then kumHypPts M p e B else none
  | .front (.hypMob M e₀ B), n, p, e => if n = 2 then kumHypMob M e₀ p e B else none
  | .front (.supPtsO M B), n, p, e => kumSupPtsO M p n e B
  | .front (.supMobO M e₀ B), n, p, e => kumSupMobO M e₀ p n e B
  | .sub U V C RX RY n' p' A D (.supPts M B), n, p, e =>
    kumSupPtsSub M n p e U V C RX RY n' p' A D B
  | .sub U V C RX RY n' p' A D (.supMob M e₀ B), n, p, e =>
    kumSupMobSub M e₀ n p e U V C RX RY n' p' A D B
  | .sub U V C RX RY n' p' A D (.hypPts M B), n, p, e =>
    if n' = 2 then kumHypPtsSub M n p e U V C RX RY p' A D B else none
  | .sub U V C RX RY n' p' A D (.hypMob M e₀ B), n, p, e =>
    if n' = 2 then kumHypMobSub M e₀ n p e U V C RX RY p' A D B else none
  | .sub _ _ _ _ _ _ _ _ _ (.supPtsO _ _), _, _, _ => none
  | .sub _ _ _ _ _ _ _ _ _ (.supMobO _ _ _), _, _, _ => none
  | .quot U V C RV RX RY kx ky n' p' A D (.supPts M B), n, p, e =>
    kumSupPtsQuot M n p e U V C RV RX RY kx ky n' p' A D B
  | .quot U V C RV RX RY kx ky n' p' A D (.supMob M e₀ B), n, p, e =>
    kumSupMobQuot M e₀ n p e U V C RV RX RY kx ky n' p' A D B
  | .quot U V C RV RX RY kx ky n' p' A D (.hypPts M B), n, p, e =>
    if n' = 2 then kumHypPtsQuot M n p e U V C RV RX RY kx ky p' A D B else none
  | .quot U V C RV RX RY kx ky n' p' A D (.hypMob M e₀ B), n, p, e =>
    if n' = 2 then kumHypMobQuot M e₀ n p e U V C RV RX RY kx ky p' A D B else none
  | .quot _ _ _ _ _ _ _ _ _ _ _ _ (.supPtsO _ _), _, _, _ => none
  | .quot _ _ _ _ _ _ _ _ _ _ _ _ (.supMobO _ _ _), _, _, _ => none
  | .ratSub U C A D, n, p, e => kumRatSub n p e U C A D
  | .quotT U V C RX RY kx ky n' p' e' inner, n, p, e =>
    if quotCheckT n p (ksOf (kumC n p) e) e U V C RX RY kx ky n' p' e' then inner.run n' p' e'
    else none
  | .anti A, n, p, e => if antiCheck n p (ksOf (kumC n p) e) A e then some true else none
  | .antiR A, n, p, e => if antiCheckR n p (ksOf (kumC n p) e) A e then some true else none

/-- **`run` with the inner certificate first**: for a change of variables `quotT`, the inner
certificate is run on its own curve, and the check of the change of variables (`quotCheckT`: six
zero tests in the function field of the given curve, each of which compiles a tree) is made
only when the inner certificate has answered. `run` makes the check first, so a search that
proposes the certificates of the new curve one after the other, each behind the same change of
variables, paid the check once per certificate that does not answer. -/
def KumCert.runL : KumCert → ℕ → CPoly ℚ → EE → Option Bool
  | .quotT U V C RX RY kx ky n' p' e' inner, n, p, e =>
    match inner.runL n' p' e' with
    | none => none
    | some a =>
      if quotCheckT n p (ksOf (kumC n p) e) e U V C RX RY kx ky n' p' e' then some a else none
  | c, n, p, e => c.run n p e

/-- `runL` is `run`. -/
theorem KumCert.runL_eq : ∀ (c : KumCert) (n : ℕ) (p : CPoly ℚ) (e : EE),
    c.runL n p e = c.run n p e
  | .quotT U V C RX RY kx ky n' p' e' inner, n, p, e => by
    rw [KumCert.runL, KumCert.run, KumCert.runL_eq inner n' p' e']
    cases inner.run n' p' e' <;> simp
  | .fast, _, _, _ => by simp [KumCert.runL]
  | .genus0 _ _ _, _, _, _ => by simp [KumCert.runL]
  | .conic, _, _, _ => by simp [KumCert.runL]
  | .front _, _, _, _ => by simp [KumCert.runL]
  | .sub _ _ _ _ _ _ _ _ _ _, _, _, _ => by simp [KumCert.runL]
  | .quot _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _ => by simp [KumCert.runL]
  | .ratSub _ _ _ _, _, _, _ => by simp [KumCert.runL]
  | .anti _, _, _, _ => by simp [KumCert.runL]
  | .antiR _, _, _, _ => by simp [KumCert.runL]

/-- **The compiled code of `KumCert.run` is `KumCert.runL`**: the same value (so `KumCert.sound`
and every theorem about `run` are about what runs), the check of a change of variables made
after the inner certificate has answered. -/
@[csimp] theorem KumCert.run_eq_runL : @KumCert.run = @KumCert.runL := by
  funext c n p e
  exact (KumCert.runL_eq c n p e).symm

/-- Every answer of a certificate is correct: the statement for all fields at once, by
induction on the certificate (the inner certificate of `quotT` is used in a subfield). -/
theorem KumCert.soundAll (c : KumCert) : ∀ (n : ℕ) (p : CPoly ℚ) (e : EE) (ans : Bool),
    c.run n p e = some ans →
    ∀ (Cc L : Type u) [Field Cc] [Field L] [Algebra Cc L] [Differential Cc] [Differential L]
      [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
      (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L), T.n = 0 → (∀ z : L, z ∈ T.F 0) →
      (ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e)) := by
  induction c with
  | fast =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    exact (kumFast_spec n p e ans h T hgen).symm
  | genus0 a b c =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    simp only [KumCert.run] at h
    split_ifs at h with hc
    obtain ⟨rfl, rfl, ha, hd⟩ := hc
    obtain rfl := Option.some.inj h
    exact ⟨fun _ ↦ kum_genus0 a b c ha hd T hgen _, fun _ ↦ rfl⟩
  | conic =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    simp only [KumCert.run] at h
    split_ifs at h with hc
    subst hc
    exact (kumConic_spec p e ans h T hgen).symm
  | front f =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    cases f with
    | supPts M B => exact kumSupPts_spec M p n e B ans h T hn hgen
    | supMob M e₀ B => exact kumSupMob_spec M e₀ p n e B ans h T hn hgen
    | hypPts M B =>
      simp only [KumCert.run] at h
      split_ifs at h with hc
      subst hc
      exact kumHypPts_spec M p e B ans h T hn hgen
    | hypMob M e₀ B =>
      simp only [KumCert.run] at h
      split_ifs at h with hc
      subst hc
      exact kumHypMob_spec M e₀ p e B ans h T hn hgen
    | supPtsO M B => exact kumSupPtsO_spec M p n e B ans h T hn hgen
    | supMobO M e₀ B => exact kumSupMobO_spec M e₀ p n e B ans h T hn hgen
  | sub U V C RX RY n' p' A D f =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    cases f with
    | supPts M B => exact kumSupPtsSub_spec M n p e U V C RX RY n' p' A D B ans h T hn hgen
    | supMob M e₀ B =>
      exact kumSupMobSub_spec M e₀ n p e U V C RX RY n' p' A D B ans h T hn hgen
    | hypPts M B =>
      simp only [KumCert.run] at h
      split_ifs at h with hc
      exact kumHypPtsSub_spec M n p e U V C RX RY p' A D B ans h T hn hgen
    | hypMob M e₀ B =>
      simp only [KumCert.run] at h
      split_ifs at h with hc
      exact kumHypMobSub_spec M e₀ n p e U V C RX RY p' A D B ans h T hn hgen
    | supPtsO M B => simp [KumCert.run] at h
    | supMobO M e₀ B => simp [KumCert.run] at h
  | quot U V C RV RX RY kx ky n' p' A D f =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    cases f with
    | supPts M B =>
      exact kumSupPtsQuot_spec M n p e U V C RV RX RY kx ky n' p' A D B ans h T hn hgen
    | supMob M e₀ B =>
      exact kumSupMobQuot_spec M e₀ n p e U V C RV RX RY kx ky n' p' A D B ans h T hn hgen
    | hypPts M B =>
      simp only [KumCert.run] at h
      split_ifs at h with hc
      exact kumHypPtsQuot_spec M n p e U V C RV RX RY kx ky p' A D B ans h T hn hgen
    | hypMob M e₀ B =>
      simp only [KumCert.run] at h
      split_ifs at h with hc
      exact kumHypMobQuot_spec M e₀ n p e U V C RV RX RY kx ky p' A D B ans h T hn hgen
    | supPtsO M B => simp [KumCert.run] at h
    | supMobO M e₀ B => simp [KumCert.run] at h
  | ratSub U C A D =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    exact kumRatSub_spec n p e U C A D ans h T
  | quotT U V C RX RY kx ky n' p' e' inner ih =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    simp only [KumCert.run] at h
    split_ifs at h with hc
    exact kum_quotT n p e U V C RX RY kx ky n' p' e' hc ans
      (fun {Cc' L'} _ _ _ _ _ _ _ _ T' hn' hg' ↦ ih n' p' e' ans h Cc' L' T' hn' hg') T hgen
  | anti A =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    simp only [KumCert.run] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact ⟨fun _ ↦ antiCheck_elementary n p A e hc T e.nodesOf, fun _ ↦ rfl⟩
  | antiR A =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    simp only [KumCert.run] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact ⟨fun _ ↦ antiCheckR_elementary n p A e hc T e.nodesOf, fun _ ↦ rfl⟩

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of a certificate is correct**, in every realization of the curve generating
its field. -/
theorem KumCert.sound (c : KumCert) (n : ℕ) (p : CPoly ℚ) (e : EE) (ans : Bool)
    (h : c.run n p e = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) :=
  c.soundAll n p e ans h Cc L T hn hgen

/-- **The decision by a list of certificates**: the first that applies. -/
def kumDecide (cs : List KumCert) (n : ℕ) (p : CPoly ℚ) (e : EE) : Option Bool :=
  cs.findSome? fun c ↦ c.run n p e

/-- **One theorem for the expressions in `x` and one radical**: whatever the certificates, an
answer of `kumDecide` is correct in every realization of the curve generating its field. -/
theorem kumDecide_spec (cs : List KumCert) (n : ℕ) (p : CPoly ℚ) (e : EE) (ans : Bool)
    (h : kumDecide cs n p e = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  exact c.sound n p e ans hc T hn hgen

/-- Two certificates that apply give the same answer, as soon as the curve has a realization
generating its field. -/
theorem KumCert.agree (c₁ c₂ : KumCert) (n : ℕ) (p : CPoly ℚ) (e : EE) (a₁ a₂ : Bool)
    (h₁ : c₁.run n p e = some a₁) (h₂ : c₂.run n p e = some a₂)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) : a₁ = a₂ := by
  have e₁ := c₁.sound n p e a₁ h₁ T hn hgen
  have e₂ := c₂.sound n p e a₂ h₂ T hn hgen
  have : a₁ = true ↔ a₂ = true := e₁.trans e₂.symm
  cases a₁ <;> cases a₂ <;> simp_all

/-- **The total decision over `yⁿ = p(x)`**, for expressions in `x`, `y = ⁿ√p`, `exp`, `log`:
a Boolean, with no bound and no `none`. The certificates are tried first when the expression
has no `exp`, `log`; otherwise, or when none applies, the total integrator `integrateKum`
answers. The hypotheses are decidable checks: `kumOK` (`n ≥ 1`, `p` squarefree of positive
degree) and `frontOKc` (the tower of `e` is certified independent). -/
def kumDecideTotal (cs : List KumCert) (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE)
    (h : frontOKc (kumC n p) e = true) : Bool :=
  match (if e.nodesOf.isEmpty then kumDecide cs n p e else none) with
  | some b => b
  | none => (integrateKum n p hk e h).isSome

/-- **One function, one theorem, total**: for every list of certificates, in every realization
of the tower of `e` over the curve generating its field, `kumDecideTotal … = true` iff the value
of `e` has an elementary integral. The certificates change the running time, not the answer. -/
theorem kumDecideTotal_spec (cs : List KumCert) (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true)
    (e : EE) (h : frontOKc (kumC n p) e = true)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    kumDecideTotal cs n p hk e h = true ↔
      HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumDecideTotal
  rcases hc : (if e.nodesOf.isEmpty then kumDecide cs n p e else none) with _ | b
  · simp only
    rcases hw : integrateKum n p hk e h with _ | w
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact integrateKum_none n p hk e h hw T hn hgen
    · simp only [Option.isSome_some, true_iff]
      exact (integrateKum_some n p hk e h w hw T hn hgen).1
  · simp only
    split_ifs at hc with he
    have hl : e.nodesOf.length = 0 := by
      rw [List.isEmpty_iff] at he
      rw [he]; rfl
    have hn0 : T.n = 0 := hn.trans hl
    have hgen0 : ∀ z : L, z ∈ T.F 0 := fun z ↦ by
      have hz := hgen z
      rwa [hl] at hz
    exact kumDecide_spec cs n p e b hc T hn0 hgen0

/-- The answer of `kumDecideTotal` does not depend on the certificates, as soon as the tower has
a realization generating its field. -/
theorem kumDecideTotal_indep (cs cs' : List KumCert) (n : ℕ) (p : CPoly ℚ)
    (hk : kumOK n p = true) (e : EE) (h : frontOKc (kumC n p) e = true)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    kumDecideTotal cs n p hk e h = kumDecideTotal cs' n p hk e h := by
  have h₁ := kumDecideTotal_spec cs n p hk e h T hn hgen
  have h₂ := kumDecideTotal_spec cs' n p hk e h T hn hgen
  have : kumDecideTotal cs n p hk e h = true ↔ kumDecideTotal cs' n p hk e h = true :=
    h₁.trans h₂.symm
  cases hb : kumDecideTotal cs n p hk e h <;> cases hb' : kumDecideTotal cs' n p hk e h <;>
    simp_all

/-- **A certificate for a rescaled derivation**: `T` is a realization of the curve for `c ∂`,
`e' = ec · e` on the curve (zero test) and `⟦ec⟧ = c`; an answer of a certificate on `e'` is a
decision of `e` for `∂` (`kum_rescale`). With `u = tan(x/2)`, `c = 2/(1 + u²)`: the radicals
of rational functions of `sin x`, `cos x`. -/
theorem KumCert.sound_rescale {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L]
    [Differential Cc] [CharZero Cc] [CharZero L] (dL : Differential L)
    (c : KumCert) (n : ℕ) (p : CPoly ℚ) (e' e ec : EE) (ans : Bool)
    (h : c.run n p e' = some ans)
    (hchk : zeroE n p (ksOf (kumC n p) e') (EE.sub e' (EE.mul ec e)) = true)
    (cc : L) (hc : cc ≠ 0) :
    letI : Differential L := rescale dL cc
    ∀ [DifferentialAlgebra Cc L] (T : MTower (kumC n p) (ksOf (kumC n p) e') Cc L),
      T.n = 0 → (∀ z : L, z ∈ T.F 0) → evE (kumC n p) T e'.nodesOf ec = cc →
      (ans = true ↔ @HasElementaryIntegral L _ dL (evE (kumC n p) T e'.nodesOf e)) := by
  intro _ T hn hgen hec
  letI : Differential L := rescale dL cc
  exact kum_rescale dL n p e' e ec hchk cc hc T hec ans (c.sound n p e' ans h T hn hgen)

end Curves.MT.Front
