import RischTragerBronstein.Mixed.Tan4Core
import RischTragerBronstein.Mixed.UnifiedExpSumBase

/-!
# Sines and cosines of two arguments in a denominator: the route

After the reading through `τⱼ = exp(i bⱼ)`, `x/(2 + cos(eˣ) cos x)` is a rational function of two
exponentials `τ₁ = exp(i eˣ)`, `τ₂ = exp(i x)` over `ℚ(i)(x)(v)`, `v = eˣ`: a tower of height 4.

* `t4Pair a₁ n₁ n₂ e`: the nodes are `i`, the base `v = exp a₁` (`a₁ ∈ ℚ[x]` not constant) and
  `τⱼ = exp(i rⱼ)`, `rⱼ ∈ ℚ[x, v]`, with `r₁′`, `r₂′` independent over `ℚ` (`indOK`, a `2 × 2`
  minor). *Not elementary* when `nTest` certifies a non-constant residue at a factor of the
  denominator in `τ₂` (`t4_not`); *elementary* when a candidate `c log D` (`D` a denominator of
  the expression, `c` the residue found by the search or a small rational) passes `gCheck`
  (`t4_el`); otherwise no answer.
* `t4Decide`: one base and exactly two other exponential nodes, the first order that passes
  the cheap conditions (`t4Gate`);
  `t4Decide_ok : UOK t4Decide`.
* `tDecideT4 = runTrigN t4Decide`: sines and cosines (`tDecideT4_spec`, `tDecideT4_tok`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open CPoly GenAnti Differential.T4 UE Biquad

/-! ### Reading the nodes -/

/-- The argument `r` of a node `exp(i r)`. -/
def kArg : UE → Option UE
  | .exp (.mul k r) => if k = UT.kap then some r else none
  | _ => none

lemma kArg_spec (n r : UE) (h : kArg n = some r) : n = .exp (.mul UT.kap r) := by
  unfold kArg at h
  split at h
  · split_ifs at h with hk
    obtain rfl := Option.some.inj h
    rw [hk]
  · cases h

/-- A tree in `x`, rational constants and the base: atoms `0 ↦ x`, `1 ↦ v`. -/
def toME2 (nv : UE) : UE → Option ME
  | .x => some (.atom 0)
  | .cst q => some (.cst q)
  | .add a b => (toME2 nv a).bind fun a' ↦ (toME2 nv b).bind fun b' ↦ some (.add a' b')
  | .mul a b => (toME2 nv a).bind fun a' ↦ (toME2 nv b).bind fun b' ↦ some (.mul a' b')
  | .neg a => (toME2 nv a).bind fun a' ↦ some (.neg a')
  | .inv a => (toME2 nv a).bind fun a' ↦ some (.inv a')
  | .root _ _ => none
  | .exp a => if UE.exp a = nv then some (.atom 1) else none
  | .log _ => none
  | .atan _ => none

lemma toME2_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (nv : UE) (g : ℕ → E)
    (h0 : g 0 = x) (h1 : g 1 = ρ nv) :
    ∀ (e : UE) (t : ME), toME2 nv e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toME2_val x ρ nv g h0 h1 a a' h₁, toME2_val x ρ nv g h0 h1 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toME2_val x ρ nv g h0 h1 a a' h₁, toME2_val x ρ nv g h0 h1 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toME2_val x ρ nv g h0 h1 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toME2_val x ρ nv g h0 h1 a a' h₁]
  | .root _ _, t, h => by cases h
  | .exp a, t, h => by
    simp only [toME2] at h
    split_ifs at h with heq
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, heq, h1]
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

/-- The tree over the atoms `0 ↦ x`, `1 ↦ v`, `2 ↦ τ₁`, `3 ↦ i`, `4 ↦ τ₂`. -/
def toME4 (nv n₁ n₂ : UE) : UE → Option ME
  | .x => some (.atom 0)
  | .cst q => some (.cst q)
  | .add a b => (toME4 nv n₁ n₂ a).bind fun a' ↦ (toME4 nv n₁ n₂ b).bind fun b' ↦
      some (.add a' b')
  | .mul a b => (toME4 nv n₁ n₂ a).bind fun a' ↦ (toME4 nv n₁ n₂ b).bind fun b' ↦
      some (.mul a' b')
  | .neg a => (toME4 nv n₁ n₂ a).bind fun a' ↦ some (.neg a')
  | .inv a => (toME4 nv n₁ n₂ a).bind fun a' ↦ some (.inv a')
  | .root n a => if UE.root n a = UT.kap then some (.atom 3) else none
  | .exp a =>
    if UE.exp a = nv then some (.atom 1)
    else if UE.exp a = n₁ then some (.atom 2)
    else if UE.exp a = n₂ then some (.atom 4) else none
  | .log _ => none
  | .atan _ => none

lemma toME4_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (nv n₁ n₂ : UE) (g : ℕ → E)
    (h0 : g 0 = x) (h1 : g 1 = ρ nv) (h2 : g 2 = ρ n₁) (h3 : g 3 = ρ UT.kap)
    (h4 : g 4 = ρ n₂) :
    ∀ (e : UE) (t : ME), toME4 nv n₁ n₂ e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toME4_val x ρ nv n₁ n₂ g h0 h1 h2 h3 h4 a a' h₁,
      toME4_val x ρ nv n₁ n₂ g h0 h1 h2 h3 h4 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toME4_val x ρ nv n₁ n₂ g h0 h1 h2 h3 h4 a a' h₁,
      toME4_val x ρ nv n₁ n₂ g h0 h1 h2 h3 h4 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toME4_val x ρ nv n₁ n₂ g h0 h1 h2 h3 h4 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toME4_val x ρ nv n₁ n₂ g h0 h1 h2 h3 h4 a a' h₁]
  | .root n a, t, h => by
    simp only [toME4] at h
    split_ifs at h with heq
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, heq, h3]
  | .exp a, t, h => by
    simp only [toME4] at h
    split_ifs at h with he1 he2 he3
    · obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, he1, h1]
    · obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, he2, h2]
    · obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, he3, h4]
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

/-! ### The decider -/

section Dec

variable [Fact (Irreducible (toPoly fIae))]

/-- `i` in `ℚ(i)`. -/
def iRf : NFC.NF fIae := NFC.mk fIae [0, 1]

/-- An element `a + b i` of `ℚ(i)` as a tree (`3 ↦ i`). -/
def cstME (c : NFC.NF fIae) : ME := .add (.cst (c.1.getD 0 0)) (.mul (.cst (c.1.getD 1 0)) (.atom 3))

/-- The arguments of the inverses of a tree. -/
def t4InvArgs : ME → List ME
  | .inv a => a :: t4InvArgs a
  | .add a b => t4InvArgs a ++ t4InvArgs b
  | .mul a b => t4InvArgs a ++ t4InvArgs b
  | .neg a => t4InvArgs a
  | _ => []

/-- `a / b` when `a = c b` with `c` constant, from the leading coefficients (not trusted). -/
def ratL {α : Type*} (O : COps α) (rec : α → α → Option (NFC.NF fIae)) (a b : GFrac α) :
    Option (NFC.NF fIae) :=
  rec (O.mul (GPoly.lead O (GPoly.trim O a.1)) (GPoly.lead O (GPoly.trim O b.2)))
    (O.mul (GPoly.lead O (GPoly.trim O a.2)) (GPoly.lead O (GPoly.trim O b.1)))

/-- The quotient in `ℚ(i)`. -/
def rat0 (a b : NFC.NF fIae) : Option (NFC.NF fIae) := if b = 0 then none else some (a / b)

/-- **The residue** at the factor of the denominator when it is a constant (not trusted): the
residue polynomial `u₂ / (c₂ c₁)` of the search `nFind`, of degree `0`. -/
def resCst (pq : CPoly ℚ) (tb₁ : ME) (cc : GPoly.NCert (GFrac (GFrac (GFrac (NFC.NF fIae))))) :
    Option (NFC.NF fIae) :=
  let O := O3 iRf pq tb₁
  let u := GPoly.trim O cc.u2
  if u.length ≤ 1 then
    ratL (O2 pq) (ratL (T4.O1 (NFC.NF fIae)) (ratL (T4.O0 (NFC.NF fIae)) rat0))
      (u.headD O.zero) (O.mul cc.c2 cc.c1) |>.filter (· ≠ 0)
  else none

/-- Does a tree contain the atom `n`? -/
def meHas (n : ℕ) : ME → Bool
  | .atom i => i == n
  | .add a b => meHas n a || meHas n b
  | .mul a b => meHas n a || meHas n b
  | .neg a => meHas n a
  | .inv a => meHas n a
  | .cst _ => false

/-- The candidates `c log D` (not trusted): `c` a small rational or the constant residue,
`D` a denominator of the expression with `τ₂` (atom `4`) that is not `τ₂` itself. -/
def t4Cands (cs : List ME) (tf : ME) : List GAnti :=
  ((t4InvArgs tf).filter fun D ↦ meHas 4 D && decide (D ≠ .atom 4)).dedup.flatMap fun D ↦
    cs.map fun c ↦ { v := .cst 0, logs := [(c, D)], rs := [] }

/-- The gate: the factor `sd` of the denominator `D = τ₂ᵏ sd` has degree at most `2` in `τ₂`
(the Cramer solutions of the search grow fast with the degree). -/
def t4Small4 (pq : CPoly ℚ) (tb₁ tf : ME) : Bool :=
  let O := O3 iRf pq tb₁
  let D := GPoly.trim O (rd4 iRf pq tb₁ tf).2
  decide (D.length - (D.takeWhile O.isZero).length ≤ 3)

/-- The small rational constants tried first. -/
def t4Small : List ME := ([1, -1, 2, -2, 1/2, -1/2, 3, -3] : List ℚ).map ME.cst

end Dec

/-- **Two exponentials `exp(i r₁)`, `exp(i r₂)` over `ℚ(i)(x)(v)`**, `v = exp a₁`: *not
elementary* by a non-constant residue at a factor of the denominator in the second
(`nTest`), *elementary* by a checked `c log D`. -/
def t4Pair (tryE : Bool) (a1 n₁ n₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (polyOf a1).bind fun pq ↦ (kArg n₁).bind fun r₁ ↦ (kArg n₂).bind fun r₂ ↦
    (rd2 (.exp a1) r₁).bind fun l₁ ↦ (rd2 (.exp a1) r₂).bind fun l₂ ↦
    (toME2 (.exp a1) r₁).bind fun tb₁ ↦ (toME2 (.exp a1) r₂).bind fun tb₂ ↦
    (toME4 (.exp a1) n₁ n₂ e).bind fun tf ↦
      if !CPoly.isZero (CPoly.deriv pq) &&
          indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂) &&
          t4Small4 pq tb₁ tf then
        let ok : GAnti → Bool := fun A ↦ gCheck (O4 iRf pq tb₁ tb₂) (at4 iRf pq tb₁) A tf
        if tryE && (t4Cands t4Small tf).any ok then some true
        else
          let cc := nFind4 iRf pq tb₁ tb₂ tf
          if nTest iRf pq tb₁ tb₂ tf cc then some false
          else if tryE && (t4Cands ((resCst pq tb₁ cc).toList.map cstME) tf).any ok then
            some true
          else none
      else none
  else none

/-- The cheap conditions of `t4Pair` for the order `n₁`, `n₂` (`τ₂ = n₂` on top): the readings,
the independence certificate and the degree gate. -/
def t4Gate (a1 n₁ n₂ e : UE) : Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    ((polyOf a1).bind fun pq ↦ (kArg n₁).bind fun r₁ ↦ (kArg n₂).bind fun r₂ ↦
    (rd2 (.exp a1) r₁).bind fun l₁ ↦ (rd2 (.exp a1) r₂).bind fun l₂ ↦
    (toME2 (.exp a1) r₁).bind fun tb₁ ↦ (toME4 (.exp a1) n₁ n₂ e).bind fun tf ↦
      some (!CPoly.isZero (CPoly.deriv pq) &&
        indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂) &&
        t4Small4 pq tb₁ tf)).getD false
  else false

/-- **Sines and cosines of two arguments in a denominator** (the reading): one base
`exp a₁`, `a₁ ∈ ℚ[x]`, exactly two other exponential nodes; the first order that passes the
cheap conditions (`t4Gate`) is decided (one costly search only). -/
def t4Decide (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] =>
    match xbNs a1 e with
    | [n₁, n₂] =>
      if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
            decide (s = n₁) || decide (s = n₂)) &&
          decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) then
        if t4Gate a1 n₁ n₂ e then t4Pair true a1 n₁ n₂ e else t4Pair true a1 n₂ n₁ e
      else none
    | _ => none
  | _ => none

/-- `runTrigN` with `t4Decide`. -/
def tDecideT4 (bs : List UE) (e : UTN) : Option Bool := runTrigN t4Decide bs e

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the values of the nodes, then `t4_not` / `t4_el`
theorem t4Pair_spec (tryE : Bool) (a1 n₁ n₂ e : UE) (ans : Bool)
    (h : t4Pair tryE a1 n₁ n₂ e = some ans)
    (hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s = n₁ ∨ s = n₂)
    (hκm : UT.kap ∈ e.nodes) (hbm : UE.exp a1 ∈ e.nodes) (h1m : n₁ ∈ e.nodes)
    (h2m : n₂ ∈ e.nodes) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [t4Pair, dif_neg hf] at h
    cases h
  rw [t4Pair, dif_pos hf] at h
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨pq, hpq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₁, hr₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₂, hr₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l₁, hl₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l₂, hl₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tb₁, htb₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tb₂, htb₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tf, htf, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hok : (!CPoly.isZero (CPoly.deriv pq) &&
      indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂) && t4Small4 pq tb₁ tf) = true
  swap
  · rw [if_neg hok] at h
    cases h
  rw [if_pos hok] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hdp, hcert⟩, -⟩ := hok
  -- `i`
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by rw [hκn]; push_cast; ring
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι iRf = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  have hd : ∀ w : E, (ρ UT.kap * w)′ = ρ UT.kap * w′ := fun w ↦ by
    rw [Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  -- the base
  obtain ⟨hvd, hv0⟩ := hR.2.1 a1 hbm
  have hav : UE.val x ρ a1 = aeval x (CPoly.toPoly pq) := polyOf_val x ρ a1 pq hpq
  have hv : (ρ (.exp a1))′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * ρ (.exp a1) := by
    rw [hvd, hav, deriv_aeval_rat x hx, CPoly.toPoly_deriv]
  have hpq0 : CPoly.toPoly (CPoly.deriv pq) ≠ 0 := fun h0 ↦ by
    rw [(CPoly.isZero_iff _).mpr h0] at hdp
    exact Bool.noConfusion hdp
  -- the two exponentials
  have hn₁ := kArg_spec n₁ r₁ hr₁
  have hn₂ := kArg_spec n₂ r₂ hr₂
  have htd : ∀ (n r : UE) (l : List (CPoly ℚ)), n = .exp (.mul UT.kap r) → n ∈ e.nodes →
      rd2 (.exp a1) r = some l → (ρ n)′ = ρ UT.kap *
        (evV (algebraMap ℚ E) x (ρ (.exp a1)) l)′ * ρ n ∧ ρ n ≠ 0 := by
    intro n r l hn hm hl
    subst hn
    obtain ⟨h1, h2⟩ := hR.2.1 _ hm
    refine ⟨?_, h2⟩
    rw [h1, ← rd2_val x ρ (.exp a1) r l hl]
    exact congrArg (· * ρ _) (hd _)
  obtain ⟨ht₁, ht₁0⟩ := htd n₁ r₁ l₁ hn₁ h1m hl₁
  obtain ⟨ht₂, ht₂0⟩ := htd n₂ r₂ l₂ hn₂ h2m hl₂
  have hb : ∀ (r : UE) (tb : ME) (l : List (CPoly ℚ)), toME2 (.exp a1) r = some tb →
      rd2 (.exp a1) r = some l → tb.ev (g2 x (ρ (.exp a1)) (ρ UT.kap)) =
        evV (algebraMap ℚ E) x (ρ (.exp a1)) l := fun r tb l h₁ h₂ ↦ by
    rw [toME2_val x ρ (.exp a1) _ rfl rfl r tb h₁, rd2_val x ρ (.exp a1) r l h₂]
  have hval : tf.ev (g4 x (ρ (.exp a1)) (ρ n₁) (ρ UT.kap) (ρ n₂)) = UE.val x ρ e :=
    toME4_val x ρ (.exp a1) n₁ n₂ _ rfl rfl rfl rfl rfl e tf htf
  -- the field
  have gen : ∀ z : E, z ∈ Subfield.closure (insert x (insert (ρ (.exp a1)) (insert (ρ n₁)
      (insert (ρ n₂) {c : E | c′ = 0})))) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl rfl)
    · rcases hnodes s hs with rfl | rfl | rfl | rfl
      · exact Subfield.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr hκ'))))
      · exact Subfield.subset_closure (Or.inr (Or.inl rfl))
      · exact Subfield.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
      · exact Subfield.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hEl : ∀ A : GAnti, gCheck (O4 iRf pq tb₁ tb₂) (at4 iRf pq tb₁) A tf = true →
      HasElementaryIntegral (UE.val x ρ e) := fun A hA ↦ by
    rw [← hval]
    exact t4_el ι hιc iRf x (ρ UT.kap) hx hιg hκ2 pq hpq0 (ρ (.exp a1)) hv0 hv l₁ l₂
      (ρ n₁) (ρ n₂) ht₁0 ht₂0 ht₁ ht₂ hcert tb₁ tb₂ (hb r₁ tb₁ l₁ htb₁ hl₁)
      (hb r₂ tb₂ l₂ htb₂ hl₂) A tf hA
  dsimp only at h
  split_ifs at h with hA1 hN hA2
  · -- elementary, a small rational
    obtain rfl := Option.some.inj h
    obtain ⟨A, -, hA⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ |>.mp hA1).2
    exact ⟨fun _ ↦ hEl A hA, fun _ ↦ rfl⟩
  · -- not elementary
    obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ Bool.noConfusion h0, fun hE ↦ ?_⟩
    rw [← hval] at hE
    exact absurd hE (t4_not ι hιc iRf x (ρ UT.kap) hx hιg hκ2 pq hpq0 (ρ (.exp a1)) hv0 hv l₁ l₂
      (ρ n₁) (ρ n₂) ht₁0 ht₂0 ht₁ ht₂ hcert tb₁ tb₂ (hb r₁ tb₁ l₁ htb₁ hl₁)
      (hb r₂ tb₂ l₂ htb₂ hl₂) gen tf _ hN)
  · -- elementary, the residue
    obtain rfl := Option.some.inj h
    obtain ⟨A, -, hA⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ |>.mp hA2).2
    exact ⟨fun _ ↦ hEl A hA, fun _ ↦ rfl⟩

/-- **`t4Decide` is correct** (the shape of `uDecideS_spec`). -/
theorem t4Decide_spec (e : UE) (ans : Bool) (h : t4Decide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold t4Decide at h
  split at h
  · rename_i a1 _
    split at h
    · rename_i n₁ n₂ hns
      split at h
      swap
      · cases h
      rename_i hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        at hok
      obtain ⟨⟨hall, hκm⟩, hbm⟩ := hok
      have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s = n₁ ∨ s = n₂ := by
        intro s hs
        have := hall s hs
        tauto
      have hnsm : ∀ N ∈ xbNs a1 e, N ∈ e.nodes := fun N hN ↦ by
        rw [xbNs] at hN
        have h1 := (List.mem_filter.mp hN).1
        rw [expNodes, List.mem_dedup] at h1
        exact (List.mem_filter.mp h1).1
      have h1m : n₁ ∈ e.nodes := hnsm n₁ (by rw [hns]; simp)
      have h2m : n₂ ∈ e.nodes := hnsm n₂ (by rw [hns]; simp)
      split at h
      · exact t4Pair_spec true a1 n₁ n₂ e ans h hnodes hκm hbm h1m h2m hC x ρ hx hR hG
      · exact t4Pair_spec true a1 n₂ n₁ e ans h (fun s hs ↦ by
          rcases hnodes s hs with h' | h' | h' | h' <;> tauto) hκm hbm h2m h1m hC x ρ hx hR hG
    · cases h
  · cases h

theorem t4Decide_ok : UOK t4Decide :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    t4Decide_spec e₀ ans h hC x ρ hx hR hG

/-- **Sines and cosines of two arguments in a denominator**: an answer of `tDecideT4` is the
decision, in every differential field generated over its constants by `x`, the values `S j`,
`C j` of the sines and the cosines of the arguments `bⱼ` (`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`,
`Sⱼ² + Cⱼ² = 1`) and the values of the other nodes. -/
theorem tDecideT4_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideT4 bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigN_spec t4Decide t4Decide_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

theorem tDecideT4_tok : TOK tDecideT4 :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideT4_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
