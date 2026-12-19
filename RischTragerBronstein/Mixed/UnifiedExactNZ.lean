import RischTragerBronstein.Mixed.UnifiedRexNZ

/-!
# Exact derivatives over transcendental denominators certified nonzero by elimination

`exCheck` (`Mixed/UnifiedExact.lean`) only inverts denominators that are polynomials in `x` alone
(`pureX`) or `1 + a²` for `atan a`, while `rexCheckN` (`Mixed/UnifiedRexNZ.lean`) uses the
elimination nonzero test `nzRec` (`K P′ + L P ≠ 0`, `nzRec_ne`) only when a radical node is
present. Radical-free quotients over transcendental polynomials such as
`3 ((…)(log(−2x − 2) log(x − 3) + 3) + …) eˣ / ((−x − 1)(x − 3)(log(−2x − 2) log(x − 3) + 3)²)`
(`g025`) were therefore missed by both and fell through to `paramLimC` → `GPoly.hermiteLoop` over
unreduced nested fractions.

Here:

* `nf3_of_nf3B`, `nzRec_of_nzRecB`: every normal form and nonzero certificate produced under the
  size gate `EX.nfBound` (`EX.nf3B`, `RXN.nzRecB`) is a valid certificate of `EX.nf3` and `nzRec`;
* `exNFNB e u`: `EX.nf3B EX.nfBound` on `sInv u` with `RXN.nzRecB e nzDepth`;
* `exCheckN e F R` (**`exCheckN_hei`**), `exDecideN e` (**`exDecideN_spec`**): `e − R = q F′`
  checked in `exNFNB e`, with quotient-rule proposals `N / D^{m−1}` for repeated transcendental
  denominator factors `D^m` (`EXSN.candsN`, solved by rational point evaluation and gated by
  `EX.nfBound`);
* `exAntiCheckN e F` (**`exAntiCheckN_deriv`**), `exAntiFindN e` (**`exAntiFindN_deriv`**):
  direct exact antiderivative `e = F′` for printing a certified antiderivative in the default and
  `--total` modes.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- Every result of the size-gated `EX.nf3B` is the exact result of `EX.nf3`. -/
lemma nf3_of_nf3B (B : ℕ) (A : List UE) (f : ℕ → Bool) (rl : LD.Rel) (nzP : LD.Pol → Bool) :
    ∀ (u : UE) (r : EX.NF), EX.nf3B B A f rl nzP u = some r → EX.nf3 A f rl nzP u = some r
  | .x, _, h => h
  | .cst _, _, h => h
  | .root _ _, _, h => h
  | .exp _, _, h => h
  | .log _, _, h => h
  | .atan _, _, h => h
  | .add a b, _, h => by
    simp only [EX.nf3B, EX.nf3, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def] at h ⊢
    obtain ⟨ra, hra, rb, hrb, hcost⟩ := h
    split_ifs at hcost
    obtain rfl := Option.some.inj hcost
    exact ⟨ra, nf3_of_nf3B B A f rl nzP a ra hra, rb, nf3_of_nf3B B A f rl nzP b rb hrb, rfl⟩
  | .mul a b, _, h => by
    simp only [EX.nf3B, EX.nf3, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def] at h ⊢
    obtain ⟨ra, hra, rb, hrb, hcost⟩ := h
    split_ifs at hcost
    obtain rfl := Option.some.inj hcost
    exact ⟨ra, nf3_of_nf3B B A f rl nzP a ra hra, rb, nf3_of_nf3B B A f rl nzP b rb hrb, rfl⟩
  | .neg a, _, h => by
    simp only [EX.nf3B, EX.nf3, Option.map_eq_some_iff] at h ⊢
    obtain ⟨ra, hra, rfl⟩ := h
    exact ⟨ra, nf3_of_nf3B B A f rl nzP a ra hra, rfl⟩
  | .inv a, _, h => by
    simp only [EX.nf3B, EX.nf3, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨ra, hra, hinv⟩ := h
    exact ⟨ra, nf3_of_nf3B B A f rl nzP a ra hra, hinv⟩

/-- Every eliminant produced by `RXN.elimQB` is an eliminant of `RN.elimQ`. -/
lemma mem_elimQ_of_elimQB (e : UE) (P Q : LD.Pol) (h : Q ∈ RXN.elimQB e P) : Q ∈ RN.elimQ e P := by
  unfold RXN.elimQB at h
  split_ifs at h
  · cases h
  · unfold RN.elimQ
    split at h
    · cases h
    · simp only [List.mem_filterMap, Option.map_eq_some_iff] at h ⊢
      obtain ⟨KL, hKL, r, hr, rfl⟩ := h
      exact ⟨KL, hKL, r, nf3_of_nf3B _ _ _ _ _ _ r hr, rfl⟩

/-- The size-gated `RXN.nzRecB` implies `nzRec`. -/
lemma nzRec_of_nzRecB (e : UE) :
    ∀ (k : ℕ) (P : LD.Pol), RXN.nzRecB e k P = true → nzRec e k P = true
  | 0, P, h => h
  | k + 1, P, h => by
    simp only [RXN.nzRecB, nzRec, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with (h | h) | ⟨Q, hQ, hk⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨Q, mem_elimQ_of_elimQB e P Q hQ, nzRec_of_nzRecB e k Q hk⟩

/-- Size-gated normal form over the atoms of `e` inverting polynomials certified nonzero by
`RXN.nzRecB`, after splitting inverses of products (`sInv`). -/
abbrev exNFNB (e u : UE) : Option EX.NF :=
  EX.nf3B EX.nfBound (.x :: e.nodes) (LD.nzA (.x :: e.nodes))
    (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) (RXN.nzRecB e nzDepth) (sInv u)

/-- **The check**: `e − R ≡ q F′` in `exNFNB e`, `R` a sum of terms of `ldDecide`. -/
def exCheckN (e F R : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    LD.ldSum (.x :: e.nodes) R &&
    match dUE F with
    | none => false
    | some d =>
      match exNFNB e (.add e (.neg R)), exNFNB e d with
      | some r, some s => EX.prop3 (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) r s
      | _, _ => false

theorem exCheckN_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F R : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (h : exCheckN e F R = true) :
    HasElementaryIntegral (UE.val x ρ e) := by
  unfold exCheckN at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hF, hRn⟩, hl⟩, hm⟩ := h
  have hf := ex_hf x ρ hR hx
  have hrl := ex_hrl x ρ hR hx
  have hX : ∀ P, RXN.nzRecB e nzDepth P = true → LD.pev (LD.gA x ρ (.x :: e.nodes)) P ≠ 0 :=
    fun P hP ↦ nzRec_ne x ρ e hR hx nzDepth P (nzRec_of_nzRecB e nzDepth P hP)
  split at hm
  · simp at hm
  · next d hd =>
    split at hm
    · next r s hr hs =>
      obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x ρ _ _ _ _ hf hrl hX _ r (nf3_of_nf3B _ _ _ _ _ _ r hr)
      obtain ⟨n₂, q₂, v₂⟩ := EX.nf3_val x ρ _ _ _ _ hf hrl hX _ s (nf3_of_nf3B _ _ _ _ _ _ s hs)
      rw [val_sInv] at v₁ v₂
      obtain ⟨q, hq⟩ := EX.prop3_val x ρ _ _ hrl r s hm (LD.mev_ne_zero _ _ _ hf n₁) q₁
        (LD.mev_ne_zero _ _ _ hf n₂) q₂
      have hdv := dUE_val x ρ hR hx F d hF hd
      have hRe := ldSum_hei x ρ hR hx R hRn hl
      have h1 : UE.val x ρ e + -UE.val x ρ R = q * UE.val x ρ d := by
        have := v₁
        simp only [UE.val] at this
        rw [this, hq, ← v₂]
      have heq : UE.val x ρ e = ((q : E) * UE.val x ρ F)′ + UE.val x ρ R := by
        rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul,
          ← hdv]
        linear_combination h1
      rw [heq]
      exact (hasElementaryIntegral_of_deriv _).add hRe
    · simp at hm

/-- **Direct antiderivative check**: `e − F′ ≡ 0` in `exNFNB e`. -/
def exAntiCheckN (e F : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    match dUE F with
    | none => false
    | some d =>
      match exNFNB e (.add e (.neg d)) with
      | some r =>
        decide (LD.clean (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) r.1 = [])
      | none => false

/-- **Soundness of `exAntiCheckN`**: `⟦F⟧′ = ⟦e⟧`. -/
theorem exAntiCheckN_deriv {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (h : exAntiCheckN e F = true) :
    (UE.val x ρ F)′ = UE.val x ρ e := by
  unfold exAntiCheckN at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hF, hm⟩ := h
  have hf := ex_hf x ρ hR hx
  have hrl := ex_hrl x ρ hR hx
  have hX : ∀ P, RXN.nzRecB e nzDepth P = true → LD.pev (LD.gA x ρ (.x :: e.nodes)) P ≠ 0 :=
    fun P hP ↦ nzRec_ne x ρ e hR hx nzDepth P (nzRec_of_nzRecB e nzDepth P hP)
  split at hm
  · simp at hm
  · next d hd =>
    split at hm
    · next r hr =>
      obtain ⟨_, _, v₁⟩ := EX.nf3_val x ρ _ _ _ _ hf hrl hX _ r (nf3_of_nf3B _ _ _ _ _ _ r hr)
      rw [val_sInv] at v₁
      have hdv := dUE_val x ρ hR hx F d hF hd
      have hp0 : LD.pev (LD.gA x ρ (.x :: e.nodes)) r.1 = 0 := by
        rw [← LD.pev_clean _ _ hrl, of_decide_eq_true hm, LD.pev_nil]
      simp only [UE.val, hp0, zero_mul] at v₁
      rw [hdv] at v₁
      linear_combination -v₁
    · simp at hm

namespace EXSN

open EXS

/-- Multiplicative factors of a product (up to sign). -/
def mulFacs : UE → List UE
  | .mul a b => mulFacs a ++ mulFacs b
  | .neg a => mulFacs a
  | u => [u]

/-- Whether `e` is radical-free and has an `.inv` containing `.log`, `.exp`, or `.atan`. -/
def hasTransInv : UE → Bool
  | .x | .cst _ => false
  | .add a b | .mul a b => hasTransInv a || hasTransInv b
  | .neg a | .exp a | .log a | .atan a => hasTransInv a
  | .root _ _ => false
  | .inv d =>
    d.nodes.any (fun n ↦ match n with | .exp _ | .log _ | .atan _ => true | _ => false) ||
      hasTransInv d

/-- Repeated non-polynomial denominator factors `D^{m−1}` (`m ≥ 2`) inside `.inv` subterms. -/
def repInvDens : UE → List UE
  | .x | .cst _ => []
  | .add a b | .mul a b => repInvDens a ++ repInvDens b
  | .neg a => repInvDens a
  | .inv d =>
    let fs := mulFacs d
    let ds := fs.dedup.filterMap fun f ↦
      let m := fs.count f
      if 2 ≤ m && !f.nodes.isEmpty && (polyOf f).isNone then
        some (.inv (pw f (m - 1)))
      else none
    ds ++ repInvDens d
  | .root _ a | .exp a | .log a | .atan a => repInvDens a

/-- Fast untrusted normal form for proposal generation (no `nzRec` calls). -/
def exNFQuick (e u : UE) : Option EX.NF :=
  EX.nf3B EX.nfBound (.x :: e.nodes) (LD.nzA (.x :: e.nodes))
    (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) (fun P ↦ decide (P ≠ [])) (sInv u)

/-- Evaluate a monomial `m` at rational atom values `g`. -/
def evMonoQ (g : ℕ → ℚ) (m : List ℕ) : ℚ :=
  (m.zipIdx.map fun ki ↦ g ki.2 ^ ki.1).prod

/-- Evaluate a polynomial `P` at rational atom values `g`. -/
def evPolQ (g : ℕ → ℚ) (P : LD.Pol) : ℚ :=
  (P.map fun t ↦ t.2 * evMonoQ g t.1).sum

/-- Evaluate a normal form `r` at rational atom values `g` (`none` if its denominator vanishes). -/
def evNFQ (g : ℕ → ℚ) (r : EX.NF) : Option ℚ :=
  let den := evMonoQ g r.2.1 * evPolQ g r.2.2
  if den = 0 then none else some (evPolQ g r.1 / den)

/-- Build `need` linear-system rows by evaluating `cols` and `tgt` at points in `ℚ`. -/
def ptsRows (cols : List EX.NF) (tgt : EX.NF) (need : ℕ) : List (List ℚ) :=
  (List.range (4 * need + 12)).foldl (fun (acc : List (List ℚ)) (k : ℕ) ↦
    if need ≤ acc.length then acc else
    let g : ℕ → ℚ := fun i ↦
      ((((k + 1) * (i + 3) * 17 + (i + 1) * (i + 2) * 7 + k * k * 5) % 89 + 2 : ℕ) : ℚ)
    match cols.mapM (evNFQ g), evNFQ g tgt with
    | some cs, some tv => acc ++ [cs ++ [tv]]
    | _, _ => acc) []

/-- Quotient-rule and standard exact-part proposals `(F, R)` solved by rational point evaluation. -/
def candsN (e : UE) : List (UE × UE) :=
  if (e.nodes.any fun n ↦ match n with | .root _ _ => true | _ => false) || !hasTransInv e then
    []
  else
  let A := UE.x :: e.nodes
  let ts := (terms e).dedup
  let recs := ts.filter (LD.ldTerm A)
  let unrec := ts.filter fun t ↦ !LD.ldTerm A t && (repInvDens t).isEmpty
  let dens := (repInvDens e).dedup.take 3
  let exps : List UE := (UE.cst 1) ::
    (e.nodes.eraseDups.filter fun u ↦ match u with | .exp _ => true | _ => false).take 3
  let las := (laNodes e).dedup.take 4
  let nums : List UE := (([UE.cst 1, UE.x, UE.mul UE.x UE.x] : List UE) ++
    (las.flatMap fun u ↦ ([u, UE.mul UE.x u] : List UE))).dedup
  let qcs : List UE := dens.flatMap fun den ↦
    exps.flatMap fun ex ↦
      nums.map fun num ↦
        let ne := if ex = UE.cst 1 then num else UE.mul num ex
        UE.mul (if num = UE.cst 1 then ex else ne) den
  let bcs : List UE := ((unrec.flatMap fun t ↦ ([core t, UE.mul UE.x (core t)] : List UE)) ++
    (las.flatMap fun u ↦ ([u, UE.mul u u, UE.mul UE.x u] : List UE))).dedup
  let cs := (qcs ++ bcs).dedup.take 32
  if cs.isEmpty then [] else
  let cc : List (UE × EX.NF) := cs.filterMap fun F ↦
    (dUE F).bind fun d ↦ (exNFQuick e d).map fun r ↦ (F, r)
  let rc : List (UE × EX.NF) := recs.filterMap fun t ↦ (exNFQuick e t).map fun r ↦ (t, r)
  let nCols := cc.length + rc.length
  if cc.isEmpty || 36 < nCols then [] else
  match exNFQuick e e with
  | none => []
  | some tgt =>
    let rows := ptsRows ((cc ++ rc).map (·.2)) tgt (nCols + 4)
    if rows.length < nCols then [] else
    match solveLin nCols rows with
    | none => []
    | some sol =>
      [(sumC (cc.map (·.1)) (sol.take cc.length), sumC (rc.map (·.1)) (sol.drop cc.length))]

/-- Whether `e` is a radical-free tower of height ≥ 3 containing an exponential and a repeated
denominator factor mixing ≥ 2 distinct transcendental nodes (speed gate for `paramLimC`). -/
def heavyTowerDen (e : UE) : Bool :=
  !(e.nodes.any fun n ↦ match n with | .root _ _ => true | _ => false) &&
    decide (3 ≤ e.nodes.eraseDups.length) &&
    (e.nodes.any fun n ↦ match n with | .exp _ => true | _ => false) &&
    (repInvDens e).any fun invD ↦ decide (2 ≤ invD.nodes.eraseDups.length)

end EXSN

/-- **Exact derivatives over transcendental denominators certified nonzero by `nzRec`, plus terms
of `ldDecide`: elementary.** -/
def exDecideN (e : UE) : Option Bool :=
  if (EXSN.candsN e).any (fun p ↦ exCheckN e p.1 p.2) then some true else none

/-- **`exDecideN` is correct.** -/
theorem exDecideN_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : exDecideN e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold exDecideN at h
  split_ifs at h with ht
  obtain rfl := Option.some.inj h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  exact ⟨fun _ ↦ exCheckN_hei x ρ e p.1 p.2 hR hx hp, fun _ ↦ rfl⟩

/-- **Find a certified exact antiderivative `F` with `⟦F⟧′ = ⟦e⟧`**, if `EXSN.candsN` proposes one
with `R = 0`. -/
def exAntiFindN (e : UE) : Option UE :=
  ((EXSN.candsN e).map (·.1)).find? (exAntiCheckN e)

/-- **Soundness of `exAntiFindN`**: `(UE.val x ρ F)′ = UE.val x ρ e`. -/
theorem exAntiFindN_deriv {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (h : exAntiFindN e = some F) :
    (UE.val x ρ F)′ = UE.val x ρ e :=
  exAntiCheckN_deriv x ρ e F hR hx (List.find?_some h)

end Uni
