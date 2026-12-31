import RischTragerBronstein.Mixed.UnifiedAsinQ
import RischTragerBronstein.Mixed.UnifiedAntiPrint
import RischTragerBronstein.Mixed.ExactAnti239
import RischTragerBronstein.Mixed.ExactProp222

/-!
# (a270) The identity of the checks `axCheckF`, `axCheckK` as an antiderivative

The arcsine routes (`axS`, `axB`, `axDQ`, `axQ1`, …) answer *elementary* when a proposal
`F, R, L, T` passes the check `e − (R + L + T) ≡ q F′` in normal forms (`axCheckF`, `axCheckK`),
`R` a sum of terms of `ldDecide`, `L` logarithmic derivatives, `T` arctangent terms
`B′/(B² + c)`. The theorems of those routes (`axCheckF_hei`, `axCheckK_hei`) keep only the
existence of an elementary integral. Here the same computation returns the data of the
antiderivative, with the identity it satisfies:

* `Anti` — `q`, `F`, logarithmic terms `(c, D)`, arctangent terms `(k, B, c)`; `Anti.Holds x ρ v`:
  `v = (q F)′ + ∑ c D′/D + ∑ k B′/(B² + c)` for the values at `x`, `ρ`.
* `axQ`, `axQ_eq` — the check with the subtracted expression `S` arbitrary, returning the ratio
  `q` of the cross multiplication: `e = (q F)′ + S`.
* `ldLogs`, `ldLogs_val` — `R` read as logarithmic derivatives `q D′/D` (the terms `a/b` with
  `a ≡ q b′` of `ldDecide`, the ratio `q` explicit: `propOK_valQ`); a term that is only an
  exponential polynomial (`termL`) is not read (no certificate then).
* `atTerms`, `atTerms_val` — `T` read as `∑ k B′/(B² + c)` (the shape checked by `atSum`).
* `axCertF`, `axCertK` (`axCertF_holds`, `axCertK_holds`) — the certificates of the two checks;
  `axAnti0`, `axAntiQ` on the proposals of `AXS.cands`, `AXQ.candsQ` (`axAnti0_ok`,
  `axAntiQ_ok`: in every differential field of characteristic zero with `x′ = 1` and values
  realizing the nodes).
* Transport: `holds_repl` (a node replaced by a term of the same value, the antiderivative read
  back through the inverse replacement, `repl_core`); antiderivatives by cases `CAnti`, each
  with its conditions `⟦l⟧ = ⟦r⟧`; `replC`/`replC_ok` (the replacement as a condition), `sgnC`
  (`√a = ± q √b`: one antiderivative for each sign), `brC` (one real branch: the condition is
  `RealBranch`), `antiAll`/`antiAll_ok`.

* `tidy`, `tidy_val` — the expressions without factors `1` and terms `0` (same values);
  `antiS`, `antiQ` (the certificates of the two checks under the cases above), `subSrc`
  (the source used after `u = sin θ`, …), with `antiS_ok`, `antiQ_ok`, `subSrc_ok`.
* `rxCands`, `rxAnti`, `antiR` (`antiR_ok`) — sines, cosines, exponentials of a root `y` of
  `x`, read through `exp(i y)`: a combination of `yʲ exp(± i y)…` with coefficients in `ℚ` or
  `ℚ i` proposed modulo a prime and checked by `axQ`. No substitution `x = uᵏ` is involved.

No statement here differentiates a printed answer: each is the identity that the check of the
decision establishes.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace AN270

open LD AX

/-- **The data of an antiderivative**: `q F + ∑ c log D + ∑ (k/√c) atan(B/√c)`. -/
structure Anti where
  q : ℚ
  F : UE
  Ls : List (ℚ × UE)
  Ts : List (ℚ × UE × ℚ)

/-- **`v = (q F)′ + ∑ c D′/D + ∑ k B′/(B² + c)`** for the values at `x`, `ρ`. -/
def Anti.Holds {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (v : E) (A : Anti) : Prop :=
  v = ((A.q : E) * UE.val x ρ A.F)′ +
    (A.Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum +
    (A.Ts.map fun p ↦ (p.1 : E) * ((UE.val x ρ p.2.1)′ *
      (UE.val x ρ p.2.1 * UE.val x ρ p.2.1 + (p.2.2 : E))⁻¹)).sum

/-- The expressions of an antiderivative mapped. -/
def Anti.map (f : UE → UE) (A : Anti) : Anti :=
  ⟨A.q, f A.F, A.Ls.map fun p ↦ (p.1, f p.2), A.Ts.map fun p ↦ (p.1, f p.2.1, p.2.2)⟩

/-! ### The expressions without their factors `1` and terms `0` -/

/-- `a · b` without a factor `1` or `0`, the constants multiplied. -/
def mkMul (a b : UE) : UE :=
  match a, b with
  | .cst p, .cst q => .cst (p * q)
  | .cst p, b => if p = 1 then b else if p = 0 then .cst 0 else .mul (.cst p) b
  | a, .cst q => if q = 1 then a else if q = 0 then .cst 0 else .mul a (.cst q)
  | a, b => .mul a b

/-- `a + b` without a term `0`, the constants added. -/
def mkAdd (a b : UE) : UE :=
  match a, b with
  | .cst p, .cst q => .cst (p + q)
  | .cst p, b => if p = 0 then b else .add (.cst p) b
  | a, .cst q => if q = 0 then a else .add a (.cst q)
  | a, b => .add a b

/-- `−a`, a constant negated, a double negation removed. -/
def mkNeg (a : UE) : UE :=
  match a with
  | .cst p => .cst (-p)
  | .neg b => b
  | a => .neg a

/-- **The expression without its factors `1` and its terms `0`** (outside the nodes, which are
left as they are: a node is known by its expression). -/
def tidy : UE → UE
  | .add a b => mkAdd (tidy a) (tidy b)
  | .mul a b => mkMul (tidy a) (tidy b)
  | .neg a => mkNeg (tidy a)
  | .inv a => .inv (tidy a)
  | e => e

section SemTidy

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma mkMul_val (a b : UE) : UE.val x ρ (mkMul a b) = UE.val x ρ a * UE.val x ρ b := by
  unfold mkMul
  split
  · simp [UE.val]
  · split_ifs with h1 h0
    · simp [UE.val, h1]
    · simp [UE.val, h0]
    · rfl
  · split_ifs with h1 h0
    · simp [UE.val, h1]
    · simp [UE.val, h0]
    · rfl
  · rfl

lemma mkAdd_val (a b : UE) : UE.val x ρ (mkAdd a b) = UE.val x ρ a + UE.val x ρ b := by
  unfold mkAdd
  split
  · simp [UE.val]
  · split_ifs with h0
    · simp [UE.val, h0]
    · rfl
  · split_ifs with h0
    · simp [UE.val, h0]
    · rfl
  · rfl

lemma mkNeg_val (a : UE) : UE.val x ρ (mkNeg a) = -UE.val x ρ a := by
  unfold mkNeg
  split
  · simp [UE.val]
  · simp [UE.val]
  · rfl

/-- **`tidy` keeps the value**, for every assignment of the nodes. -/
lemma tidy_val : ∀ e : UE, UE.val x ρ (tidy e) = UE.val x ρ e
  | .add a b => by rw [tidy, mkAdd_val, tidy_val a, tidy_val b]; rfl
  | .mul a b => by rw [tidy, mkMul_val, tidy_val a, tidy_val b]; rfl
  | .neg a => by rw [tidy, mkNeg_val, tidy_val a]; rfl
  | .inv a => by rw [tidy]; simp only [UE.val]; rw [tidy_val a]
  | .x => rfl
  | .cst _ => rfl
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

end SemTidy

/-- The identity of an antiderivative depends on the values of its expressions only. -/
lemma Anti.holds_map {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (f : UE → UE) (hf : ∀ m, UE.val x ρ (f m) = UE.val x ρ m) (v : E) (A : Anti)
    (h : A.Holds x ρ v) : (A.map f).Holds x ρ v := by
  unfold Anti.Holds at h ⊢
  rw [h]
  simp only [Anti.map, List.map_map, Function.comp_def, hf]

/-- A correct source of antiderivatives: in every differential field of characteristic zero with
`x′ = 1` and values realizing the nodes. -/
def AOK (D : UE → Option Anti) : Prop :=
  ∀ (e : UE) (A : Anti), D e = some A → ∀ {E : Type} [Field E] [CharZero E] [Differential E]
    (x : E) (ρ : UE → E), x′ = 1 → Realizes x ρ e → A.Holds x ρ (UE.val x ρ e)

lemma AOK.orElse {D₁ D₂ : UE → Option Anti} (h₁ : AOK D₁) (h₂ : AOK D₂) :
    AOK (fun e ↦ (D₁ e).orElse fun _ ↦ D₂ e) := by
  intro e A h E _ _ _ x ρ hx hR
  have h : ((D₁ e).orElse fun _ ↦ D₂ e) = some A := h
  rcases h1 : D₁ e with _ | A'
  · rw [h1] at h
    exact h₂ e A h x ρ hx hR
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    exact h₁ e _ h1 x ρ hx hR

/-! ### The check with its ratio -/

/-- **The check `e − S ≡ q F′`** in the normal forms of `axCheckK` (`k` levels of elimination in
the nonzero test), returning `q`. -/
def axQ (k : ℕ) (fl : List Bool) (e F S : UE) : Option ℚ :=
  if F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) then
    match dnf (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
        (nzT e (fun j ↦ fl.getD j false) k) (smE e (fun j ↦ fl.getD j false)) F with
    | none => none
    | some rs =>
      match nfK k fl e (sInv (.add e (.neg S))) with
      | some r => if propG (clE e) r rs.2 then some (RTX.propQ (clE e) r rs.2) else none
      | none => none
  else none

/-- **The identity behind the check**: `e = (q F)′ + S`. -/
theorem axQ_eq {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (k : ℕ) (fl : List Bool) (e F S : UE) (q : ℚ) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axQ k fl e F S = some q) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ + UE.val x ρ S := by
  unfold axQ at h
  split_ifs at h with hF
  simp only [List.all_eq_true, decide_eq_true_eq] at hF
  have hcl := pev_clE x ρ e hR hx
  have hX := nzT_ne x ρ e hR hx _ hfl k
  split at h
  · simp at h
  · next rr hd =>
    split at h
    · next r hr =>
      split_ifs at h with hm
      obtain rfl := Option.some.inj h
      have hsm := smE_ok x ρ e hR hx _ hfl
      obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
      obtain ⟨⟨n₁, q₁⟩, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      have hq' := RTX.propG_valQ (clE e) _ hcl r rr.2 hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      have h1 : UE.val x ρ e + -(UE.val x ρ S) =
          (RTX.propQ (clE e) r rr.2 : E) * (UE.val x ρ F)′ := by
        have := v₁
        simp only [UE.val, AX.ev] at this ⊢
        rw [this, hq', hdv]
        rfl
      rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
      linear_combination h1
    · simp at h

/-! ### The terms of `ldDecide` that are logarithmic derivatives -/

/-- The ratio of `LD.propOK`. -/
def propOKQ (rl : Rel) (r s : Pol × List ℕ) : ℚ :=
  ratio rl (pmul r.1 [(s.2, 1)]) (pmul s.1 [(r.2, 1)])

/-- `LD.propOK_val` with its `q` explicit. -/
lemma propOK_valQ {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (A : List UE)
    (rl : Rel) (hrl : RelOK (gA x ρ A) rl)
    (r s : Pol × List ℕ) (h : propOK rl r s = true) (hr : mev (gA x ρ A) r.2 ≠ 0)
    (hs : mev (gA x ρ A) s.2 ≠ 0) :
      pev (gA x ρ A) r.1 * (mev (gA x ρ A) r.2)⁻¹ =
        (propOKQ rl r s : E) * (pev (gA x ρ A) s.1 * (mev (gA x ρ A) s.2)⁻¹) := by
  unfold propOK at h
  unfold propOKQ
  simp only [decide_eq_true_eq] at h
  set q := ratio rl (pmul r.1 [(s.2, 1)]) (pmul s.1 [(r.2, 1)])
  have h0 := pev_clean (gA x ρ A) rl hrl
    (pmul r.1 [(s.2, 1)] ++ pneg (pscale q (pmul s.1 [(r.2, 1)])))
  rw [h, pev_nil, pev_append, pev_pneg, pev_pscale, pev_pmul, pev_pmul, pev_single,
    pev_single] at h0
  push_cast at h0
  field_simp
  linear_combination -h0

/-- **`a ≡ q b′` formally**: the `q` of `LD.ldPair`. -/
def ldPairQ (A : List UE) (p : UE × UE) : Option ℚ :=
  match dUE p.2 with
  | some d =>
    match nf A (nzA A) (relA A (nzA A)) p.1, nf A (nzA A) (relA A (nzA A)) d with
    | some r, some s =>
      if propOK (relA A (nzA A)) r s then some (propOKQ (relA A (nzA A)) r s) else none
    | _, _ => none
  | none => none

/-- A term `a/b` with `a ≡ q b′`: `(q, b)`. -/
def ldTermQ (A : List UE) (t : UE) : Option (ℚ × UE) :=
  (splits t).findSome? fun p ↦ (ldPairQ A p).map fun q ↦ (q, p.2)

/-- **A sum of terms read as logarithmic derivatives** `∑ q b′/b` (`0` is the empty sum; a
term that is not of this shape: `none`). -/
def ldLogs (A : List UE) : UE → Option (List (ℚ × UE))
  | .add a b => do
    let la ← ldLogs A a
    let lb ← ldLogs A b
    pure (la ++ lb)
  | .neg a => (ldLogs A a).map fun l ↦ l.map fun p ↦ (-p.1, p.2)
  | t => if t = .cst 0 then some [] else (ldTermQ A t).map fun p ↦ [p]

section SemLD

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) {e : UE}

lemma ldPairQ_val (hR : Realizes x ρ e) (hx : x′ = 1) (p : UE × UE) (q : ℚ)
    (hp : ∀ n ∈ p.2.nodes, n ∈ e.nodes) (h : ldPairQ (.x :: e.nodes) p = some q) :
    UE.val x ρ p.1 * (UE.val x ρ p.2)⁻¹ =
      (q : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹ := by
  set A : List UE := .x :: e.nodes
  have hmemA : ∀ i, A.getD i (.cst 0) = .cst 0 ∨ A.getD i (.cst 0) ∈ A := by
    intro i
    by_cases hl : i < A.length
    · right
      rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
    · left
      exact List.getD_eq_default _ _ (by omega)
  have hf : ∀ i, LD.nzA A i = true → LD.gA x ρ A i ≠ 0 := by
    intro i hi
    rcases hmemA i with h0 | h0
    · simp only [LD.nzA, h0] at hi
      simp [LD.nzAt] at hi
    · refine nzAt_ne x ρ hR hx _ ?_ hi
      simpa [A] using h0
  have hrl : LD.RelOK (LD.gA x ρ A) (LD.relA A (LD.nzA A)) := by
    intro i n c m h hn
    obtain ⟨a, hu, hv⟩ := LD.rootRel_val x ρ A _ hf _ n c m h
    have hmem : UE.root n a ∈ e.nodes := by
      rcases hmemA i with h0 | h0
      · rw [h0] at hu
        cases hu
      · rw [hu] at h0
        rcases List.mem_cons.mp h0 with h0 | h0
        · cases h0
        · exact h0
    simp only [LD.gA, hu, UE.val]
    rw [hR.1 n a hmem, hv]
  unfold ldPairQ at h
  split at h
  · next d hd =>
    split at h
    · next r s hr hs =>
      split_ifs at h with hpo
      obtain rfl := Option.some.inj h
      obtain ⟨n₁, v₁⟩ := LD.nf_val x ρ A _ _ hf hrl _ r hr
      obtain ⟨n₂, v₂⟩ := LD.nf_val x ρ A _ _ hf hrl d s hs
      have hq := propOK_valQ x ρ A _ hrl r s hpo (LD.mev_ne_zero _ _ _ hf n₁)
        (LD.mev_ne_zero _ _ _ hf n₂)
      have hdv := dUE_val x ρ hR hx p.2 d hp hd
      rw [v₁, hq, ← v₂, hdv]
    · simp at h
  · simp at h

lemma ldTermQ_val (hR : Realizes x ρ e) (hx : x′ = 1) (t : UE) (q : ℚ) (b : UE)
    (ht : ∀ n ∈ t.nodes, n ∈ e.nodes) (h : ldTermQ (.x :: e.nodes) t = some (q, b)) :
    UE.val x ρ t = (q : E) * (UE.val x ρ b)′ * (UE.val x ρ b)⁻¹ := by
  unfold ldTermQ at h
  obtain ⟨p, hp, hpq⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨q', hq', hqq⟩ := Option.map_eq_some_iff.mp hpq
  simp only [Prod.mk.injEq] at hqq
  obtain ⟨rfl, rfl⟩ := hqq
  obtain ⟨h1, h2⟩ := splits_val x ρ t p hp
  rw [h2]
  exact ldPairQ_val x ρ hR hx p q' (fun n hn ↦ ht n (h1 n hn)) hq'

/-- The sum of the logarithmic derivatives of a list. -/
noncomputable def lsum (l : List (ℚ × UE)) : E :=
  (l.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum

lemma lsum_append (l₁ l₂ : List (ℚ × UE)) : lsum x ρ (l₁ ++ l₂) = lsum x ρ l₁ + lsum x ρ l₂ := by
  simp [lsum]

lemma lsum_neg (l : List (ℚ × UE)) :
    lsum x ρ (l.map fun p ↦ (-p.1, p.2)) = -lsum x ρ l := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih =>
    simp only [lsum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

lemma ldLogs_leaf (hR : Realizes x ρ e) (hx : x′ = 1) (t : UE) (l : List (ℚ × UE))
    (ht : ∀ n ∈ t.nodes, n ∈ e.nodes)
    (h : (if t = .cst 0 then some [] else (ldTermQ (.x :: e.nodes) t).map fun p ↦ [p]) = some l) :
    UE.val x ρ t = lsum x ρ l := by
  split_ifs at h with h0
  · obtain rfl := Option.some.inj h
    subst h0
    simp [lsum, UE.val]
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ldTermQ_val x ρ hR hx t p.1 p.2 ht hp]
    simp [lsum]

/-- **The value of a sum read by `ldLogs`.** -/
lemma ldLogs_val (hR : Realizes x ρ e) (hx : x′ = 1) : ∀ (t : UE) (l : List (ℚ × UE)),
    (∀ n ∈ t.nodes, n ∈ e.nodes) → ldLogs (.x :: e.nodes) t = some l →
      UE.val x ρ t = lsum x ρ l
  | .add a b, l, ht, h => by
    simp only [ldLogs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨la, ha, lb, hb, rfl⟩ := h
    rw [lsum_append, ← ldLogs_val hR hx a la (fun n hn ↦ ht n (List.mem_append_left _ hn)) ha,
      ← ldLogs_val hR hx b lb (fun n hn ↦ ht n (List.mem_append_right _ hn)) hb]
    rfl
  | .neg a, l, ht, h => by
    simp only [ldLogs] at h
    obtain ⟨la, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [lsum_neg, ← ldLogs_val hR hx a la ht ha]
    rfl
  | .x, l, ht, h => ldLogs_leaf x ρ hR hx _ l ht (by simpa [ldLogs] using h)
  | .cst _, l, ht, h => ldLogs_leaf x ρ hR hx _ l ht (by simpa [ldLogs] using h)
  | .mul _ _, l, ht, h => ldLogs_leaf x ρ hR hx _ l ht (by simpa [ldLogs] using h)
  | .inv _, l, ht, h => ldLogs_leaf x ρ hR hx _ l ht (by simpa [ldLogs] using h)
  | .root _ _, l, ht, h => ldLogs_leaf x ρ hR hx _ l ht (by simpa [ldLogs] using h)
  | .exp _, l, ht, h => ldLogs_leaf x ρ hR hx _ l ht (by simpa [ldLogs] using h)
  | .log _, l, ht, h => ldLogs_leaf x ρ hR hx _ l ht (by simpa [ldLogs] using h)
  | .atan _, l, ht, h => ldLogs_leaf x ρ hR hx _ l ht (by simpa [ldLogs] using h)

end SemLD

/-! ### The arctangent terms -/

/-- **A sum of rational multiples of `B′/(B·B + c)`** (the shape of `atSum`): the terms
`(k, B, c)`. -/
def atTerms : UE → Option (List (ℚ × UE × ℚ))
  | .add a b => do
    let la ← atTerms a
    let lb ← atTerms b
    pure (la ++ lb)
  | .cst q => if q = 0 then some [] else none
  | .mul a t =>
    match (match a with
      | .cst k => (atTerms t).map fun (l : List (ℚ × UE × ℚ)) ↦
          l.map fun (p : ℚ × UE × ℚ) ↦ (k * p.1, p.2)
      | _ => none) with
    | some l => some l
    | none =>
      match t with
      | .inv (.add (.mul B B') (.cst c)) =>
        if B = B' ∧ c ≠ 0 ∧ dUE B = some a then some [(1, B, c)] else none
      | _ => none
  | _ => none

section SemAT

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) {e : UE}

/-- The sum of the arctangent terms of a list. -/
noncomputable def tsum (l : List (ℚ × UE × ℚ)) : E :=
  (l.map fun p ↦ (p.1 : E) * ((UE.val x ρ p.2.1)′ *
    (UE.val x ρ p.2.1 * UE.val x ρ p.2.1 + (p.2.2 : E))⁻¹)).sum

lemma tsum_append (l₁ l₂ : List (ℚ × UE × ℚ)) :
    tsum x ρ (l₁ ++ l₂) = tsum x ρ l₁ + tsum x ρ l₂ := by
  simp [tsum]

lemma tsum_scale (k : ℚ) (l : List (ℚ × UE × ℚ)) :
    tsum x ρ (l.map fun p ↦ (k * p.1, p.2)) = (k : E) * tsum x ρ l := by
  induction l with
  | nil => simp [tsum]
  | cons a l ih =>
    simp only [tsum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- **The value of a sum read by `atTerms`.** -/
lemma atTerms_val (hR : Realizes x ρ e) (hx : x′ = 1) : ∀ (T : UE) (l : List (ℚ × UE × ℚ)),
    (∀ n ∈ T.nodes, n ∈ e.nodes) → atTerms T = some l → UE.val x ρ T = tsum x ρ l
  | .add a b, l, hn, h => by
    simp only [atTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨la, ha, lb, hb, rfl⟩ := h
    rw [tsum_append, ← atTerms_val hR hx a la (fun n hn' ↦ hn n (List.mem_append_left _ hn')) ha,
      ← atTerms_val hR hx b lb (fun n hn' ↦ hn n (List.mem_append_right _ hn')) hb]
    rfl
  | .cst q, l, _, h => by
    simp only [atTerms] at h
    split_ifs at h with hq
    obtain rfl := Option.some.inj h
    subst hq
    simp [tsum, UE.val]
  | .mul a t, l, hn, h => by
    simp only [atTerms] at h
    split at h
    · next l0 hl0 =>
      obtain rfl := Option.some.inj h
      split at hl0
      · next k =>
        obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl0
        rw [tsum_scale, ← atTerms_val hR hx t l'
          (fun n hn' ↦ hn n (List.mem_append_right _ hn')) hl']
        rfl
      · cases hl0
    · split at h
      · next B B' c _ =>
        split_ifs at h with hc
        obtain rfl := Option.some.inj h
        obtain ⟨rfl, -, hd⟩ := hc
        have hBn : ∀ n ∈ B.nodes, n ∈ e.nodes := fun n hn' ↦ hn n (by simp [UE.nodes, hn'])
        have hdv := dUE_val x ρ hR hx B a hBn hd
        simp [tsum, UE.val, hdv]
      · cases h
  | .x, _, _, h => by simp [atTerms] at h
  | .neg _, _, _, h => by simp [atTerms] at h
  | .inv _, _, _, h => by simp [atTerms] at h
  | .root _ _, _, _, h => by simp [atTerms] at h
  | .exp _, _, _, h => by simp [atTerms] at h
  | .log _, _, _, h => by simp [atTerms] at h
  | .atan _, _, _, h => by simp [atTerms] at h

end SemAT

/-! ### The certificates of the two checks -/

/-- All nodes of `m` are nodes of `e`. -/
def nodesIn (e m : UE) : Bool := m.nodes.all fun n ↦ decide (n ∈ e.nodes)

lemma nodesIn_spec {e m : UE} (h : nodesIn e m = true) : ∀ n ∈ m.nodes, n ∈ e.nodes := by
  simpa [nodesIn] using h

/-- **The certificate of `axCheckK`** (`e − (R + L + T) ≡ q F′`, `k` levels of elimination):
`q`, `F`, the logarithmic terms of `R` and `Ls`, the arctangent terms of `T`. -/
def axCertK (k : ℕ) (fl : List Bool) (e F R : UE) (Ls : List (ℚ × UE)) (T : UE) :
    Option Anti :=
  if nodesIn e R && nodesIn e T && Ls.all (fun p ↦ nodesIn e p.2) then do
    let L ← RTX.lgUE Ls
    let Rl ← ldLogs (UE.x :: e.nodes) R
    let Ts ← atTerms T
    let q ← axQ k fl e F (.add (.add R L) T)
    pure ⟨q, F, Rl ++ Ls, Ts⟩
  else none

/-- **The certificate of `axCheckF`** (`e − (R + T) ≡ q F′`). -/
def axCertF (fl : List Bool) (e F R T : UE) : Option Anti :=
  if nodesIn e R && nodesIn e T then do
    let Rl ← ldLogs (UE.x :: e.nodes) R
    let Ts ← atTerms T
    let q ← axQ 1 fl e F (.add R T)
    pure ⟨q, F, Rl, Ts⟩
  else none

theorem axCertK_holds {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (k : ℕ) (fl : List Bool) (e F R : UE) (Ls : List (ℚ × UE)) (T : UE) (A : Anti)
    (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axCertK k fl e F R Ls T = some A) : A.Holds x ρ (UE.val x ρ e) := by
  unfold axCertK at h
  split_ifs at h with hn
  simp only [Bool.and_eq_true, List.all_eq_true] at hn
  obtain ⟨⟨hRn, hTn⟩, hLn⟩ := hn
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨L, hL, Rl, hRl, Ts, hTs, q, hq, rfl⟩ := h
  have h1 := axQ_eq x ρ k fl e F _ q hR hx hfl hq
  have h2 := ldLogs_val x ρ hR hx R Rl (nodesIn_spec hRn) hRl
  have h3 := atTerms_val x ρ hR hx T Ts (nodesIn_spec hTn) hTs
  have h4 := RTX.lgUE_val x ρ e hR hx Ls L (fun p hp ↦ nodesIn_spec (hLn p hp)) hL
  unfold Anti.Holds
  simp only [UE.val] at h1
  rw [h1, h2, h3, h4]
  simp only [lsum, tsum, List.map_append, List.sum_append]
  ring

theorem axCertF_holds {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (fl : List Bool) (e F R T : UE) (A : Anti) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axCertF fl e F R T = some A) : A.Holds x ρ (UE.val x ρ e) := by
  unfold axCertF at h
  split_ifs at h with hn
  simp only [Bool.and_eq_true] at hn
  obtain ⟨hRn, hTn⟩ := hn
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨Rl, hRl, Ts, hTs, q, hq, rfl⟩ := h
  have h1 := axQ_eq x ρ 1 fl e F _ q hR hx hfl hq
  have h2 := ldLogs_val x ρ hR hx R Rl (nodesIn_spec hRn) hRl
  have h3 := atTerms_val x ρ hR hx T Ts (nodesIn_spec hTn) hTs
  unfold Anti.Holds
  simp only [UE.val] at h1
  rw [h1, h2, h3]
  simp only [lsum, tsum]
  ring

/-! ### On the proposals of the routes -/

/-- **The antiderivative of `axDecide`**: the first proposal of `AXS.cands` with a
certificate. -/
def axAnti0 (e : UE) : Option Anti :=
  (AXS.cands e).findSome? fun p ↦ axCertF (fList e 2) e p.1 p.2.1 p.2.2

/-- **The antiderivative of `axDQ`**: the first proposal of `AXQ.candsQ` with a certificate. -/
def axAntiQ (e : UE) : Option Anti :=
  (AXQ.candsQ e).findSome? fun p ↦ axCertK 2 (fList e 2) e p.1 p.2.1 p.2.2.1 p.2.2.2

theorem axAnti0_ok : AOK axAnti0 := by
  intro e A h E _ _ _ x ρ hx hR
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  exact axCertF_holds x ρ _ e _ _ _ A hR hx (fList_ok x ρ e hR hx 2) hp

theorem axAntiQ_ok : AOK axAntiQ := by
  intro e A h E _ _ _ x ρ hx hR
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  exact axCertK_holds x ρ 2 _ e _ _ _ _ A hR hx (fList_ok x ρ e hR hx 2) hp

/-- **The exact route of a222** as a source of antiderivatives: the first of the first eight
proposals of `EP222.cands` with a certificate `NZ222.epCert`. -/
def epAnti (e : UE) : Option Anti :=
  ((EP222.cands e).take 8).findSome? fun c ↦
    (NZ222.epCert c e).map fun r ↦ ⟨r.1, r.2.1, r.2.2, []⟩

theorem epAnti_ok : AOK epAnti := by
  intro e A h E _ _ _ x ρ hx hR
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨⟨q, F, Ls⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp hc
  have := NZ222.epCert_anti c e q F Ls hr x ρ hx hR
  unfold Anti.Holds
  simpa using this

/-! ### Polynomials in a root of `x` times the exponential monomials of the terms -/

/-- `∑ (aⱼ + bⱼ i) Bⱼ` with `e ≡ (∑ …)′` at random points modulo the prime of `AXS`
(untrusted): a coefficient is read as a rational number, or as one times the constant `i`
(a node, a number modulo the prime) when `i` is given. -/
def candLin (cs : List UE) (i : Option UE) (e : UE) : Option UE :=
  let A := UE.x :: e.nodes
  let n := cs.length
  if n = 0 ∨ 120 < n then none else
  let pts := AXS.points A (n + 6) (8 * n + 80)
  let rows : List (List ℕ) := pts.filterMap fun p ↦ do
    let cF ← cs.mapM fun F ↦ (AXS.evD A p F).map (·.2)
    let (v, _) ← AXS.evD A p e
    pure (cF ++ [v])
  if rows.length < n + 2 then none else
  let iv : Option ℕ := i.bind fun i ↦ (pts.head?).bind fun p ↦ (AXS.evD A p i).map (·.1)
  (AXS.solveM n rows).bind fun sol ↦
    ((cs.zip sol).mapM fun (p : UE × ℕ) ↦
      let h : ℚ → ℕ := fun q ↦ q.num.natAbs + q.den
      let r1 := AXS.ratRec p.2
      let r2 : Option ℚ := match iv with
        | some v => if v % AXS.ell = 0 then none else AXS.ratRec (p.2 * AXS.invM v % AXS.ell)
        | none => none
      match r1, r2, i with
      | some q, some q', some i =>
        if h q ≤ h q' then some (mkMul (.cst q) p.1) else some (mkMul (.cst q') (mkMul i p.1))
      | some q, _, _ => some (mkMul (.cst q) p.1)
      | none, some q', some i => some (mkMul (.cst q') (mkMul i p.1))
        | _, _, _ => none).map fun (ts : List UE) ↦ ts.foldr mkAdd (.cst 0)

/-- **The proposal for sines, cosines and exponentials of a root of `x`** (untrusted): a
combination of `yʲ M`, `y` a root of `x` among the nodes, `j ≤ 7`, `M` the products of `T`,
`1/T` or `1` for the exponential nodes `T` (at most two), with coefficients in `ℚ` or
`ℚ i`, `i = √−1` when it is a node. -/
def rxCands (e : UE) : Option UE :=
  let ns := e.nodes.eraseDups
  match ns.find? (fun n ↦ match n with | .root _ .x => true | _ => false) with
  | none => none
  | some y =>
    let i := ns.find? fun n ↦ decide (n = .root 2 (.cst (-1)))
    let es := ns.filter fun n ↦ match n with | .exp _ => true | _ => false
    if es.isEmpty ∨ 2 < es.length then none else
    let ms : List UE := es.foldl (fun (acc : List UE) (T : UE) ↦
      acc.flatMap fun M ↦ [M, .mul M T, .mul M (.inv T)]) [UE.cst 1]
    let cs : List UE := (List.range 8).flatMap fun j ↦ ms.map fun M ↦
      tidy (UE.mul (pw y j) M)
    candLin cs i e

/-- **The antiderivative of `rxCands`**, checked by `axQ` (two levels of elimination). -/
def rxAnti (e : UE) : Option Anti :=
  (rxCands e).bind fun F ↦ (axQ 2 (fList e 2) e F (.cst 0)).map fun q ↦ ⟨q, F, [], []⟩

theorem rxAnti_ok : AOK rxAnti := by
  intro e A h E _ _ _ x ρ hx hR
  obtain ⟨F, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := axQ_eq x ρ 2 (fList e 2) e F _ q hR hx (fList_ok x ρ e hR hx 2) hq
  unfold Anti.Holds
  simp only [UE.val, Rat.cast_zero, add_zero] at h1
  simpa using h1

/-! ### Transport through a replacement -/

section Repl

variable {E : Type} [Field E] [CharZero E] [Differential E]

/-- **A node replaced by a term of the same value** (`repl_core` over the field itself as its
own base, where `Gen` holds trivially): the new expression is realized by the values read
through the inverse replacement, with the same value. -/
theorem repl_real (r t e' e : UE) (hok : replOK r t e' e = true)
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hrt : UE.val x ρ t = UE.val x ρ r) :
    Realizes x (fun n ↦ UE.val x ρ (repl t r n)) e' ∧
      UE.val x (fun n ↦ UE.val x ρ (repl t r n)) e' = UE.val x ρ e := by
  have : DifferentialAlgebra E E := ⟨fun _ ↦ rfl⟩
  have hG : Gen E x ρ e := fun z ↦ by
    have : adjoin E (insert x (ρ '' {s | s ∈ e.nodes})) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have := (adjoin E (insert x (ρ '' {s | s ∈ e.nodes}))).algebraMap_mem w
      simpa using this
    rw [this]
    trivial
  obtain ⟨h1, -, h3⟩ := repl_core (Kc := E) r t e' e hok x ρ hR hG hrt
  exact ⟨h1, h3⟩

/-- **The identity read back**: an antiderivative of `e'` in the values read through the
inverse replacement is, with `t` replaced back by `r`, an antiderivative in the values `ρ`. -/
theorem holds_repl (r t e' e : UE) (hok : replOK r t e' e = true)
    (x : E) (ρ : UE → E) (hrt : UE.val x ρ t = UE.val x ρ r) (v : E) (A : Anti)
    (h : A.Holds x (fun n ↦ UE.val x ρ (repl t r n)) v) : (A.map (repl t r)).Holds x ρ v := by
  simp only [replOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hok
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, htn⟩, -⟩ := hok
  have h1 : UE.val x (fun n ↦ UE.val x ρ (repl t r n)) t = UE.val x ρ r := by
    rw [← hrt]
    refine val_congr x _ ρ t fun n hn ↦ ?_
    show UE.val x ρ (repl t r n) = ρ n
    rw [(htn n hn).2]
    exact val_of_node x ρ t n hn
  have hB := val_repl x ρ r t h1
  unfold Anti.Holds at h ⊢
  rw [h]
  simp only [Anti.map, List.map_map, hB]
  rfl

/-- A condition `⟦l⟧ = ⟦r⟧` on the values of the nodes (the sign of a root, a real branch). -/
abbrev Cond := UE × UE

/-- The condition holds for the values at `x`, `ρ`. -/
def Cond.Holds (x : E) (ρ : UE → E) (c : Cond) : Prop := UE.val x ρ c.1 = UE.val x ρ c.2

/-- **Antiderivatives by cases**: each with the conditions under which it is one. -/
abbrev CAnti := List (List Cond × Anti)

/-- Each antiderivative holds where its conditions hold. -/
def CAnti.Holds (x : E) (ρ : UE → E) (v : E) (C : CAnti) : Prop :=
  ∀ p ∈ C, (∀ c ∈ p.1, Cond.Holds x ρ c) → p.2.Holds x ρ v

/-- A correct source of antiderivatives by cases. -/
def COK (D : UE → Option CAnti) : Prop :=
  ∀ (e : UE) (C : CAnti), D e = some C → ∀ {E : Type} [Field E] [CharZero E] [Differential E]
    (x : E) (ρ : UE → E), x′ = 1 → Realizes x ρ e → CAnti.Holds x ρ (UE.val x ρ e) C

/-- An antiderivative without conditions, its expressions tidied (`tidy_val`). -/
def lift (D : UE → Option Anti) (e : UE) : Option CAnti := (D e).map fun A ↦ [([], A.map tidy)]

lemma lift_ok {D : UE → Option Anti} (hD : AOK D) : COK (lift D) := by
  intro e C h E _ _ _ x ρ hx hR
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp h
  intro p hp _
  obtain rfl := List.mem_singleton.mp hp
  exact Anti.holds_map x ρ tidy (tidy_val x ρ) _ A (hD e A hA x ρ hx hR)

lemma COK.orElse {D₁ D₂ : UE → Option CAnti} (h₁ : COK D₁) (h₂ : COK D₂) :
    COK (fun e ↦ (D₁ e).orElse fun _ ↦ D₂ e) := by
  intro e A h E _ _ _ x ρ hx hR
  have h : ((D₁ e).orElse fun _ ↦ D₂ e) = some A := h
  rcases h1 : D₁ e with _ | A'
  · rw [h1] at h
    exact h₂ e A h x ρ hx hR
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    exact h₁ e _ h1 x ρ hx hR

/-- **`D` after the node `r` is replaced by the term `t`**: the antiderivatives read back
(`t` replaced by `r`), each under the further condition `⟦r⟧ = ⟦t⟧`. -/
def replC (D : UE → Option CAnti) (r t : UE) (e : UE) : Option CAnti :=
  if replOK r t (repl r t e) e then
    (D (repl r t e)).map fun C ↦ C.map fun p ↦
      ((r, t) :: p.1.map fun c ↦ (repl t r c.1, repl t r c.2), p.2.map (repl t r))
  else none

/-- **`replC` is correct**, with no hypothesis: the condition `⟦r⟧ = ⟦t⟧` is among those of
each antiderivative. -/
theorem replC_ok {D : UE → Option CAnti} (hD : COK D) (r t : UE) : COK (replC D r t) := by
  intro e C h E _ _ _ x ρ hx hR
  unfold replC at h
  split_ifs at h with hok
  obtain ⟨C', hC', rfl⟩ := Option.map_eq_some_iff.mp h
  intro p hp hc
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
  have hrt : UE.val x ρ t = UE.val x ρ r := (hc (r, t) List.mem_cons_self).symm
  obtain ⟨hR', hval⟩ := repl_real _ _ _ e hok x ρ hR hrt
  have key := hD _ C' hC' x _ hx hR' p' hp'
  rw [hval] at key
  have hok' := hok
  simp only [replOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hok'
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, htn⟩, -⟩ := hok'
  have h1 : UE.val x (fun n ↦ UE.val x ρ (repl t r n)) t = UE.val x ρ r := by
    rw [← hrt]
    refine val_congr x _ ρ t fun n hn ↦ ?_
    show UE.val x ρ (repl t r n) = ρ n
    rw [(htn n hn).2]
    exact val_of_node x ρ t n hn
  have hB := val_repl x ρ r t h1
  refine holds_repl _ _ _ e hok x ρ hrt _ p'.2 (key fun c hc' ↦ ?_)
  have := hc (repl t r c.1, repl t r c.2)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc', rfl⟩))
  unfold Cond.Holds at this ⊢
  rw [hB, hB]
  exact this

/-- The first pair of square roots of proportional radicands (`sqFactor?`), as in
`sgnQDecide`. -/
def pairOf (e : UE) : Option (UE × UE × ℚ) :=
  let ns := e.nodes.eraseDups
  ns.findSome? fun r ↦ ns.findSome? fun y ↦
    if r ≠ y then (sqFactor? r y).map fun q ↦ (r, y, q) else none

/-- **`D` for the two signs of `r = ± q y`** (the first pair of `pairOf`): the antiderivatives
of both, each under its condition. -/
def sgnC (D : UE → Option CAnti) (e : UE) : Option CAnti :=
  (pairOf e).bind fun ryq ↦
    (replC D ryq.1 (.mul (.cst ryq.2.2) ryq.2.1) e).bind fun C₁ ↦
      (replC D ryq.1 (.mul (.cst (-ryq.2.2)) ryq.2.1) e).map fun C₂ ↦ C₁ ++ C₂

theorem sgnC_ok {D : UE → Option CAnti} (hD : COK D) : COK (sgnC D) := by
  intro e C h E _ _ _ x ρ hx hR
  unfold sgnC at h
  obtain ⟨ryq, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨C₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨C₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
  intro p hp hc
  rcases List.mem_append.mp hp with hp | hp
  · exact replC_ok hD _ _ e C₁ h₁ x ρ hx hR p hp hc
  · exact replC_ok hD _ _ e C₂ h₂ x ρ hx hR p hp hc

/-- **`D` on the real branch of one root** (the plan of `brFind`): under the condition
`root(n, a) = σ r root(n, s)`, which is `RealBranch`. -/
def brC (D : UE → Option CAnti) (e : UE) : Option CAnti :=
  (brFind e).bind fun pl ↦ replC D (.root pl.n pl.a) pl.term e

theorem brC_ok {D : UE → Option CAnti} (hD : COK D) : COK (brC D) := by
  intro e C h E _ _ _ x ρ hx hR
  unfold brC at h
  obtain ⟨pl, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact replC_ok hD _ _ e C h x ρ hx hR

/-- The condition of `brC` is `RealBranch`. -/
lemma realBranch_cond (x : E) (ρ : UE → E) (pl : BRPlan) :
    RealBranch x ρ pl ↔ Cond.Holds x ρ (.root pl.n pl.a, pl.term) := Iff.rfl

/-- **The sources of this file, in turn**: the certificate of `axCheckF` on the proposals of
`AXS.cands`, of `axCheckK` on those of `AXQ.candsQ`, of a222's exact route. -/
def base (e : UE) : Option CAnti :=
  (lift axAnti0 e).orElse fun _ ↦ (lift axAntiQ e).orElse fun _ ↦ lift epAnti e

theorem base_ok : COK base :=
  (lift_ok axAnti0_ok).orElse ((lift_ok axAntiQ_ok).orElse (lift_ok epAnti_ok))

/-- **The antiderivative for a root of `x` under sines, cosines and exponentials** (read
through `exp(i a)`): a222's certificate, then the proposal `rxCands`, then `axAnti0`. -/
def antiR (e : UE) : Option CAnti :=
  (lift epAnti e).orElse fun _ ↦ (lift rxAnti e).orElse fun _ ↦ lift axAnti0 e

theorem antiR_ok : COK antiR :=
  (lift_ok epAnti_ok).orElse ((lift_ok rxAnti_ok).orElse (lift_ok axAnti0_ok))

/-- `D`, else `D` for the two signs of a pair of proportional square roots. -/
def withSgn (D : UE → Option CAnti) (e : UE) : Option CAnti := (D e).orElse fun _ ↦ sgnC D e

/-- `D`, else `D` on the real branch of one root. -/
def withBr (D : UE → Option CAnti) (e : UE) : Option CAnti := (D e).orElse fun _ ↦ brC D e

lemma withSgn_ok {D : UE → Option CAnti} (hD : COK D) : COK (withSgn D) := hD.orElse (sgnC_ok hD)

lemma withBr_ok {D : UE → Option CAnti} (hD : COK D) : COK (withBr D) := hD.orElse (brC_ok hD)

/-- **The antiderivative of `axS`, `axB`, `axB2`**: the certificate of `axCheckF`, for the signs
of one or two pairs of proportional square roots, on the real branch of one or two roots. -/
def antiS : UE → Option CAnti := withBr (withBr (withSgn (withSgn (lift axAnti0))))

theorem antiS_ok : COK antiS :=
  withBr_ok (withBr_ok (withSgn_ok (withSgn_ok (lift_ok axAnti0_ok))))

/-- **The antiderivative of `axDQ`, `axQ1`, `axQ2`**: the certificate of `axCheckK`, on the
real branch of one or two roots. -/
def antiQ : UE → Option CAnti := withBr (withBr (lift axAntiQ))

theorem antiQ_ok : COK antiQ := withBr_ok (withBr_ok (lift_ok axAntiQ_ok))

/-- **A source for the expressions read in `u = sin θ`, `cos θ`, `tan θ`**: a222's certificate,
then those of `axCheckF`, `axCheckK`, with the expressions tidied. -/
def subSrc (e : UE) : Option Anti :=
  ((epAnti e).orElse fun _ ↦ (axAnti0 e).orElse fun _ ↦ axAntiQ e).map fun A ↦ A.map tidy

theorem subSrc_ok : AOK subSrc := by
  intro e A h E _ _ _ x ρ hx hR
  obtain ⟨A', hA', rfl⟩ := Option.map_eq_some_iff.mp h
  exact Anti.holds_map x ρ tidy (tidy_val x ρ) _ A'
    ((epAnti_ok.orElse (axAnti0_ok.orElse axAntiQ_ok)) e A' hA' x ρ hx hR)

/-- **The antiderivative of the arcsine routes**: `base`, for the signs of one or two pairs of
proportional square roots, on the real branch of one or two roots. -/
def antiAll : UE → Option CAnti := withBr (withBr (withSgn (withSgn base)))

/-- **`antiAll` is correct**: in every differential field of characteristic zero with
`x′ = 1` and values realizing the nodes of `e`, each antiderivative `(conds, A)` returned
satisfies `⟦e⟧ = (q F)′ + ∑ c D′/D + ∑ k B′/(B² + c)` whenever its conditions `⟦l⟧ = ⟦r⟧`
hold. -/
theorem antiAll_ok : COK antiAll := withBr_ok (withBr_ok (withSgn_ok (withSgn_ok base_ok)))

end Repl

end AN270

end Uni

#print axioms Uni.AN270.axAnti0_ok
#print axioms Uni.AN270.axAntiQ_ok
#print axioms Uni.AN270.epAnti_ok
#print axioms Uni.AN270.antiAll_ok
#print axioms Uni.AN270.replC_ok
#print axioms Uni.AN270.antiS_ok
#print axioms Uni.AN270.antiQ_ok
#print axioms Uni.AN270.subSrc_ok
#print axioms Uni.AN270.antiR_ok
