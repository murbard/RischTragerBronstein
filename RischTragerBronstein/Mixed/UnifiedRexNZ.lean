import RischTragerBronstein.Mixed.UnifiedRadExact

/-!
# Exact derivatives with a radical of a transcendental radicand

`rexCheck` (`UnifiedRadExact.lean`) needs the radicand `p` of the radical `y = root(p/M, n)` to be
known nonzero: a polynomial in `x` alone, or `A T + B` with `T = exp a` and `a`, `A`, `B`
polynomials in `x` (`nzLin`). The radicands `x^x − x = exp(x log x) − x` and
`x + x^(eˣ) = x + exp(eˣ log x)` are neither.

**The nonzero test by elimination** (`nzRec`): if `P = 0` then `P′ = 0`, so `K P′ + L P = 0`
for all `K`, `L`. Hence `P ≠ 0` as soon as the numerator of the normal form of `K P′ + L P` is
known nonzero, recursively (`nzRec_ne`), down to the tests `exNZ` (a polynomial in `x` alone) and
`nzLin`. Nothing about `K`, `L` is needed for this; they are proposals (untrusted, `RN.elimKL`):
`K` the leading coefficient of `P` in an atom `θ = exp a` (`θ′ = a′ θ`), `θ = root(b, m)`
(`θ′ = b′/(m b) θ`), `θ = log b` or `atan b` (`θ′ ∈` the other atoms), `L = −(K′ + d c K)` (`d`
the degree, `θ′ = c θ`) or `L = −K′`, so that `θ` disappears from the leading term.
For `exp(x log x) − x`: `x log x + x − 1`, then `x + 1`.

`rexCheckN`, `rexDecideN`: `rexCheck`, `rexDecide` with this test, and the other radicals of
monomials (`√x`) as factors of the candidates (`√(x^x − x)/√x`). Elementary only
(`rexDecideN_spec`); in the function semantics after `normDep` (`rexDecideND_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace RN

/-- `uᵏ`. -/
def powUE (u : UE) : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul (powUE u k) u

/-- A monomial over the atoms `A`. -/
def monoUE : List UE → List ℕ → UE
  | _, [] => .cst 1
  | A, k :: m => .mul (powUE (A.headD (.cst 0)) k) (monoUE A.tail m)

/-- A polynomial over the atoms `A`. -/
def polUE (A : List UE) : LD.Pol → UE
  | [] => .cst 0
  | t :: P => .add (.mul (.cst t.2) (monoUE A t.1)) (polUE A P)

/-- The degree in the atom `i`. -/
def degA (i : ℕ) (P : LD.Pol) : ℕ := (P.map fun t ↦ t.1.getD i 0).foldr max 0

/-- The coefficient of the highest power of the atom `i`. -/
def lcA (i : ℕ) (P : LD.Pol) : LD.Pol :=
  (P.filter fun t ↦ t.1.getD i 0 = degA i P).map fun t ↦ (t.1.set i 0, t.2)

/-- **The proposals** `(K, L)` (untrusted): `θ` removed from the leading term of `K P′ + L P`. -/
def elimKL (e : UE) (P : LD.Pol) : List (UE × UE) :=
  (List.range (e.nodes.length + 1)).filterMap fun i ↦
    if i = 0 ∨ degA i P = 0 then none else
    match dUE (polUE (UE.x :: e.nodes) (lcA i P)) with
    | none => none
    | some dK =>
      let K := polUE (UE.x :: e.nodes) (lcA i P)
      let n : ℚ := (degA i P : ℚ)
      match (UE.x :: e.nodes).getD i (.cst 0) with
      | .exp a => (dUE a).map fun da ↦ (K, .neg (.add dK (.mul (.cst n) (.mul da K))))
      | .root m b => (dUE b).map fun db ↦
          (K, .neg (.add dK (.mul (.cst n) (.mul (.mul db (.inv (.mul (.cst m) b))) K))))
      | .log _ => some (K, .neg dK)
      | .atan _ => some (K, .neg dK)
      | _ => none

/-- **The eliminants**: the numerators of the normal forms of `K P′ + L P`. -/
def elimQ (e : UE) (P : LD.Pol) : List LD.Pol :=
  match dUE (polUE (UE.x :: e.nodes) P) with
  | none => []
  | some d => (elimKL e P).filterMap fun KL ↦
      (nf0 e (.add (.mul KL.1 d) (.mul KL.2 (polUE (UE.x :: e.nodes) P)))).map (·.1)

section Sem

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma val_powUE (u : UE) : ∀ k, UE.val x ρ (powUE u k) = UE.val x ρ u ^ k
  | 0 => by simp [powUE, UE.val]
  | k + 1 => by simp [powUE, UE.val, val_powUE u k, pow_succ]

lemma val_monoUE [CharZero E] : ∀ (A : List UE) (m : List ℕ),
    UE.val x ρ (monoUE A m) = LD.mev (LD.gA x ρ A) m
  | _, [] => by simp [monoUE, UE.val, LD.mev]
  | A, k :: m => by
    rw [monoUE, UE.val, val_powUE, val_monoUE A.tail m, LD.mev]
    congr 1
    · cases A <;> simp [LD.gA]
    · congr 1
      funext i
      cases A <;> simp [LD.gA]

lemma val_polUE [CharZero E] (A : List UE) : ∀ P : LD.Pol,
    UE.val x ρ (polUE A P) = LD.pev (LD.gA x ρ A) P
  | [] => by simp [polUE, UE.val, LD.pev_nil]
  | t :: P => by rw [polUE, UE.val, UE.val, UE.val, val_monoUE, val_polUE A P, LD.pev_cons]

end Sem

lemma nodes_powUE (u : UE) : ∀ k, ∀ r ∈ (powUE u k).nodes, r ∈ u.nodes
  | 0 => by simp [powUE, UE.nodes]
  | k + 1 => by
    intro r hr
    simp only [powUE, UE.nodes, List.mem_append] at hr
    rcases hr with hr | hr
    · exact nodes_powUE u k r hr
    · exact hr

lemma nodes_monoUE : ∀ (A : List UE) (m : List ℕ), ∀ r ∈ (monoUE A m).nodes,
    ∃ u ∈ A, r ∈ u.nodes
  | _, [], r, hr => by simp [monoUE, UE.nodes] at hr
  | A, k :: m, r, hr => by
    simp only [monoUE, UE.nodes, List.mem_append] at hr
    rcases hr with hr | hr
    · have h1 := nodes_powUE _ k r hr
      cases A with
      | nil => simp [UE.nodes] at h1
      | cons a A => exact ⟨a, List.mem_cons_self, h1⟩
    · obtain ⟨u, hu, hr⟩ := nodes_monoUE A.tail m r hr
      exact ⟨u, List.mem_of_mem_tail hu, hr⟩

lemma nodes_polUE (A : List UE) : ∀ (P : LD.Pol), ∀ r ∈ (polUE A P).nodes, ∃ u ∈ A, r ∈ u.nodes
  | [], r, hr => by simp [polUE, UE.nodes] at hr
  | t :: P, r, hr => by
    simp only [polUE, UE.nodes, List.nil_append, List.mem_append] at hr
    rcases hr with hr | hr
    · exact nodes_monoUE A t.1 r hr
    · exact nodes_polUE A P r hr

lemma nodes_polUE_e (e : UE) (P : LD.Pol) :
    ∀ r ∈ (polUE (UE.x :: e.nodes) P).nodes, r ∈ e.nodes := by
  intro r hr
  obtain ⟨u, hu, hr⟩ := nodes_polUE _ P r hr
  rcases List.mem_cons.mp hu with rfl | hu
  · simp [UE.nodes] at hr
  · exact nodes_sub e u hu r hr

/-- **An eliminant vanishes with `P`.** -/
lemma elimQ_zero {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (P Q : LD.Pol) (hQ : Q ∈ elimQ e P)
    (h0 : LD.pev (LD.gA x ρ (.x :: e.nodes)) P = 0) :
    LD.pev (LD.gA x ρ (.x :: e.nodes)) Q = 0 := by
  unfold elimQ at hQ
  split at hQ
  · simp at hQ
  · next d hd =>
    obtain ⟨KL, -, hKL⟩ := List.mem_filterMap.mp hQ
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hKL
    obtain ⟨hn, hq, hv⟩ := EX.nf3_val x ρ _ _ _ _ (ex_hf x ρ hR hx) (ex_hrl x ρ hR hx)
      (exNZ_ne x ρ hR hx) _ r hr
    have hdv := dUE_val x ρ hR hx _ d (nodes_polUE_e e P) hd
    rw [val_polUE, h0, map_zero] at hdv
    simp only [UE.val, hdv, val_polUE, h0, mul_zero, add_zero] at hv
    have hm := LD.mev_ne_zero _ _ _ (ex_hf x ρ hR hx) hn
    rcases mul_eq_zero.mp hv.symm with h | h
    · exact h
    · exact absurd h (inv_ne_zero (mul_ne_zero hm hq))

end RN

/-- **The nonzero test by elimination**, with `k` levels: `exNZ`, `nzLin`, or an eliminant
`K P′ + L P` known nonzero. -/
def nzRec (e : UE) : ℕ → LD.Pol → Bool
  | 0, P => exNZ e P || nzLin e P
  | k + 1, P => exNZ e P || nzLin e P || (RN.elimQ e P).any (nzRec e k)

/-- **`nzRec` is correct.** -/
theorem nzRec_ne {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e : UE) (hR : Realizes x ρ e) (hx : x′ = 1) :
    ∀ (k : ℕ) (P : LD.Pol), nzRec e k P = true → LD.pev (LD.gA x ρ (.x :: e.nodes)) P ≠ 0
  | 0, P, h => by
    simp only [nzRec, Bool.or_eq_true] at h
    rcases h with h | h
    · exact exNZ_ne x ρ hR hx P h
    · exact nzLin_ne x ρ e hR hx P h
  | k + 1, P, h => by
    simp only [nzRec, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with (h | h) | ⟨Q, hQ, hk⟩
    · exact exNZ_ne x ρ hR hx P h
    · exact nzLin_ne x ρ e hR hx P h
    · intro h0
      exact nzRec_ne x ρ e hR hx k Q hk (RN.elimQ_zero x ρ e hR hx P Q hQ h0)

/-- The levels of elimination used. -/
def nzDepth : ℕ := 4

/-! ### The check -/

/-- **The check** (`rexCheck` with the test `nzRec`): `y = root(a, n)` a node of `e`,
`a = p/M` (`p` known nonzero by `nzRec`, `M` a monomial in nonzero atoms), `F`, `R` with nodes
among those of `e`, `R` a sum of terms of `ldDecide`, and `e − R ≡ q F′` modulo `yⁿ M = p`, `y`
inverted as a nonzero atom. -/
def rexCheckN (e F R : UE) (n : ℕ) (a : UE) : Bool :=
  match LD.aIdx (.root n a) (.x :: e.nodes), nf0 e a with
  | some iy, some (pP, M, Q) =>
    decide (0 < n) && decide (UE.root n a ∈ e.nodes) && decide (Q = EX.pone) &&
      nzRec e nzDepth pP && F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
      R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && LD.ldSum (.x :: e.nodes) R &&
      match dUE F with
      | none => false
      | some d =>
        match EX.nf3 (.x :: e.nodes) (fun i ↦ LD.nzA (.x :: e.nodes) i || decide (i = iy))
            (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) (nzRec e nzDepth)
            (sInv (.add e (.neg R))),
          EX.nf3 (.x :: e.nodes) (fun i ↦ LD.nzA (.x :: e.nodes) i || decide (i = iy))
            (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) (nzRec e nzDepth)
            (sInv d) with
        | some r, some s =>
          RX.propR (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) iy n pP M r s
        | _, _ => false
  | _, _ => false

theorem rexCheckN_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F R : UE) (n : ℕ) (a : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : rexCheckN e F R n a = true) :
    HasElementaryIntegral (UE.val x ρ e) := by
  unfold rexCheckN at h
  split at h
  · next iy pP M Q hiy hpa =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hn, hmem⟩, rfl⟩, hpnz⟩, hF⟩, hRn⟩, hl⟩, hm⟩ := h
    have hf := ex_hf x ρ hR hx
    have hrl := ex_hrl x ρ hR hx
    have hX := exNZ_ne x ρ hR hx
    set g := LD.gA x ρ (.x :: e.nodes)
    have hgy : g iy = ρ (.root n a) := by
      simp only [g, LD.gA, LD.aIdx_getD _ _ iy hiy, UE.val]
    obtain ⟨hMnz, -, hva⟩ := EX.nf3_val x ρ _ _ _ _ hf hrl hX a _ hpa
    simp only [EX.pev_pone, mul_one] at hva
    have hM : LD.mev g M ≠ 0 := LD.mev_ne_zero _ _ _ hf hMnz
    have hp0 : LD.pev g pP ≠ 0 := nzRec_ne x ρ e hR hx _ pP hpnz
    have hy : g iy ^ n * LD.mev g M = LD.pev g pP := by
      rw [hgy, hR.1 n a hmem, hva]
      exact inv_mul_cancel_right₀ hM _
    have hy0 : g iy ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne', zero_mul] at hy
      exact hp0 hy.symm
    have hf' : ∀ i, (LD.nzA (.x :: e.nodes) i || decide (i = iy)) = true → g i ≠ 0 := by
      intro i hi
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with hi | rfl
      · exact hf i hi
      · exact hy0
    have hX' : ∀ P, nzRec e nzDepth P = true → LD.pev g P ≠ 0 :=
      fun P hP ↦ nzRec_ne x ρ e hR hx _ P hP
    split at hm
    · simp at hm
    · next d hd =>
      split at hm
      · next r s hr hs =>
        obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x ρ _ _ _ _ hf' hrl hX' _ r hr
        obtain ⟨n₂, q₂, v₂⟩ := EX.nf3_val x ρ _ _ _ _ hf' hrl hX' _ s hs
        rw [val_sInv] at v₁ v₂
        obtain ⟨q, hq⟩ := RX.propR_val g _ hrl iy n pP M hy hM r s hm
          (LD.mev_ne_zero _ _ _ hf' n₁) q₁ (LD.mev_ne_zero _ _ _ hf' n₂) q₂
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
  · simp at h

namespace RXN

open EXS RXS

/-- (a151) `RN.elimQ` with the size gate of `nf3B` (the proposals only). -/
def elimQB (e : UE) (P : LD.Pol) : List LD.Pol :=
  if EX.nfBound < P.length * P.length then [] else
  match dUE (RN.polUE (UE.x :: e.nodes) P) with
  | none => []
  | some d => (RN.elimKL e P).filterMap fun KL ↦
      (EX.nf3B EX.nfBound (.x :: e.nodes) (LD.nzA (.x :: e.nodes))
        (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) (exNZ e)
        (.add (.mul KL.1 d) (.mul KL.2 (RN.polUE (UE.x :: e.nodes) P)))).map (·.1)

/-- (a151) `nzRec` with the size gate (the proposals only; the check keeps `nzRec`). -/
def nzRecB (e : UE) : ℕ → LD.Pol → Bool
  | 0, P => exNZ e P || nzLin e P
  | k + 1, P => exNZ e P || nzLin e P || (elimQB e P).any (nzRecB e k)

/-- **The proposals** `(F, R)` for the radical `root(a, n)` (as `RXS.cands`, with `nzRec` and
the other radicals of monomials, and their inverses, as factors). -/
def cands (e : UE) (n : ℕ) (a : UE) : List (UE × UE) :=
  let A := UE.x :: e.nodes
  let f := LD.nzA A
  let rl := LD.relA A f
  match LD.aIdx (.root n a) A, nf0 e a with
  | some iy, some (pP, M, _) =>
    let f' : ℕ → Bool := fun i ↦ f i || decide (i = iy)
    let nfr : UE → Option EX.NF := fun u ↦ EX.nf3B EX.nfBound A f' rl (nzRecB e nzDepth) (sInv u)
    let ts := (terms e).dedup
    let recs := ts.filter (LD.ldTerm A)
    let unrec := ts.filter fun t ↦ !LD.ldTerm A t
    if unrec.isEmpty then [] else
    let ths := e.nodes.filter fun u ↦
      match u with
      | .exp _ | .log _ | .atan _ => true
      | _ => false
    let ys := (List.range n).tail.map fun j ↦ pw (.root n a) j
    -- the other radicals known nonzero (of monomials), and their inverses, as factors
    let ors := (e.nodes.eraseDups.filter fun u ↦
      match u with
      | .root _ _ => decide (u ≠ .root n a) && LD.nzAt u
      | _ => false).flatMap fun u ↦ [u, .inv u]
    let st0 : List UE := ys.flatMap fun yj ↦ yj :: UE.mul .x yj :: ths.map fun u ↦ UE.mul yj u
    let st : List UE := st0 ++ (ors.flatMap fun c ↦ st0.map fun t ↦ UE.mul c t) ++
      ((laNodes e).flatMap fun u ↦ [u, UE.mul .x u])
    let cs : List UE := (st ++ ((laNodes e).map fun u ↦ UE.mul u u) ++
      (unrec.flatMap fun t ↦ [core t, UE.mul .x (core t)])).dedup.take 48
    let cc : List (UE × EX.NF) := cs.filterMap fun F ↦
      (dUE F).bind fun d ↦ (nfr d).map fun r ↦ (F, r)
    let rc : List (UE × EX.NF) := recs.filterMap fun t ↦ (nfr t).map fun r ↦ (t, r)
    if 56 < cc.length + rc.length then [] else
    match nfr e with
    | none => []
    | some tgt =>
      match sysRowsRB EX.rowBound rl iy n pP M ((cc ++ rc).map (·.2)) tgt with
      | none => []
      | some rows =>
      match solveLin (cc.length + rc.length) rows with
      | none => []
      | some sol =>
        [(sumC (cc.map (·.1)) (sol.take cc.length), sumC (rc.map (·.1)) (sol.drop cc.length))]
  | _, _ => []

end RXN

/-- **Exact derivatives with a radical whose radicand is known nonzero by elimination, plus
terms of `ldDecide`: elementary.** The radicals of `e` in turn. -/
def rexDecideN (e : UE) : Option Bool :=
  if e.nodes.eraseDups.any (fun nd ↦
      match nd with
      | .root n a => (RXN.cands e n a).any fun p ↦ rexCheckN e p.1 p.2 n a
      | _ => false) then some true else none

theorem rexDecideN_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : rexDecideN e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rexDecideN at h
  split_ifs at h with ht
  obtain rfl := Option.some.inj h
  obtain ⟨nd, -, hnd⟩ := List.any_eq_true.mp ht
  cases nd with
  | root n a =>
    obtain ⟨p, _, hp⟩ := List.any_eq_true.mp hnd
    exact ⟨fun _ ↦ rexCheckN_hei x ρ e p.1 p.2 n a hR hx hp, fun _ ↦ rfl⟩
  | _ => simp at hnd

/-- **`rexDecideN` after the normalization of dependent nodes** (`normDep`). -/
def rexDecideND (e : UE) : Option Bool :=
  if depOK e then rexDecideN (normDep e) else none

/-- **Every answer of `rexDecideND` is the decision in the function semantics** (`RealizesF`). -/
theorem rexDecideND_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
    [CharZero E] (e : UE) (ans : Bool) (h : rexDecideND e = some ans) (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rexDecideND at h
  split_ifs at h with hd
  obtain ⟨ρ', hR', -, hv'⟩ := normDep_spec e hd x ρ hRF hG
  rw [← hv']
  exact rexDecideN_spec _ ans h x ρ' hx hR'

/-- **When to try `rexDecideN` early** (the tool's order, no part of the theorem): a radical
whose radicand has an exponential, a logarithm or an arctangent. -/
def rexEarlyN (e : UE) : Bool :=
  e.nodes.eraseDups.any fun u ↦
    match u with
    | .root _ a => a.nodes.any fun v ↦
        match v with
        | .exp _ | .log _ | .atan _ => true
        | _ => false
    | _ => false

end Uni
