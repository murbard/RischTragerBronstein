import RischTragerBronstein.Mixed.UnifiedRadNormG
import RischTragerBronstein.Mixed.UnifiedTrigSub
import RischTragerBronstein.Mixed.UnifiedTrig

/-!
# Sines and cosines with radicals: exact derivatives, elementary answers only

`x cos x/(2√(sin x + 1)) + √(sin x + 1)` (the derivative of `x √(sin x + 1)`),
`(x + (x + 1)(cos x + 1)/3 + sin x)/∛(x + sin x)²`, `x tan(x)^(3/2)/2 + x/(2√(tan x)) + √(tan x)`:
read in `u = tan(x/2)` (`hDecideG`), through `t = exp(i b)` (`runTrigG`), or after `u = b` for a
linear argument `b` (`subT`), they are unified expressions with radicals of rational functions of
the nodes. None of the deciders sees them.

* **The check with a compact context** (`ckC`, `ckC_hei`): `AX.axCheckF` with the normal forms
  taken over the atoms of a context `c` instead of the integrand `g` itself: `g − R − T ≡ q F′`,
  `R` a sum of terms of `ldDecide`, `T` of arctangent terms. With `c = RNG.ctx g` (every node of
  `g` once), the atom lists have no repetitions, and the normal forms, the reductions by the
  radicals and the atoms known nonzero (`AX.fList`, and the roots whose radicand is known nonzero
  with two levels of elimination, `fl2`) are computed over a few atoms.
* **The radicals normalized** (`RNG.rnIter`): `root(n, P/(M Q)) = root(n, P H)/G` with
  `Gⁿ = M Q H` checked exactly, so that the relation `yⁿ = p` of the new radical has a
  polynomial `p` and reduces the normal forms.
* **The proposals** (untrusted, `rxCands`): `F` a combination of monomials of degree `≤ 2` in `x`
  and the exponentials, logarithms, arctangents, times `1`, `yʲ` (`0 < j < n`) or `1/y` for the
  radicals `y = root(n, a)`, times `1` or a constant radical (`i`); and of `u t/u′` for the terms
  `t` and the non-radical atoms `u` (integration by parts); `R`, `T` as in `AX.AXS.cands`. The
  coefficients are found modulo a prime (`AX.AXS`, the rows at points of both signs of `i`), on
  the expression before the normalization; the proposals are carried through the replacements
  of the normalization (`mapTr`) and checked after it.
* `rxDecide` (`rxDecide_ok`: correct in the shape of `uDecideS_spec`); `trxU` (`trxU_spec`, through
  `exp(i b)`), `trxH` (`trxH_spec`, `u = tan(x/2)`), `trxS` (`trxS_spec`, `u = b` then
  `u = tan(w/2)`). Elementary answers only.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace TRX

open UE LD AX RX

/-! ### More atoms known nonzero -/

/-- **A root known nonzero** by two levels of elimination: the numerator of its radicand is known
nonzero by `nzT … 2` (`x² + sin² x − sin x` read in `u = tan(x/2)` has degree two in
`atan u`). -/
def rootNZ2 (c : UE) (fl : List Bool) (u : UE) : Bool :=
  match u with
  | .root n a => decide (0 < n) &&
      match nf4 (UE.x :: c.nodes) (fun j ↦ fl.getD j false) (clE c)
          (nzT c (fun j ↦ fl.getD j false) 1) (smE c (fun j ↦ fl.getD j false)) a with
      | some r => nzT c (fun j ↦ fl.getD j false) 2 r.1
      | none => false
  | _ => false

/-- The atoms known nonzero: `fList` and `rootNZ2`. -/
def fl2 (c : UE) : List Bool :=
  (List.range (c.nodes.length + 1)).map fun i ↦
    (fList c 2).getD i false || rootNZ2 c (fList c 2) ((UE.x :: c.nodes).getD i (.cst 0))

lemma fl2_ok {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (c : UE)
    (hR : Realizes x ρ c) (hx : x′ = 1) :
    ∀ i, (fl2 c).getD i false = true → gA x ρ (UE.x :: c.nodes) i ≠ 0 := by
  intro i h
  have hf := fList_ok x ρ c hR hx 2
  simp only [fl2] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h
  by_cases hi : i < c.nodes.length + 1
  · rw [List.getElem?_range hi] at h
    simp only [Option.map_some, Option.getD_some, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hf i h
    · show UE.val x ρ ((UE.x :: c.nodes).getD i (.cst 0)) ≠ 0
      generalize hu : (UE.x :: c.nodes).getD i (.cst 0) = u at h
      have hmem : u = .cst 0 ∨ u ∈ UE.x :: c.nodes := hu ▸ ex_memA c i
      cases u with
      | root n a =>
        have hu' : UE.root n a ∈ c.nodes := by
          rcases hmem with h0 | h0
          · cases h0
          · rcases List.mem_cons.mp h0 with h1 | h1
            · cases h1
            · exact h1
        simp only [rootNZ2, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hn, h⟩ := h
        split at h
        · next r hr =>
          have hcl := pev_clE x ρ c hR hx
          obtain ⟨⟨hm, hq⟩, hv⟩ := nf4_val x ρ _ _ _ _ hf hcl (smE c _) (smE_ok x ρ c hR hx _ hf)
            (nzT_ne x ρ c hR hx _ hf 1) a r hr
          simp only [AX.ev] at hv
          have ha : UE.val x ρ a ≠ 0 := by
            rw [hv]
            exact mul_ne_zero (nzT_ne x ρ c hR hx _ hf 2 _ h)
              (inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hm) hq))
          intro h0
          have h1 := hR.1 n a hu'
          simp only [UE.val] at h0
          rw [h0, zero_pow hn.ne'] at h1
          exact ha h1.symm
        · cases h
      | _ => simp [rootNZ2] at h
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    simp at h

/-! ### The check with a context -/

/-- **The check**: `F`, `R`, `T` with nodes among those of the context `c`, `R` a sum of terms
of `ldDecide`, `T` a sum of arctangent terms, and `g − (R + T) ≡ q F′` in the normal forms over
the atoms of `c` (the polynomials inverted known nonzero with two levels of elimination). -/
def ckC (fl : List Bool) (c g F R T : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ c.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ c.nodes)) &&
    T.nodes.all (fun n ↦ decide (n ∈ c.nodes)) && LD.ldSum (UE.x :: c.nodes) R && atSum T &&
    match dnf (UE.x :: c.nodes) (fun j ↦ fl.getD j false) (clE c)
        (nzT c (fun j ↦ fl.getD j false) 2) (smE c (fun j ↦ fl.getD j false)) F with
    | none => false
    | some rs =>
      match nf4 (UE.x :: c.nodes) (fun j ↦ fl.getD j false) (clE c)
          (nzT c (fun j ↦ fl.getD j false) 2) (smE c (fun j ↦ fl.getD j false))
          (sInv (.add g (.neg (.add R T)))) with
      | some r => propG (clE c) r rs.2
      | none => false

theorem ckC_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (fl : List Bool) (c g F R T : UE) (hR : Realizes x ρ c) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: c.nodes) j ≠ 0)
    (h : ckC fl c g F R T = true) : HasElementaryIntegral (UE.val x ρ g) := by
  unfold ckC at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hF, hRn⟩, hTn⟩, hl⟩, ht⟩, hm⟩ := h
  have hcl := pev_clE x ρ c hR hx
  have hX := nzT_ne x ρ c hR hx _ hfl 2
  split at hm
  · simp at hm
  · next rr hd =>
    split at hm
    · next r hr =>
      have hsm := smE_ok x ρ c hR hx _ hfl
      obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm c hR hx hX F rr hF hd
      obtain ⟨⟨n₁, q₁⟩, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      obtain ⟨q, hq⟩ := propG_val (clE c) _ hcl r rr.2 hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      have hRe := ldSum_hei x ρ hR hx R hRn hl
      have hTe := atSum_hei x ρ c hR hx T hTn ht
      have h1 : UE.val x ρ g + -(UE.val x ρ R + UE.val x ρ T) = q * (UE.val x ρ F)′ := by
        have := v₁
        simp only [UE.val, AX.ev] at this
        rw [this, hq, hdv]
        rfl
      have heq : UE.val x ρ g =
          ((q : E) * UE.val x ρ F)′ + (UE.val x ρ R + UE.val x ρ T) := by
        rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
        linear_combination h1
      rw [heq]
      exact (hasElementaryIntegral_of_deriv _).add (hRe.add hTe)
    · simp at hm

/-- **The decision by a list of proposals**: one passes the check with the context
`RNG.ctx g`. -/
def ckList (cs : List (UE × UE × UE)) (g : UE) : Option Bool :=
  if RNG.ctxOK g && cs.any (fun p ↦ ckC (fl2 (RNG.ctx g)) (RNG.ctx g) g p.1 p.2.1 p.2.2) then
    some true
  else none

lemma ckList_ok (cs : List (UE × UE × UE)) : UOK (ckList cs) := by
  intro g ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _
  unfold ckList at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  simp only [RNG.ctxOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hc
  obtain ⟨hctx, p, -, hp⟩ := hc
  have hRc : Realizes x ρ (RNG.ctx g) := realizes_mono hctx hR
  exact ⟨fun _ ↦ ckC_hei x ρ _ _ g p.1 p.2.1 p.2.2 hRc hx (fl2_ok x ρ _ hRc hx) hp,
    fun _ ↦ rfl⟩

/-! ### The proposals (untrusted) -/

/-- The replacements of the normalizations, in order (as `RNG.rnIter` makes them when its checks
pass). -/
def rnTr : ℕ → UE → List (UE × UE)
  | 0, _ => []
  | k + 1, e =>
    match RNG.stepD e with
    | some (r, t, e') => (r, t) :: rnTr k e'
    | none => []

/-- A proposal carried through the replacements. -/
def mapTr (tr : List (UE × UE)) (F : UE) : UE := tr.foldl (fun G p ↦ UE.repl p.1 p.2 G) F

/-- The pairs `(a, b)` of a list with `a` before or equal to `b`. -/
def pairsLE {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => (a, a) :: (l.map fun b ↦ (a, b)) ++ pairsLE l

/-- **A point** as `AX.AXS.point`, the square roots of constants (`i = root(−1, 2)`) taken with
the other sign when `neg`: the rows of both signs separate `b` and `i b`. -/
def pointS (A : List UE) (seed : ℕ) (neg : Bool) : Option (List ℕ) :=
  A.foldl (fun acc u ↦ acc.bind fun vals ↦
    match u with
    | .root n a => do
      let (v, _) ← AXS.evD A vals a
      let w ← AXS.rootM n v
      pure (vals ++ [if neg && a.nodes.isEmpty && n % 2 == 0 then (AXS.ell - w) % AXS.ell else w])
    | _ =>
      let k := (A.filterMap fun v ↦ match v with
        | .root n a => if a = u then some n else none
        | _ => none).foldl (· * ·) 1
      some (vals ++ [AXS.pw (AXS.rnd seed vals.length) k]))
    (some [])

/-- Up to `k` points among the seeds `seed, seed + 1, …` (at most `fuel`), both signs in turn. -/
def pointsS (A : List UE) (k : ℕ) : ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | 0, _, acc => acc.reverse
  | fuel + 1, seed, acc =>
    if k ≤ acc.length then acc.reverse else
    match pointS A seed (seed % 2 == 1) with
    | some p => pointsS A k fuel (seed + 1) (p :: acc)
    | none => pointsS A k fuel (seed + 1) acc

/-- **The proposals** `(F, R, T)`: `F` a combination of the monomials of degree `≤ 2` (`≤ 1` when
there would be more than 300 unknowns) in `x`, the exponentials (and their inverses),
logarithms and arctangents, times `1`, `yʲ` (`0 < j < n`) or `1/y` for the radicals
`y = root(n, a)`, times `1` or a constant radical (`i`), and of `u t/u′` for the terms `t` of `e`
and the non-radical atoms `u`; `R` a combination of the terms recognised by `ldDecide`; `T` of
the arctangent terms of `AX.AXS.cands`; the coefficients modulo `ℓ` (the rows at points of
both signs of the constant radicals), by rational reconstruction. -/
def rxCands (e : UE) : List (UE × UE × UE) :=
  let A := UE.x :: e.nodes
  let ns := e.nodes.eraseDups
  let ts := (EXS.terms e).dedup
  let recs := ts.filter (LD.ldTerm A)
  let unrec := ts.filter fun t ↦ !LD.ldTerm A t
  let pre := AXS.points A 3 60
  if pre.isEmpty then [] else
  let nonc : UE → Bool := fun u ↦ !(pre.all (fun p ↦ ((AXS.evD A p u).map (·.2)) = some 0))
  let at0 : List UE := (UE.x :: ns.filter fun u ↦ match u with
    | .exp _ | .log _ | .atan _ => true
    | _ => false).filter nonc
  let atI : List UE := ns.filterMap fun u ↦ match u with
    | .exp _ => if nonc u then some (.inv u) else none
    | _ => none
  let ats := at0 ++ atI
  let rf : List UE := [.cst 1] ++ ns.flatMap fun u ↦ match u with
    | .root n _ =>
      if nonc u then ((List.range n).drop 1).map (fun j ↦ UE.pw u j) ++ [.inv u] else []
    | _ => []
  -- constant radicals (`i = root(−1, 2)`) as coefficients
  let cr : List UE := ns.filter fun u ↦ match u with
    | .root _ _ => !nonc u
    | _ => false
  let basisD : ℕ → List UE := fun d ↦
    let mon : List UE := [.cst 1] ++ ats ++
      (if 2 ≤ d then (pairsLE ats).map fun p ↦ .mul p.1 p.2 else [])
    let b₀ : List UE := (rf.flatMap fun r ↦ mon.map fun m ↦ .mul m r).drop 1
    b₀ ++ cr.flatMap fun k ↦ b₀.map fun b ↦ .mul b k
  let us : List (UE × UE) := at0.filterMap fun u ↦ (dUE u).map fun du ↦ (u, du)
  let cP : List UE := unrec.flatMap fun t ↦ us.map fun p ↦ UE.mul p.1 (.mul t (.inv p.2))
  let rq : List (UE × ℚ) := ns.filterMap fun r ↦
    match r with
    | .root 2 a => (radPoly? a).bind fun p ↦
        match CPoly.trim p with
        | [_, β, γ] =>
          if γ ≠ 0 then some (UE.mul (.add .x (.cst (β / (2 * γ)))) (.inv r), -1 / γ) else none
        | _ => none
    | _ => none
  let ac : List UE := (atCands e ++ rq).dedup.filterMap fun Bc ↦
    (dUE Bc.1).map fun dB ↦ UE.mul dB (.inv (.add (.mul Bc.1 Bc.1) (.cst Bc.2)))
  let cs₂ : List UE := basisD 2 ++ cP
  let cs : List UE :=
    if 300 < cs₂.length + recs.length + ac.length then basisD 1 ++ cP else cs₂
  let n := cs.length + recs.length + ac.length
  if 300 < n then [] else
  let pts := pointsS A (n + 6) (8 * n + 80) 1 []
  let rows : List (List ℕ) := pts.filterMap fun p ↦ do
    let cF ← cs.mapM fun F ↦ (AXS.evD A p F).map (·.2)
    let cR ← recs.mapM fun t ↦ (AXS.evD A p t).map (·.1)
    let cT ← ac.mapM fun t ↦ (AXS.evD A p t).map (·.1)
    let (v, _) ← AXS.evD A p e
    pure (cT ++ cR ++ cF ++ [v])
  if rows.length < n + 2 then [] else
  match AXS.solveM n rows with
  | none => []
  | some sol =>
    match sol.mapM AXS.ratRec with
    | none => []
    | some q =>
      [(EXS.sumC cs (q.drop (ac.length + recs.length)),
        EXS.sumC recs ((q.drop ac.length).take recs.length),
        EXS.sumC ac (q.take ac.length))]

/-! ### The decisions -/

/-- **Exact derivatives over radicals of rational expressions, plus terms of `ldDecide` and
arctangent terms: elementary.** The proposals of `rxCands` (then those of `AX.AXS.cands`) on `e`,
carried through up to three normalizations of radicals (`RNG.rnIter`), checked by `ckC`; only
for expressions with at most 5 distinct nodes (the tool's bound). -/
def rxDecide (e : UE) : Option Bool :=
  -- the tool's bound: at most 5 distinct nodes and 80 occurrences of nodes (beyond it the
  -- normal forms rarely succeed and take long)
  if 5 < e.nodes.eraseDups.length || 80 < e.nodes.length then none else
  let tr := rnTr 3 e
  let c₁ := (rxCands e).map fun p ↦ (mapTr tr p.1, mapTr tr p.2.1, mapTr tr p.2.2)
  (RNG.rnIter 3 (ckList c₁) e).orElse fun _ ↦
    let c₂ := (AXS.cands e).map fun p ↦ (mapTr tr p.1, mapTr tr p.2.1, mapTr tr p.2.2)
    RNG.rnIter 3 (ckList c₂) e

lemma rxDecide_ok : UOK rxDecide := by
  intro e ans h
  unfold rxDecide at h
  split_ifs at h
  rcases orElse_some_T h with h | h
  · exact RNG.rnIter_ok _ (ckList_ok _) 3 e ans h
  · exact RNG.rnIter_ok _ (ckList_ok _) 3 e ans h

/-- **`rxDecide` is correct**: an answer is the decision for the value of `e` in every
differential field generated over its constants by `x` and values realizing the nodes. -/
theorem rxDecide_spec (e : UE) (ans : Bool) (h : rxDecide e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  rxDecide_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- **Through `exp(i b)`.** -/
def trxU (b : UE) (e : UT) : Option Bool := runTrigG rxDecide b e

/-- **`trxU` is correct**, in every differential field generated over its constants by `x`, the
values `S`, `C` of the sine and the cosine of `b` and the values of the other nodes. -/
theorem trxU_spec (b : UE) (e : UT) (ans : Bool) (h : trxU b e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec rxDecide (fun e₀ ans h K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    rxDecide_ok e₀ ans h K' F' hC' hc' x' ρ' hx' hR' hG') b e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **In `u = tan(x/2)`.** -/
def trxH (e : TE) : Option Bool := hDecideG rxDecide e

lemma trxH_ok : TDOK trxH :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x S C ρ hx hS hCd hSC hR hG ↦
    hDecideG_spec rxDecide (fun e₀ ans h K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      rxDecide_ok e₀ ans h K' F' hC' hc' x' ρ' hx' hR' hG') e ans h hC hc x S C ρ hx hS hCd hSC
      hR hG

/-- **`trxH` is correct**, in every differential field generated over its constants by `x`,
`S`, `C` (`S′ = C`, `C′ = −S`, `S² + C² = 1`) and the values of the nodes. -/
theorem trxH_spec (e : TE) (ans : Bool) (h : trxH e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  trxH_ok e ans h Kc E hC hconst x S C ρ hx hS hCd hSC hR hG

/-- **After `u = b`** (`subT`), then `u = tan(w/2)`. -/
def trxS (k : SubK) (e : TE) : Option Bool := subT trxH k e

/-- **`trxS` is correct**: in every differential field generated over its constants by `x`, `S`,
`C` with `S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1` (`b = k.b`) and the values of the nodes. -/
theorem trxS_spec (k : SubK) (e : TE) (ans : Bool) (h : trxS k e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1)
    (hS : S′ = (TE.val x S C ρ k.b)′ * C) (hCd : C′ = -((TE.val x S C ρ k.b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ (shadowT e k.b))
    (hG : TE.Gen Kc x S C ρ (shadowT e k.b)) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  subT_spec _ trxH_ok k e ans h hC hconst x S C ρ hx hS hCd hSC hR hG

end TRX

end Uni
