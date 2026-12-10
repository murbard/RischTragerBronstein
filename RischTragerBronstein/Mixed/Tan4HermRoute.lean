import RischTragerBronstein.Mixed.Tan4HermCore
import RischTragerBronstein.Mixed.Tan4Sum

/-!
# Two arguments in a denominator: repeated factors (a114)

`x/(2 + cos(eˣ) cos x)²`, `d/dx[x/(2 + cos(eˣ) cos x)]`: after the reading the denominator of a
summand in `τ₂` is `τ₂ᵏ sdᵐ`.

* `hShape` (not trusted): `sd` from a denominator of the tree (its numerator in `τ₂` without the
  powers of `τ₂`, `1 ≤ deg sd ≤ 2`), every summand of shape `τ₂ᵏ sdᵐ` (`hShape1`: `hInitOK`,
  `1 ≤ m ≤ 4`, zero summands skipped), some `m ≥ 2`; `hDsOf`: the Hermite steps (`hFind`);
* `hDec`: the sum of the last remainders (`hPreT`), *elementary* when it is `c₀ (log D)′` for a
  denominator `D` of the tree, `c₀` read at a point (`hECands`; `hDec_true` ⇒ `hTestE` ⇒ `t4_elH`),
  *not elementary* when its residue at `sd` is not constant (`nFindS`; `hDec_false` ⇒ `hTest` ⇒
  `t4_notH`; gated by the sizes of the remainder, `hNGate`);
* `t4PairH`, `t4PairH_spec`; `t4DecideH` (the second order only when the first has no shape,
  `hHasT`), `t4DecideH_ok : UOK t4DecideH`;
* sums: `t4SumH`, the reading of `t4Sum` with the summands grouped by the factors of their
  denominators (`dkeyH`: `D` and `D²` together) and the groups decided by `t4DecideX`, then
  `t4DecideH` (`dXH`); `t4SumH_ok : UOK t4SumH`; `tDecideT4H = runTrigN t4SumH`,
  `tDecideT4H_spec`, `tDecideT4H_tok`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open CPoly GenAnti Differential.T4 UE Biquad GPoly T4S

/-- The factors of a product. -/
def meFactors : ME → List ME
  | .mul a b => meFactors a ++ meFactors b
  | a => [a]

/-- The number of leaves of a code (a measure of its size, not trusted). -/
def szC {α : Type} (f : α → ℕ) (q : GFrac α) : ℕ :=
  q.1.foldl (fun a c ↦ a + f c) 0 + q.2.foldl (fun a c ↦ a + f c) 0

section Dec

variable [Fact (Irreducible (toPoly fIae))]

/-- The size of a level-3 code. -/
def sz3 (c : GFrac (GFrac (GFrac (NFC.NF fIae)))) : ℕ := szC (szC (szC fun _ ↦ 1)) c

/-- A polynomial over codes at a point (Horner; not trusted). -/
def hevP {α : Type} (e : α → NFC.NF fIae) (t : NFC.NF fIae) (p : GPoly α) : NFC.NF fIae :=
  p.foldr (fun c a ↦ e c + t * a) 0

/-- A fraction of codes at a point (not trusted). -/
def hevQ {α : Type} (e : α → NFC.NF fIae) (t : NFC.NF fIae) (q : GFrac α) : NFC.NF fIae :=
  hevP e t q.1 / hevP e t q.2

/-- The denominators of the tree with `τ₂`, factors of products, not monomials. -/
def hDens (tf : ME) : List ME :=
  (((t4InvArgs tf).flatMap meFactors).filter fun D ↦ meHas 4 D && !meMono D).dedup

/-- The shape of one summand for a factor `sd` (not trusted): `D = τ₂ᵏ S`, `S = ℓ_S/ℓᵐ sdᵐ`,
`1 ≤ m ≤ 4`, checked by `hInitOK` (a zero summand, such as the padding `0 · n`, is skipped). -/
def hShape1 (pq : CPoly ℚ) (tb₁ : ME) (sd : GPoly (GFrac (GFrac (GFrac (NFC.NF fIae)))))
    (t : ME) : Option (ℕ × ℕ) :=
  let O := O3 iRf pq tb₁
  let BD := rd4 iRf pq tb₁ t
  if isZero O BD.1 then some (0, 1) else
  let Dt := trim O BD.2
  let k := (Dt.takeWhile O.isZero).length
  let dS := (trim O (Dt.drop k)).length - 1
  let ds := sd.length - 1
  let m := dS / ds
  if m * ds = dS && 1 ≤ m && m ≤ 4 && hInitOK O BD.2 sd k m then some (k, m) else none

/-- **The factor `sd` and the shapes of the summands** (not trusted): `sd` from a denominator of the
tree (its numerator in `τ₂` without the powers of `τ₂`, `1 ≤ deg sd ≤ 2`), every summand of shape
`τ₂ᵏ sdᵐ`, some `m ≥ 2`. -/
def hShape (pq : CPoly ℚ) (tb₁ tf : ME) :
    Option (GPoly (GFrac (GFrac (GFrac (NFC.NF fIae)))) × List (ℕ × ℕ)) :=
  let O := O3 iRf pq tb₁
  (hDens tf).firstM fun Dc ↦
    let n := trim O (rdC O (atP iRf pq tb₁) (cstP iRf pq tb₁) Dc).1
    let sd := n.drop (n.takeWhile O.isZero).length
    let ds := sd.length - 1
    if ds = 0 || 2 < ds then none
    else
      ((meAdds tf).mapM (hShape1 pq tb₁ sd)).bind fun sh ↦
        if sh.any (fun p ↦ decide (2 ≤ p.2)) then some (sd, sh) else none

/-- **The candidates of the elementary side** (not trusted): `c₀ log D` for the denominators `D` of
the tree, `c₀` the sum of the last remainders over `D′/D` at the point of `t4Pt`; `0` when it
vanishes there. -/
def hECands (a1T tb₁ tb₂ : ME) (pq : CPoly ℚ) (tf : ME)
    (sd : GPoly (GFrac (GFrac (GFrac (NFC.NF fIae))))) (k : ℕ)
    (r : GPoly (GFrac (GFrac (GFrac (NFC.NF fIae)))) × GFrac (GFrac (GFrac (NFC.NF fIae))) × Bool) :
    List (ME × GPoly (GFrac (GFrac (GFrac (NFC.NF fIae)))) ×
      GPoly (GFrac (GFrac (GFrac (NFC.NF fIae))))) :=
  let O := O3 iRf pq tb₁
  let pt := t4Pt a1T tb₁ tb₂
  let e3 : GFrac (GFrac (GFrac (NFC.NF fIae))) → NFC.NF fIae :=
    hevQ (hevQ (hevQ id (pt.1 0)) (pt.1 1)) (pt.1 2)
  let t2 := pt.1 4
  let gv := hevP e3 t2 r.1 / (e3 r.2.1 * t2 ^ k * hevP e3 t2 sd)
  if gv = 0 then [(.cst 0, [O.one], [O.one])]
  else (hDens tf).filterMap fun Dl ↦
    let d := evD pt.1 pt.2 Dl
    if d.2 = 0 then none
    else
      let P := rdC O (atP iRf pq tb₁) (cstP iRf pq tb₁) Dl
      some (cstMEr (gv * d.1 * d.2⁻¹), P.1, P.2)

/-- The gate of the not-elementary side (not trusted): the residue certificate of the last
remainder costs about the product of the sizes of its numerator and of its scalar. -/
def hNGate (r : GPoly (GFrac (GFrac (GFrac (NFC.NF fIae)))) × GFrac (GFrac (GFrac (NFC.NF fIae))) ×
    Bool) : Bool :=
  decide (r.1.foldl (fun a c ↦ a + sz3 c) 0 * sz3 r.2.1 ≤ 400000)

/-- The largest `k`. -/
def hKof (sh : List (ℕ × ℕ)) : ℕ := sh.foldl (fun a p ↦ max a p.1) 0

/-- The steps of every summand (`hFind`, not trusted). -/
def hDsOf (pq : CPoly ℚ) (tb₁ tb₂ tf : ME)
    (sh : GPoly (GFrac (GFrac (GFrac (NFC.NF fIae)))) × List (ℕ × ℕ)) :
    List (ℕ × List (HStep (GFrac (GFrac (GFrac (NFC.NF fIae)))))) :=
  ((meAdds tf).zip sh.2).map fun tp ↦
    let BD := rd4 iRf pq tb₁ tp.1
    (tp.2.1, hFind (O3 iRf pq tb₁) (w4 iRf pq tb₁ tb₂) BD.1 BD.2 sh.1 tp.2.1 tp.2.2)

/-- **Hermite reduction at the top, then the two answers**: the steps of every summand
(`hFind`), the sum of the last remainders (`hPreT`), *elementary* by a candidate of `hECands`
(the checks of `hTestE`), *not elementary* by `nFindS` (the checks of `hTest`). -/
def hDec (a1T tb₁ tb₂ : ME) (pq : CPoly ℚ) (tf : ME) : Option Bool :=
  (hShape pq tb₁ tf).bind fun sh ↦
    let sd := sh.1
    let O := O3 iRf pq tb₁
    let w := w4 iRf pq tb₁ tb₂
    let K := hKof sh.2
    let ds := hDsOf pq tb₁ tb₂ tf sh
    let r := hPreT iRf pq tb₁ tb₂ tf sd K ds
    if r.2.2 && !isZero O sd && (hECands a1T tb₁ tb₂ pq tf sd K r).any (fun c ↦
        O.isZero (O.deriv (c.1.comp O (at3 iRf pq))) &&
          remLogOK O w r.1 r.2.1 K sd (c.1.comp O (at3 iRf pq)) c.2.1 c.2.2) then some true
    else if r.2.2 && hNGate r && nChkS O w r.1 r.2.1 (nFindS O w r.1 r.2.1 K sd) then some false
    else none

lemma hDec_true (a1T tb₁ tb₂ : ME) (pq : CPoly ℚ) (tf : ME) (h : hDec a1T tb₁ tb₂ pq tf = some true) :
    ∃ sd K ds c0 Pn Pd, hTestE iRf pq tb₁ tb₂ tf sd K ds c0 Pn Pd = true := by
  unfold hDec at h
  obtain ⟨sh, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with h1 h2 <;> try cases h
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨hr, hsd⟩, hany⟩ := h1
  obtain ⟨c, -, hc⟩ := List.any_eq_true.mp hany
  refine ⟨sh.1, hKof sh.2, hDsOf pq tb₁ tb₂ tf sh, c.1, c.2.1, c.2.2, ?_⟩
  simp only [hTestE, Bool.and_eq_true]
  simp only [Bool.and_eq_true] at hc
  exact ⟨⟨⟨hr, hsd⟩, hc.1⟩, hc.2⟩

lemma hDec_false (a1T tb₁ tb₂ : ME) (pq : CPoly ℚ) (tf : ME) (h : hDec a1T tb₁ tb₂ pq tf = some false) :
    ∃ ds cc, hTest iRf pq tb₁ tb₂ tf ds cc = true := by
  unfold hDec at h
  obtain ⟨sh, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with h1 h2 <;> try cases h
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨hr, -⟩, hN⟩ := h2
  refine ⟨hDsOf pq tb₁ tb₂ tf sh, nFindS (O3 iRf pq tb₁) (w4 iRf pq tb₁ tb₂)
    (hPreT iRf pq tb₁ tb₂ tf sh.1 (hKof sh.2) (hDsOf pq tb₁ tb₂ tf sh)).1
    (hPreT iRf pq tb₁ tb₂ tf sh.1 (hKof sh.2) (hDsOf pq tb₁ tb₂ tf sh)).2.1 (hKof sh.2) sh.1, ?_⟩
  simp only [hTest, Bool.and_eq_true]
  exact ⟨hr, hN⟩

/-- The shape exists for the order `n₁`, `n₂` (not trusted; then the other order is not tried). -/
def hHas (a1 n₁ n₂ e : UE) : Bool :=
  ((polyOf a1).bind fun pq ↦ (kArg n₁).bind fun r₁ ↦ (toME2 (.exp a1) r₁).bind fun tb₁ ↦
    (toME4 (.exp a1) n₁ n₂ e).bind fun tf ↦ hShape pq tb₁ tf).isSome

end Dec

/-- `hHas` (with the irreducibility of `X² + 1`). -/
def hHasT (a1 n₁ n₂ e : UE) : Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    hHas a1 n₁ n₂ e
  else false

/-- **Repeated factors**: the reading of `t4PairX`, then `hDec`. -/
def t4PairH (a1 n₁ n₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (polyOf a1).bind fun pq ↦ (kArg n₁).bind fun r₁ ↦ (kArg n₂).bind fun r₂ ↦
    (rd2 (.exp a1) r₁).bind fun l₁ ↦ (rd2 (.exp a1) r₂).bind fun l₂ ↦
    (toME2 (.exp a1) r₁).bind fun tb₁ ↦ (toME2 (.exp a1) r₂).bind fun tb₂ ↦
    (toME4 (.exp a1) n₁ n₂ e).bind fun tf ↦
      if !CPoly.isZero (CPoly.deriv pq) &&
          indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂) then
        hDec ((toME2 (.exp a1) a1).getD (.cst 0)) tb₁ tb₂ pq tf
      else none
  else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the values of the nodes, then `t4_notH` / `t4_elH`
theorem t4PairH_spec (a1 n₁ n₂ e : UE) (ans : Bool)
    (h : t4PairH a1 n₁ n₂ e = some ans)
    (hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s = n₁ ∨ s = n₂)
    (hκm : UT.kap ∈ e.nodes) (hbm : UE.exp a1 ∈ e.nodes) (h1m : n₁ ∈ e.nodes)
    (h2m : n₂ ∈ e.nodes) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [t4PairH, dif_neg hf] at h
    cases h
  rw [t4PairH, dif_pos hf] at h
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
      indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂)) = true
  swap
  · rw [if_neg hok] at h
    cases h
  rw [if_pos hok] at h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨hdp, hcert⟩ := hok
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
  cases ans
  · refine ⟨fun h0 ↦ Bool.noConfusion h0, fun hE ↦ ?_⟩
    obtain ⟨ss, cc, hN⟩ := hDec_false _ _ _ _ _ h
    rw [← hval] at hE
    exact absurd hE (t4_notH ι hιc iRf x (ρ UT.kap) hx hιg hκ2 pq hpq0 (ρ (.exp a1)) hv0 hv l₁ l₂
      (ρ n₁) (ρ n₂) ht₁0 ht₂0 ht₁ ht₂ hcert tb₁ tb₂ (hb r₁ tb₁ l₁ htb₁ hl₁)
      (hb r₂ tb₂ l₂ htb₂ hl₂) gen tf ss cc hN)
  · obtain ⟨sd, k, ss, c0, Pn, Pd, hT⟩ := hDec_true _ _ _ _ _ h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rw [← hval]
    exact t4_elH ι hιc iRf x (ρ UT.kap) hx hιg hκ2 pq hpq0 (ρ (.exp a1)) hv0 hv l₁ l₂
      (ρ n₁) (ρ n₂) ht₁0 ht₂0 ht₁ ht₂ hcert tb₁ tb₂ (hb r₁ tb₁ l₁ htb₁ hl₁)
      (hb r₂ tb₂ l₂ htb₂ hl₂) tf sd k ss c0 Pn Pd hT

end Spec

/-- **Both orders**: the reading of `t4Decide`, `t4PairH` with `τ₂ = n₂` on top, then with
`τ₂ = n₁`. -/
def t4DecideH (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] =>
    match xbNs a1 e with
    | [n₁, n₂] =>
      if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
            decide (s = n₁) || decide (s = n₂)) &&
          decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) then
        (t4PairH a1 n₁ n₂ e).orElse fun _ ↦
          if hHasT a1 n₁ n₂ e then none else t4PairH a1 n₂ n₁ e
      else none
    | _ => none
  | _ => none

section Spec2

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`t4DecideH` is correct** (the shape of `uDecideS_spec`). -/
theorem t4DecideH_spec (e : UE) (ans : Bool) (h : t4DecideH e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold t4DecideH at h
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
      rcases orElse_some_T h with h | h
      · exact t4PairH_spec a1 n₁ n₂ e ans h hnodes hκm hbm h1m h2m hC x ρ hx hR hG
      · split_ifs at h
        exact t4PairH_spec a1 n₂ n₁ e ans h (fun s hs ↦ by
            rcases hnodes s hs with h' | h' | h' | h' <;> tauto) hκm hbm h2m h1m hC x ρ hx hR hG
    · cases h
  · cases h

end Spec2

theorem t4DecideH_ok : UOK t4DecideH :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    t4DecideH_spec e₀ ans h hC x ρ hx hR hG

/-- The factors of a product. -/
def ueFactors : UE → List UE
  | .mul a b => ueFactors a ++ ueFactors b
  | a => [a]

/-- **The key of a summand** (not trusted): the factors of its denominators with one of the two
exponentials, other than constant multiples of the exponentials (`D` and `D²` have the same key). -/
def dkeyH (n₁ n₂ t : UE) : List UE :=
  (((t4Invs t).flatMap ueFactors).filter fun a ↦ (decide (n₁ ∈ a.nodes) ||
    decide (n₂ ∈ a.nodes)) && !monoN n₁ n₂ a).dedup

/-- The gate of the whole with `dkeyH` (not trusted). -/
def wholeOKH (n₁ n₂ e : UE) : Bool :=
  (adds e).all fun t ↦ !(dkeyH n₁ n₂ t).isEmpty || (t4Invs t).all (monoK n₁ n₂)

/-- A group with a denominator: `t4DecideX`, then Hermite reduction (`t4DecideH`). -/
def dXH (e : UE) : Option Bool := (t4DecideX e).orElse fun _ ↦ t4DecideH e

theorem dXH_ok : UOK dXH := t4DecideX_ok.orElse t4DecideH_ok

/-- **One part**: `dXH` with a denominator in the two exponentials, `t4Rest` without. -/
def partDecH (n₁ n₂ P : UE) : Option Bool :=
  if (dkeyH n₁ n₂ P).isEmpty then t4Rest P else dXH P

theorem partDecH_ok (n₁ n₂ : UE) : UOK (partDecH n₁ n₂) := by
  intro e ans h
  unfold partDecH at h
  split_ifs at h
  · exact t4Rest_ok e ans h
  · exact dXH_ok e ans h

/-- **Sums with two arguments in a denominator, repeated factors**: `t4Sum` with the key `dkeyH`
and the groups decided by `dXH` (`t4DecideX`, then Hermite reduction). -/
def t4SumH (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] =>
    match xbNs a1 e with
    | [n₁, n₂] =>
      if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
            decide (s = n₁) || decide (s = n₂)) &&
          decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) then
        let gs := grpF (dkeyH n₁ n₂) (adds e).length (adds e)
        if gs.length ≤ 1 then dXH e
        else
          let rs := gs.map fun g ↦ partDecH n₁ n₂ (.add (sumT4 g) (zsum [UT.kap, UE.exp a1, n₁, n₂]))
          (rs.foldr comb2 (some true)).orElse fun _ ↦
            if rs.contains (some false) && wholeOKH n₁ n₂ e then dXH e else none
      else none
    | _ => none
  | _ => none

set_option maxHeartbeats 1600000 in
-- the parts: their nodes, their values, `combL_spec`
theorem t4SumH_ok : UOK t4SumH := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold t4SumH at h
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
      set pad := zsum [UT.kap, UE.exp a1, n₁, n₂] with hpad
      have hpadm : ∀ n ∈ [UT.kap, UE.exp a1, n₁, n₂], n ∈ e.nodes := by
        intro n hn
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> assumption
      set gs := grpF (dkeyH n₁ n₂) (adds e).length (adds e) with hgs
      have hparts : (gs.map fun g ↦ partDecH n₁ n₂ (.add (sumT4 g) pad)).foldr comb2 (some true) =
          some ans → (ans = true ↔ HasElementaryIntegral (UE.val x ρ e)) := by
        intro h
        have hsub : ∀ g ∈ gs, ∀ s ∈ (UE.add (sumT4 g) pad).nodes, s ∈ e.nodes := by
          intro g hg s hs
          rcases List.mem_append.mp hs with hs | hs
          · obtain ⟨t, ht, hst⟩ := sumT4_nodes g s hs
            exact adds_nodes e t (grpF_mem _ _ _ g hg t ht) s hst
          · obtain ⟨n, hn, hsn⟩ := zsum_nodes _ s hs
            exact nodes_closed e n (hpadm n hn) s hsn
        have hsup : ∀ g ∈ gs, ∀ s ∈ e.nodes, s ∈ (UE.add (sumT4 g) pad).nodes := by
          intro g _ s hs
          refine List.mem_append_right _ (mem_zsum_nodes _ s ?_ s (self_mem_nodesU e s hs))
          rcases hnodes s hs with rfl | rfl | rfl | rfl <;> simp
        set l : List (Option Bool × F') := gs.map fun g ↦
          (partDecH n₁ n₂ (.add (sumT4 g) pad), UE.val x ρ (sumT4 g)) with hl
        have hfst : l.map Prod.fst =
            gs.map fun g ↦ partDecH n₁ n₂ (.add (sumT4 g) pad) := by
          rw [hl, List.map_map]
          rfl
        have hsnd : (l.map Prod.snd).sum = UE.val x ρ e := by
          rw [hl, List.map_map, ← adds_val x ρ e,
            ← grpF_sum (UE.val x ρ) (dkeyH n₁ n₂) (adds e).length (adds e)]
          congr 1
          refine List.map_congr_left fun g _ ↦ ?_
          simp only [Function.comp_apply, sumT4_val]
        rw [← hfst] at h
        rw [← hsnd]
        refine combL_spec l ans h ?_
        intro p hp b hb
        rw [hl, List.mem_map] at hp
        obtain ⟨g, hg, rfl⟩ := hp
        have hv : UE.val x ρ (.add (sumT4 g) pad) = UE.val x ρ (sumT4 g) := by
          rw [UE.val, hpad, zsum_val, add_zero]
        rw [← hv]
        exact partDecH_ok n₁ n₂ _ b hb K' F' hC hconst x ρ hx
          (realizes_mono (hsub g hg) hR) (gen_sub hG (hsup g hg))
      dsimp only at h
      split_ifs at h with hlen hc
      · exact dXH_ok e ans h K' F' hC hconst x ρ hx hR hG
      · rcases orElse_some_T h with h | h
        · exact hparts h
        · exact dXH_ok e ans h K' F' hC hconst x ρ hx hR hG
      · rcases orElse_some_T h with h | h
        · exact hparts h
        · cases h
    · cases h
  · cases h

/-- `runTrigN` with `t4SumH`. -/
def tDecideT4H (bs : List UE) (e : UTN) : Option Bool := runTrigN t4SumH bs e

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Sines and cosines of two arguments in a denominator, repeated factors**: an answer of
`tDecideT4H` is the decision, in every differential field generated over its constants by `x`,
the values `S j`, `C j` of the sines and the cosines of the arguments `bⱼ`
(`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and the values of the other nodes. -/
theorem tDecideT4H_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideT4H bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : UE.Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigN_spec t4SumH t4SumH_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

theorem tDecideT4H_tok : TOK tDecideT4H :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideT4H_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
