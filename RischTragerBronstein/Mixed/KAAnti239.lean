import RischTragerBronstein.Mixed.PoleGate217
import RischTragerBronstein.Mixed.UnifiedKumExact
import RischTragerBronstein.Mixed.KumQuotTree
import RischTragerBronstein.Mixed.KumGen

/-!
# (a239) The antiderivative that a checked candidate on a radical curve certifies

The routes `Uni.uDecideKA` (`KX.exactCand`), `Uni.uDecideHLF` (`HL.hypLogCandF`) and every route
of the shape `pk.run (antiCN gen)` answer "elementary" because a candidate `A : KAntiR`
proposed by `gen` passes `antiCheckR` on the curve `yⁿ = p` of the reading (the certificate
`KumCert.antiR`). The candidate *is* an antiderivative; the decision printed its verdict only.

* `antiCheckR_spec`: the identity behind `antiCheckR_elementary`, stated: on every realization,
  `⟦e⟧ = ⟦v⟧′ + ∑ c ⟦u⟧′/⟦u⟧ + ∑ ⟦U⟧′ r(⟦U⟧)/s(⟦U⟧)` (each `s` squarefree, `deg r < deg s`:
  the last terms are the derivatives of `∑_{s(α)=0} r(α)/s′(α) log(U − α)`,
  `hasElementaryIntegral_rootSum`).
* `Uni.KA239.radCert gen e`: for an expression read on one radical of a polynomial
  (`uAuto e = some (.single (.rad n a) _)`), the candidate of `gen` when the certificate check
  of `antiCN gen` passes, with the curve and the tree.
* `radCert_run`: then `(Prep.rad n a).run (antiCN gen) e = some true` (nothing new is decided);
  `kaCert_dec`, `hlCert_dec`: `uDecideKA e = some true`, `uDecideHLF e = some true`.
* **`radCert_anti`**: in every differential field generated over its constants by `x` and the
  values of the nodes of `e`, with `y = ρ (root n a)`,
  `val e = ⟦v⟧′ + ∑ c ⟦u⟧′/⟦u⟧ + ∑ ⟦U⟧′ r(⟦U⟧)/s(⟦U⟧)` for the candidate, the values taken at
  `(x, y)`. Nothing is differentiated or compared again: it is the identity that the
  certificate check of the decision establishes.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

universe u

variable {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **The identity that `antiCheckR` checks**: in every realization of the curve,
`⟦e⟧ = ⟦v⟧′ + ∑ cᵢ ⟦uᵢ⟧′/⟦uᵢ⟧ + ∑ₖ ⟦Uₖ⟧′ rₖ(⟦Uₖ⟧)/sₖ(⟦Uₖ⟧)`. -/
theorem antiCheckR_spec (n : ℕ) (p : CPoly ℚ) (A : KAntiR) (e : EE)
    (h : antiCheckR n p ks A e = true) (T : MTower (kumC n p) ks Cc L) (nodes : List EE) :
    evE (kumC n p) T nodes e = (evE (kumC n p) T nodes A.v)′ +
        (A.logs.map fun cu ↦ ((cu.1 : ℚ) : L) * logDeriv (evE (kumC n p) T nodes cu.2)).sum +
        (A.rs.map fun t ↦ (evE (kumC n p) T nodes t.2.2)′ *
          (aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.1) /
            aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.2.1))).sum := by
  simp only [antiCheckR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hpz⟩, hv⟩, hlogs⟩, hrs⟩, hz⟩ := h
  have hp : toPoly p ≠ 0 := fun h0 ↦ by rw [(isZero_iff p).mpr h0] at hpz; cases hpz
  have hzero := zeroE_spec n p _ hz T nodes
  simp only [EE.sub, evE] at hzero
  rw [← sub_eq_add_neg, sub_eq_zero] at hzero
  rw [← hzero]
  have hfold : ∀ l : List (CPoly ℚ × CPoly ℚ × EE), (∀ t ∈ l, t.2.2.nf = true) →
      evE (kumC n p) T nodes (l.foldr (fun t acc ↦
        EE.add (EE.mul (dE n p t.2.2) (EE.mul (polyAt t.2.2 t.1) (EE.inv (polyAt t.2.2 t.2.1))))
          acc) (antiD n p ⟨A.v, A.logs⟩)) =
      (evE (kumC n p) T nodes A.v)′ +
        (A.logs.map fun cu ↦ ((cu.1 : ℚ) : L) * logDeriv (evE (kumC n p) T nodes cu.2)).sum +
        (l.map fun t ↦ (evE (kumC n p) T nodes t.2.2)′ *
          (aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.1) /
            aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.2.1))).sum := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.foldr_nil, List.map_nil, List.sum_nil, add_zero]
      exact evE_antiD n hn p hp T nodes A.v hv A.logs fun cu hcu ↦ (hlogs cu hcu).1
    | cons t l ih =>
      intro hl
      have hrest := ih fun t' ht' ↦ hl t' (List.mem_cons_of_mem _ ht')
      simp only [List.foldr_cons, evE, List.map_cons, List.sum_cons]
      rw [hrest, evE_dE n hn p hp T nodes t.2.2 (hl t List.mem_cons_self), evE_polyAt,
        evE_polyAt, ← div_eq_mul_inv]
      ring
  exact hfold A.rs fun t ht ↦ (hrs t ht).1.1.1

end Curves.MT.Front

namespace Uni

open UE Curves Curves.MT Curves.MT.Front CPoly

namespace KA239

/-- The candidate of `gen` on the curve `yⁿ = p` for the tree `t`, when the certificate check
of `antiCN gen` passes. -/
def antiCert (gen : ℕ → CPoly ℚ → EE → Option KAntiR) (n : ℕ) (p : CPoly ℚ) (t : EE) :
    Option KAntiR :=
  (gen n p t).bind fun A ↦ if certRN (.antiR A) n p t = some true then some A else none

lemma antiCert_dec {gen : ℕ → CPoly ℚ → EE → Option KAntiR} {n : ℕ} {p : CPoly ℚ} {t : EE}
    {A : KAntiR} (h : antiCert gen n p t = some A) : antiCN gen n p t = some true := by
  unfold antiCert at h
  obtain ⟨A', hA', h2⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h2 with hc
  simp only [antiCN, hA', Option.bind_some]
  exact hc

/-- **The certificate of an elementary answer of `pk.run (antiCN gen)`** on an expression read
on one radical of a polynomial: the index, the radicand, the curve `yⁿ = p`, the tree and the
candidate. -/
def radCert (gen : ℕ → CPoly ℚ → EE → Option KAntiR) (e : UE) :
    Option (ℕ × UE × CPoly ℚ × EE × KAntiR) :=
  match uAuto e with
  | some (.single (.rad n a) _) =>
    if nodesIn e [.root n a] then
      (polyOf a).bind fun p ↦ (toEE (.root n a) e).bind fun t ↦
        (antiCert gen n (trim p) t).map fun A ↦ (n, a, trim p, t, A)
    else none
  | _ => none

/-- A certificate of `radCert` is an answer "elementary" of the decision. -/
theorem radCert_run {gen : ℕ → CPoly ℚ → EE → Option KAntiR} {e : UE} {n : ℕ} {a : UE}
    {p : CPoly ℚ} {t : EE} {A : KAntiR} (h : radCert gen e = some (n, a, p, t, A)) :
    (Prep.rad n a).run (antiCN gen) e = some true ∧
      ∃ c, uAuto e = some (.single (.rad n a) c) := by
  unfold radCert at h
  split at h
  · next n' a' c hu =>
    split_ifs at h with hN
    obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨A', hA, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    refine ⟨?_, c, hu⟩
    simp only [Prep.run]
    rw [if_pos hN]
    simp only [hp, ht, Option.bind_some]
    exact antiCert_dec hA
  · cases h

/-- The certificate of `uDecideKA` (`KX.exactCand`). -/
def kaCert (e : UE) : Option (ℕ × UE × CPoly ℚ × EE × KAntiR) := radCert KX.exactCand e

/-- The certificate of `uDecideHLF` (`HL.hypLogCandF`). -/
def hlCert (e : UE) : Option (ℕ × UE × CPoly ℚ × EE × KAntiR) :=
  radCert (fun n p t ↦ if n = 2 then HL.hypLogCandF (trim p) t else none) e

theorem kaCert_dec {e : UE} {n : ℕ} {a : UE} {p : CPoly ℚ} {t : EE} {A : KAntiR}
    (h : kaCert e = some (n, a, p, t, A)) : uDecideKA e = some true := by
  obtain ⟨hr, c, hu⟩ := radCert_run h
  unfold uDecideKA
  rw [hu]
  exact hr

theorem hlCert_dec {e : UE} {n : ℕ} {a : UE} {p : CPoly ℚ} {t : EE} {A : KAntiR}
    (h : hlCert e = some (n, a, p, t, A)) : uDecideHLF e = some true := by
  obtain ⟨hr, c, hu⟩ := radCert_run h
  unfold uDecideHLF
  rw [hu]
  exact hr

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The candidate of the certificate is an antiderivative of the expression**: in every
differential field generated over its constants `Kc` by `x` (`x′ = 1`) and values of the nodes
of `e` realizing them, with `y = ρ (root n a)` the value of the radical,
`val e = ⟦v⟧′ + ∑ c ⟦u⟧′/⟦u⟧ + ∑ ⟦U⟧′ r(⟦U⟧)/s(⟦U⟧)`, the trees of the candidate evaluated at
`(x, y)`. -/
theorem radCert_anti {gen : ℕ → CPoly ℚ → EE → Option KAntiR} {e : UE} {n : ℕ} {a : UE}
    {p : CPoly ℚ} {t : EE} {A : KAntiR} (h : radCert gen e = some (n, a, p, t, A))
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    val x ρ e = (evRaw x (ρ (.root n a)) A.v)′ +
      (A.logs.map fun cu ↦ ((cu.1 : ℚ) : E) * logDeriv (evRaw x (ρ (.root n a)) cu.2)).sum +
      (A.rs.map fun r ↦ (evRaw x (ρ (.root n a)) r.2.2)′ *
        (aeval (evRaw x (ρ (.root n a)) r.2.2) (toPoly r.1) /
          aeval (evRaw x (ρ (.root n a)) r.2.2) (toPoly r.2.1))).sum := by
  unfold radCert at h
  split at h
  · next n' a' c hu =>
    split_ifs at h with hN
    obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨A', hA, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    unfold antiCert at hA
    obtain ⟨A'', hA'', h2⟩ := Option.bind_eq_some_iff.mp hA
    split_ifs at h2 with hc
    obtain rfl := Option.some.inj h2
    unfold certRN at hc
    split_ifs at hc with hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩ := hok
    have hchk : antiCheckR n' (trim p') (ksOf (kumC n' (trim p')) t') A'' t' = true := by
      simp only [KumCert.run] at hc
      split_ifs at hc with h3
      exact h3
    have hsq : Squarefree (toPoly (trim p')) := squarefreeCheck_sound hsqc
    have htr' : trim (trim p') ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
    have hdeg : 0 < (toPoly (trim p')).natDegree := by
      have hL := length_trim htr'
      omega
    obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
    have hy : ρ (.root n' a') ^ n' = aeval x ((toPoly (trim p')).map (algebraMap ℚ Kc)) := by
      rw [aeval_map_algebraMap, toPoly_trim]
      exact (hR.1 n' a' (hmem _ (List.mem_singleton.mpr rfl))).trans (polyOf_val x ρ a' p' hp)
    have hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮ρ (.root n' a')⟯ := fun z ↦ by
      have hz : z ∈ adjoin Kc ({x} ∪ {ρ (.root n' a')} : Set E) :=
        gen_mono hG [.root n' a'] hsub _ (Or.inl rfl)
          (fun s hs ↦ Or.inr (by rw [List.mem_singleton.mp hs]; rfl)) z
      rw [← adjoin_adjoin_left] at hz
      exact hz
    obtain ⟨T, -, hTx, hTy, -⟩ := exists_mtower_of_raw hC hconst x (ρ (.root n' a')) hx n' hn
      (trim p') hsq hdeg hy hgen (ksOf (kumC n' (trim p')) t')
    have hid := antiCheckR_spec n' (trim p') A'' t' hchk T t'.nodesOf
    simp only [antiCheckR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨-, hv⟩, hlogs⟩, hrs⟩, -⟩ := hchk
    have hl : (A''.logs.map fun cu ↦
          ((cu.1 : ℚ) : E) * logDeriv (evE (kumC n' (trim p')) T t'.nodesOf cu.2)) =
        A''.logs.map fun cu ↦ ((cu.1 : ℚ) : E) * logDeriv (evRaw x (ρ (.root n' a')) cu.2) :=
      List.map_congr_left fun cu hcu ↦ by
        rw [evE_eq_evRaw T _ cu.2 (hlogs cu hcu).1, hTx, hTy]
    have hr' : (A''.rs.map fun r ↦ (evE (kumC n' (trim p')) T t'.nodesOf r.2.2)′ *
          (aeval (evE (kumC n' (trim p')) T t'.nodesOf r.2.2) (toPoly r.1) /
            aeval (evE (kumC n' (trim p')) T t'.nodesOf r.2.2) (toPoly r.2.1))) =
        A''.rs.map fun r ↦ (evRaw x (ρ (.root n' a')) r.2.2)′ *
          (aeval (evRaw x (ρ (.root n' a')) r.2.2) (toPoly r.1) /
            aeval (evRaw x (ρ (.root n' a')) r.2.2) (toPoly r.2.1)) :=
      List.map_congr_left fun r hr ↦ by
        rw [evE_eq_evRaw T _ r.2.2 (hrs r hr).1.1.1, hTx, hTy]
    rw [hl, hr', evE_eq_evRaw T _ t' hnf, evE_eq_evRaw T _ A''.v hv, hTx, hTy] at hid
    rw [← toEE_val x ρ (.root n' a') e t' ht]
    exact hid
  · cases h

end KA239

end Uni
