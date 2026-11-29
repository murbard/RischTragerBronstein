import RischTragerBronstein.Mixed.KYDecides

/-!
# Radicals with poles over an exponential: the Mordell–Weil relation case

`kyDecide` answers `none` when a component `D_f` of the residue divisor is not torsion while the
fibre over `t = 0` carries classes that are not torsion either (`Ψ` certified non-torsion). The
logarithmic part may then involve logarithms supported over `t = 0` and `∞` (their derivatives
are not seen by the residues, since `t′/t = η` lies in the base), so the question is whether
`N D_f + E₀` is principal for some `N ≥ 1` and some divisor `E₀` supported over `t = 0` — a
relation between given divisor classes, not a question about the whole Mordell–Weil group.

This file gives the search for such relations (`kyRelWit`): the points of `yⁿ = A` over
`Kₘ ⊗ N` above the poles (`kyAl`, `kyBe`) and above `t = 0` (`(0, ζᵏ γ₀/z)`, `kyZB`, with a
supplied `γ₀ ∈ N`, `γ₀ⁿ = κ = zⁿ A(0)`, checked), multiplicities `N · mult_f` and `a`
(`kyRMult`), and the linear-algebra witness `witW`; then `kyDecideRC` = `kyDecideC`, and when it
does not answer in the case `Ψ` not torsion, the parametric Risch equation with the columns of
the relation witnesses of every component (`kySolveRC`).
-/

open Polynomial CPoly CPoly.Kron Ramanujan

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

section Rel

variable (m n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
  (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (zN : CPoly ℚ)
  (gs : List (CPoly ℚ)) (z : LC m) (g0 : CPoly ℚ)

/-- The ordinates `ζᵏ γ₀ / z` of the points of `yⁿ = A` over `t = 0`. -/
def kyZB (k : ℕ) : NFM Fc m M :=
  ofQ Fc m M zN ^ k * (ofQ Fc m M g0 * (embM Fc m M (trC Fc m z))⁻¹)

/-- The abscissae of all points: over the poles (`i < r n`), then over `t = 0`. -/
def kyRAl (i : Fin (cs.length * n + n)) : NFM Fc m M :=
  if h : (i : ℕ) < cs.length * n then kyAl Fc ks m n M cs ⟨i, h⟩ else 0

/-- The ordinates of all points. -/
def kyRBe (i : Fin (cs.length * n + n)) : NFM Fc m M :=
  if h : (i : ℕ) < cs.length * n then kyBe Fc ks m n j M g A B kt l cs zN gs ⟨i, h⟩
  else kyZB Fc m M zN z g0 ((i : ℕ) - cs.length * n)

/-- The multiplicities: `N · mult_f` over the poles, `a` over `t = 0`. -/
def kyRMult (f N : ℕ) (a : List ℕ) (i : Fin (cs.length * n + n)) : ℕ :=
  if h : (i : ℕ) < cs.length * n then N * kyMult n j M zN gs cs.length f ⟨i, h⟩
  else a.getD ((i : ℕ) - cs.length * n) 0

/-- The witness of the relation `N D_f + ∑ aₖ (0, ζᵏγ₀/z) ∼ (deg) ∞`. -/
def kyRelWit1 (f N : ℕ) (a : List ℕ) : Option (BPoly (NFM Fc m M)) :=
  witW (kyFA Fc m M A) n ((kyFA Fc m M A).length - 1) (kyRAl Fc ks m n M cs)
    (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0) (kyRMult m n j M cs zN gs f N a) 1

/-- The first candidate `(N, a)` (`N ≥ 1`) of the list giving a relation witness. -/
def kyRelWit (cands : List (ℕ × List ℕ)) (f : ℕ) : Option (ℕ × List ℕ × BPoly (NFM Fc m M)) :=
  cands.findSome? fun c ↦
    if c.1 = 0 then none
    else (kyRelWit1 Fc ks m n j M g A B kt l cs zN gs z g0 f c.1 c.2).map fun W ↦ (c.1, c.2, W)

end Rel

/-- All vectors of length `k` with entries `≤ R`. -/
def natVecs (R : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range (R + 1)).flatMap fun x ↦ (natVecs R k).map (x :: ·)

/-- The candidates of the complete search: `1 ≤ N ≤ R`, `a ∈ {0, …, R}ⁿ`. -/
def kyRelCands (n R : ℕ) : List (ℕ × List ℕ) :=
  (List.range R).flatMap fun N ↦ (natVecs R n).map fun a ↦ (N + 1, a)

/-- The parametric Risch equation with the columns of the relation witnesses of all components
(`none` if a component has no relation witness among the candidates). -/
def kySolveRC (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (z : LC m) (g0 : CPoly ℚ)
    (cands : List (ℕ × List ℕ)) : Option Bool :=
  let comps := (List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)
  match (comps.map (kyRelWit Fc ks m n j M g A B kt l cs zN gs z g0 cands)).allSome with
  | none => none
  | some Wbs =>
    match (Wbs.map fun p ↦ kyColM Fc ks m n M A (MO Fc ks m).one j p.2.2).allSome with
    | none => none
    | some colss => some ((prdeC Fc ks lv (m + 1) (kpFr Fc ks m j n A)
        (((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) :: colss.flatten)).any
        fun r ↦ decide (r.1.getD 0 0 ≠ 0))

/-- **The relation branch**: the data accepted, `A(0) = κ/zⁿ`, `γ₀ⁿ = κ`, `Ψ` certified
non-torsion; then the relation witnesses of all components and the parametric equation. -/
def kyRelBranch (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0 : CPoly ℚ) (cands : List (ℕ × List ℕ)) : Option Bool :=
  if !(decide (1 < n) && decide (0 < j) && decide (j < n) && decide (Nat.Coprime j n)) then none
  else if cs.length = 0 then none
  else if !kxOK Fc ks m A B kt l cs then none
  else if !kyConst Fc ks m n j g A B kt l cs then none
  else if !kyFieldOK Fc ks m n j g A B kt l cs M zN gs then none
  else
    match krZ Fc ks lv m n A with
    | none => none
    | some z =>
      if kyKap Fc ks m n A z = 0 then none
      else if !decide (powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z]) then none
      else
        match kyTorsPsiC Fc ks m n M A zN z (kyKap Fc ks m n A z) cpf ps bound rs with
        | some none => kySolveRC Fc ks lv m n j g M zN gs A B kt l cs z g0 cands
        | _ => none

/-- **The decision with relations**: `kyDecideC`, then the relation branch with the first
candidate `γ₀ ∈ g0s` for which it answers. -/
def kyDecideRC (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) : Option Bool :=
  match kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs with
  | some b => some b
  | none => g0s.findSome? fun g0 ↦
      kyRelBranch Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0 cands

/-- `kyDecideRC` with certificates by search modulo `p`. -/
def kyDecideR (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) : Option Bool :=
  kyDecideRC Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ searchCert fK n) ps bound rs g0s cands

/-- `kyDecideRC` with local torsion certificates and the complete candidate list. -/
def kyDecideRL (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (R : ℕ) : Option Bool :=
  kyDecideRC Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n) ps bound rs g0s
    (kyRelCands n R)

end Curves.MT
