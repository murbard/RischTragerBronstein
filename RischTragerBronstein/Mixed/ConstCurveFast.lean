import RischTragerBronstein.Mixed.ConstPiece
import RischTragerBronstein.Mixed.TorsFast

/-!
# The constant-curve routes with the fast torsion oracle

The three routes that certify torsion by `torsOracleH` (`TorsHint.lean`), restated with
`torsOracleF` (`TorsFast.lean`: the principality tests modulo the primes through a checked
relation, the oracle of a component evaluated once). Every definition is the original one with
the oracle replaced, and is proved equal to it, so the specifications are the original ones:

* `uDecideCHFast = uDecideCH` (**`uDecideCHFast_eq`**, **`uDecideCHFast_spec`**): a square root
  over `exp x` with constant coefficients, poles at rational points (`UnifiedConstCurve.lean`);
* `uDecideCQ4Fast = uDecideCQ4` (**`uDecideCQ4Fast_spec`**): a quartic on its cubic model
  (`UnifiedBirat.lean`);
* `uDecideCNFast = uDecideCN` (**`uDecideCNFast_spec`**): irrational poles, one residue
  component at a time over its own subfield (`ConstPiece.lean`).
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

variable (M : CPoly ℚ) [Fact (Irreducible (toPoly M))]

/-- `torsSubN` with `torsOracleF`. -/
def torsSubNFast (f : CPoly ℚ) (n B np maxOrd : ℕ) (l : List (NF M × NF M × ℕ)) :
    Option (Option ℕ) :=
  let lf := l.filter fun q ↦ q.2.2 ≠ 0
  if lf.isEmpty then none else
  match PF.subField M (PF.coordsOfL l) with
  | none => none
  | some (M1, δ, co) =>
    if hM1 : Kron.irredQ M1 = true then
      haveI : Fact (Irreducible (toPoly M1)) := ⟨Kron.irredQ_sound M1 hM1⟩
      let l1 : List (NF M1 × NF M1 × ℕ) := (List.range lf.length).map fun i ↦
        (NFC.mk M1 (co.getD (2 * i) []), NFC.mk M1 (co.getD (2 * i + 1) []),
          (lf.getD i (0, 0, 0)).2.2)
      let f1 := liftK (K := NF M1) f
      if evalQK M1 δ = 0 ∧ lf = l1.map (fun q ↦ (evalQK q.1.1 δ, evalQK q.2.1.1 δ, q.2.2)) ∧
          (l1.map fun q ↦ (q.1, q.2.1)).Nodup ∧ squarefreeCheck f1 = true ∧
          Nat.Coprime n (f1.length - 1) then
        match torsOracleF (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 n)
            (PF.hintT (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 n) (primesBelow B)
              np maxOrd f1 n) f1 n l1 with
        | some none => some none
        | _ => none
      else none
    else none

theorem torsSubNFast_eq (f : CPoly ℚ) (n B np maxOrd : ℕ) :
    torsSubNFast M f n B np maxOrd = torsSubN M f n B np maxOrd := by
  funext l
  unfold torsSubNFast torsSubN
  simp only [torsOracleF_eq] <;> rfl

/-- `supPtsN` with `torsSubNFast`. -/
def supPtsNFast (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (rts ods : List (CPoly ℚ))
    (B np maxOrd : ℕ) : Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])
    letI : QCoords (NF M) := coordsOf M TU.1 TU.2
    superFrontPtsN (liftK (K := NF M) f) 2 (-1) (torsSubNFast M f 2 B np maxOrd)
      (fun _ ↦ rts.map (NFC.mk M)) (PF.nthL M ods) (A.map (liftK (K := NF M)))
      (liftK (K := NF M) D) (List.range (Kron.degC M))
  else false

theorem supPtsNFast_eq (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (rts ods : List (CPoly ℚ)) (B np maxOrd : ℕ) :
    supPtsNFast M f A D rts ods B np maxOrd = supPtsN M f A D rts ods B np maxOrd := by
  unfold supPtsNFast supPtsN
  simp only [torsSubNFast_eq] <;> rfl

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti

universe u

/-- `kumSupPtsH` with `supPtsFrontHF`. -/
def kumSupPtsHFast (M p : CPoly ℚ) (n : ℕ) (e : EE) (B np maxOrd : ℕ) : Option Bool :=
  (kumData n p e).bind fun AD ↦ supPtsFrontHF M p n AD.1 AD.2 B np maxOrd

theorem kumSupPtsHFast_eq : kumSupPtsHFast = kumSupPtsH := by
  funext M p n e B np maxOrd
  unfold kumSupPtsHFast kumSupPtsH
  simp only [supPtsFrontHF_eq]

/-- `certRNH` with `kumSupPtsHFast`. -/
def certRNHFast (B np maxOrd : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf then
    kumSupPtsHFast (ordField n p t) p n t B np maxOrd
  else none

theorem certRNHFast_eq (B np maxOrd : ℕ) : certRNHFast B np maxOrd = certRNH B np maxOrd := by
  funext n p t
  unfold certRNHFast certRNH
  rw [kumSupPtsHFast_eq]

/-- `certRNHF` with `kumSupPtsHFast`. -/
def certRNHFFast (B np maxOrd : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf then
    kumSupPtsHFast (poleField n p t) p n t B np maxOrd
  else none

theorem certRNHFFast_eq (B np maxOrd : ℕ) : certRNHFFast B np maxOrd = certRNHF B np maxOrd := by
  funext n p t
  unfold certRNHFFast certRNHF
  rw [kumSupPtsHFast_eq]

/-- `kumSupPtsN` with `supPtsNFast`. -/
def kumSupPtsNFast (p : CPoly ℚ) (e : EE) (cap B np maxOrd : ℕ) : Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    match PF.buildField cap p AD.2 with
    | some (M, rts, ods) =>
      if supPtsNFast M p AD.1 AD.2 rts ods B np maxOrd then some false else none
    | none => none

theorem kumSupPtsNFast_eq : kumSupPtsNFast = kumSupPtsN := by
  funext p e cap B np maxOrd
  unfold kumSupPtsNFast kumSupPtsN
  simp only [supPtsNFast_eq]
  refine congrArg (Option.bind (kumData 2 p e)) (funext fun AD ↦ ?_)
  rcases PF.buildField cap p AD.2 with _ | ⟨M, rts, ods⟩
  · rfl
  · rfl

/-- `certRNP` with `kumSupPtsNFast`. -/
def certRNPFast (cap B np maxOrd : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) then
    kumSupPtsNFast p t cap B np maxOrd
  else none

theorem certRNPFast_eq (cap B np maxOrd : ℕ) :
    certRNPFast cap B np maxOrd = certRNP cap B np maxOrd := by
  funext n p t
  unfold certRNPFast certRNP
  rw [kumSupPtsNFast_eq]

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front

/-- `uDecideSH` with `certRNHFast`. -/
def uDecideSHFast (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNHFast 40 4 400) e
  | _ => none

theorem uDecideSHFast_eq : uDecideSHFast = uDecideSH := by
  funext e
  unfold uDecideSHFast uDecideSH
  rw [certRNHFast_eq]
  rfl

/-- **`uDecideCH` with the fast oracle.** -/
def uDecideCHFast (e : UE) : Option Bool := uDecideE0G uDecideSHFast e

/-- **`uDecideCHFast` is `uDecideCH`.** -/
theorem uDecideCHFast_eq : uDecideCHFast = uDecideCH := by
  funext e
  unfold uDecideCHFast uDecideCH
  rw [uDecideSHFast_eq]

/-- `uDecideSHF` with `certRNHFFast`. -/
def uDecideSHFFast (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    ((Prep.rad n a).run (certRNHFFast 200 6 120) e).orElse fun _ ↦
      (Prep.rad n a).run (certRNHFFast 300 4 250) e
  | _ => none

theorem uDecideSHFFast_eq : uDecideSHFFast = uDecideSHF := by
  funext e
  unfold uDecideSHFFast uDecideSHF
  rw [certRNHFFast_eq, certRNHFFast_eq]
  rfl

/-- `uDecideQ4` with `uDecideSHFFast`. -/
def uDecideQ4Fast (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q ↦
      if ((toEE (.root 2 a) e).map (q4FieldOK (CPoly.trim q))).getD false then
        (Q4.quartProp (CPoly.trim q) (.root 2 a)).bind fun d ↦
          biratRun uDecideSHFFast (.root 2 a) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 e
      else none
  | _ => none

theorem uDecideQ4Fast_eq : uDecideQ4Fast = uDecideQ4 := by
  funext e
  unfold uDecideQ4Fast uDecideQ4
  rw [uDecideSHFFast_eq]
  rfl

/-- **`uDecideCQ4` with the fast oracle.** -/
def uDecideCQ4Fast (e : UE) : Option Bool := uDecideE0G uDecideQ4Fast e

theorem uDecideCQ4Fast_eq : uDecideCQ4Fast = uDecideCQ4 := by
  funext e
  unfold uDecideCQ4Fast uDecideCQ4
  rw [uDecideQ4Fast_eq]

/-- `uDecideSHN` with `certRNPFast`. -/
def uDecideSHNFast (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNPFast 8 400 12 400) e
  | _ => none

theorem uDecideSHNFast_eq : uDecideSHNFast = uDecideSHN := by
  funext e
  unfold uDecideSHNFast uDecideSHN
  rw [certRNPFast_eq]
  rfl

/-- `uDecideQ4N` with `uDecideSHNFast`. -/
def uDecideQ4NFast (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q ↦
      (Q4.quartProp (CPoly.trim q) (.root 2 a)).bind fun d ↦
        biratRun uDecideSHNFast (.root 2 a) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 e
  | _ => none

theorem uDecideQ4NFast_eq : uDecideQ4NFast = uDecideQ4N := by
  funext e
  unfold uDecideQ4NFast uDecideQ4N
  rw [uDecideSHNFast_eq]
  rfl

/-- **`uDecideCN` with the fast oracle.** -/
def uDecideCNFast (e : UE) : Option Bool :=
  uDecideE0G (fun e₀ ↦ (uDecideQ4NFast e₀).orElse fun _ ↦ uDecideSHNFast e₀) e

theorem uDecideCNFast_eq : uDecideCNFast = uDecideCN := by
  funext e
  unfold uDecideCNFast uDecideCN uDecideCN0
  rw [uDecideQ4NFast_eq, uDecideSHNFast_eq]

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideCHFast` is correct** (`uDecideCH_spec`). -/
theorem uDecideCHFast_spec (e : UE) (ans : Bool) (h : uDecideCHFast e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  rw [uDecideCHFast_eq] at h
  exact uDecideCH_spec e ans h hC hconst x ρ hx hR hG

/-- **`uDecideCQ4Fast` is correct** (`uDecideCQ4_spec`). -/
theorem uDecideCQ4Fast_spec (e : UE) (ans : Bool) (h : uDecideCQ4Fast e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  rw [uDecideCQ4Fast_eq] at h
  exact uDecideCQ4_spec e ans h hC hconst x ρ hx hR hG

/-- **`uDecideCNFast` is correct** (`uDecideCN_spec`; it answers only *not elementary*). -/
theorem uDecideCNFast_spec (e : UE) (ans : Bool) (h : uDecideCNFast e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  rw [uDecideCNFast_eq] at h
  exact uDecideCN_spec e ans h hC hconst x ρ hx hR hG

end Uni
