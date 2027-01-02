import RischTragerBronstein.CLI.Named298
import RischTragerBronstein.Mixed.ProdBranch
import RischTragerBronstein.Mixed.UnifiedRtX
import RischTragerBronstein.Mixed.UnifiedCstFold

/-!
# (a298) Products of two square roots made adjacent, by theorem; the readings under a named
hypothesis run as verified functions

The routes `a155ProdText`, `a165FreshText` of `CLI/Parse.lean` do not work on the expression of
the input as parsed but on `PE.a155Assoc` of it (`(u · √r) · √s` rewritten `u · (√r · √s)`), an
unproved rewriting of the tool. `Uni.assoc298` is the same rewriting of the arithmetic skeleton
of a `UE` (not inside the nodes), with its theorems: the value is the same in every field
(`Uni.val_assoc298`) and the nodes are the same (`Uni.nodes_assoc298`), so a decider run on the
rewritten tree is a correct decider of the typed tree (`A298D.assoc`). The hook compares
`Uni.assoc298` of the typed tree with the tree the route used, exactly; when `PE.a155Assoc`
rewrote inside a node the two differ and nothing is claimed.

`a298Pb_spec`, `a298ExpInv_spec`: `Uni.pbRun`, `Uni.expInvRun` of a decider of `A298D`; the
conclusion holds in the realizations that satisfy the named hypothesis (`Uni.ProdBranch`:
the product of the two roots is the term, true of the real principal roots,
`Uni.prodBranch_real`; `Uni.ExpInv`: `exp(−b) = 1/exp(b)`, true of the real exponential,
`Uni.expInv_real`), and the line printed says so.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Differential IntermediateField

namespace Uni

open UE

/-- **Two square roots of a product made adjacent** in the arithmetic skeleton of the
expression (the arguments of the nodes are not touched): `(u · √r) · √s ↦ u · (√r · √s)`,
`(−√r) · √s ↦ −(√r · √s)`. -/
def assoc298 : UE → UE
  | .add a b => .add (assoc298 a) (assoc298 b)
  | .mul (.mul u (.root 2 r)) (.root 2 s) => .mul (assoc298 u) (.mul (.root 2 r) (.root 2 s))
  | .mul (.neg (.root 2 r)) (.root 2 s) => .neg (.mul (.root 2 r) (.root 2 s))
  | .mul a b => .mul (assoc298 a) (assoc298 b)
  | .neg a => .neg (assoc298 a)
  | .inv a => .inv (assoc298 a)
  | e => e

/-- **The value is the same**, in every field and for all values of the nodes. -/
theorem val_assoc298 {E : Type*} [Field E] (x : E) (ρ : UE → E) (e : UE) :
    val x ρ (assoc298 e) = val x ρ e := by
  (induction e using assoc298.induct <;> simp_all [assoc298, UE.val]); ring

/-- **The nodes are the same.** -/
theorem nodes_assoc298 (e : UE) (n : UE) : n ∈ (assoc298 e).nodes ↔ n ∈ e.nodes := by
  induction e using assoc298.induct <;> simp_all [assoc298, UE.nodes, List.mem_append]

/-- A realization of the expression realizes the rewritten one. -/
theorem realizes_assoc298 {E : Type*} [Field E] [CharZero E] [Differential E] {x : E}
    {ρ : UE → E} {e : UE} (h : Realizes x ρ e) : Realizes x ρ (assoc298 e) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun n a hn ↦ h1 n a ((nodes_assoc298 e _).mp hn),
    fun a hn ↦ h2 a ((nodes_assoc298 e _).mp hn),
    fun a hn ↦ h3 a ((nodes_assoc298 e _).mp hn),
    fun a hn ↦ h4 a ((nodes_assoc298 e _).mp hn),
    fun c hn ↦ h5 c ((nodes_assoc298 e _).mp hn)⟩

/-- The field generated is the same. -/
theorem gen_assoc298 {E : Type*} [Field E] {Kc : Type*} [Field Kc] [Algebra Kc E] {x : E}
    {ρ : UE → E} {e : UE} (h : Gen Kc x ρ e) : Gen Kc x ρ (assoc298 e) := by
  have hs : {t | t ∈ (assoc298 e).nodes} = {t | t ∈ e.nodes} := by
    ext t
    exact nodes_assoc298 e t
  unfold Gen at h ⊢
  rw [hs]
  exact h

/-- **A correct decider run on the rewritten tree is a correct decider.** -/
theorem assoc298_ok {D : UE → Option Bool} (hD : UOK D) : UOK fun e ↦ D (assoc298 e) :=
  fun e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦ by
    have key := hD (assoc298 e) ans h K' F' hC hconst x ρ hx (realizes_assoc298 hR)
      (gen_assoc298 hG)
    rwa [val_assoc298] at key

end Uni

namespace RTB.CLI

open Uni Curves Curves.LT Curves.MT Curves.MT.Front Sup GenAnti Biquad

/-- The decider run on the tree with the products of two square roots made adjacent
(`Uni.assoc298`). -/
def A298D.assoc (d : A298D) : A298D :=
  ⟨fun e ↦ d.run (assoc298 e), d.name ++ " after Uni.assoc298 ((u*root r)*root s written " ++
    "u*(root r*root s) outside the nodes: Uni.assoc298_ok, the same value and the same nodes)",
    assoc298_ok d.ok⟩

/-- `Uni.uDecideRtX` with its search and certificate arguments. -/
def A298D.rtx (s : UE → (α : Type) → (UCert → Option α) → Option α)
    (c : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : A298D :=
  ⟨uDecideRtX s c, "(Uni.uDecideRtX search cert) (uDecideRtX_spec: for every search and " ++
    "certificate argument)",
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
      uDecideRtX_spec s c e ans h hC hconst x ρ hx hR hG⟩

/-- `Uni.aDecideCF` with its search and certificate arguments. -/
def A298D.cf (s : UE → (α : Type) → (UCert → Option α) → Option α)
    (c : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : A298D :=
  ⟨aDecideCF s c, "(Uni.aDecideCF search cert) (aDecideCF_spec: for every search and " ++
    "certificate argument)",
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
      aDecideCF_spec s c e ans h hC hconst x ρ hx hR hG⟩

/-- **`Uni.pbRun` of a decider of `A298D`, on the typed tree after `Uni.assoc298`**: the
decision for the typed tree in every realization in which the product of the two square roots
of the plan is its term (`Uni.ProdBranch`). -/
theorem a298Pb_spec (d : A298D) (pl : PBPlan) (e : UE) (ans : Bool)
    (h : pbRun d.run pl (assoc298 e) = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] [Differential K'] [Differential F']
    [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen K' x ρ e)
    (hB : ProdBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have key := pbRun_spec d.run d.ok pl (assoc298 e) ans h hC hconst x ρ hx
    (realizes_assoc298 hR) (gen_assoc298 hG) hB
  rwa [val_assoc298] at key

/-- **`Uni.expInvRun` of a decider of `A298D` on the typed tree**: the decision for the typed
tree in every realization in which `exp(−b) = 1/exp(b)` (`Uni.ExpInv`). -/
theorem a298ExpInv_spec (d : A298D) (b e : UE) (ans : Bool)
    (h : expInvRun d.run b e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] [Differential K'] [Differential F']
    [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen K' x ρ e)
    (hB : ExpInv x ρ b) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  expInvRun_spec d.run d.ok b e ans h hC hconst x ρ hx hR hG hB

/-- The line of a reading proved under a named hypothesis on the realization. -/
def a298HypProved (fn thm nm hyp : String) : String :=
  "[reading proved: the verdict is the value of " ++ fn ++ " of the decider " ++ nm ++
    " on the expression of the input as parsed (PE.toUE, constructor by constructor), " ++
    "computed again here and equal to the verdict printed (" ++ thm ++ "; the proof of " ++
    "Uni.UOK carried by RTB.CLI.A298D): it is the decision for the input in every " ++
    "differential field generated over its constants by x and values realizing its nodes " ++
    "in which " ++ hyp ++ "]"

end RTB.CLI
