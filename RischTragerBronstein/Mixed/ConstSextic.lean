import RischTragerBronstein.Mixed.MumSextic
import RischTragerBronstein.Mixed.ConstPieceE
import RischTragerBronstein.Mixed.ConstTraceRoute

/-!
# Sextics with a rational Weierstrass point: every odd-degree route on the quintic model (a116)

a111 read a sextic `y² = q(v)` with a rational root `x₀` on its quintic model
`W² = X⁶ q(x₀ + 1/X)` (`X = 1/(v − x₀)`, `W = y X³`; `sexProp`, `biratRun`) and ran there only
a109's Mumford-pair decider `uDecideSHMu`. The same model serves every decider of odd degree with
a correctness theorem in the shape of `uDecideS_spec`:

* `sexRun D`: the model proposed (`sexProp`, untrusted), the identities checked by zero tests
  (`biratRun`), then `D` on the model; **`sexRun_spec`** for any correct `D`;
* `sexInner`: on the model, a108's rational pole by a trace (`uDecideSHT`; the pole `v = 0` of
  `g(v)/v` and the points at infinity of the sextic are rational poles of the model), then
  a101's full decision over the field of the poles (`uDecideSHE`, both answers);
  **`sexInner_spec`**. (a101's move, a99's two fields and a104's one pole at a time also apply on
  the model, but on the sample their failures cost seconds each, and the trace decided all of
  them first.)
* `uDecideC6X = uDecideE0G (sexRun sexInner)` (`g(exp x)` as `g(v)/v`), **`uDecideC6X_spec`**.

The residues at the two points at infinity of the sextic are those of the model above `X = 0`
(`W = ±√lc(q)`), a rational pole of the model, so the trace route applies to them.
-/

namespace Uni

open UE CPoly Curves.MT.Front Differential Sup

/-- **The quintic model of a sextic at a rational root, then `D`** (`sexProp`, `biratRun`). -/
def sexRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q0 ↦
      (sexProp (CPoly.trim q0) (.root 2 a)).bind fun md ↦
        biratRun D (.root 2 a) md.1 md.2.1 md.2.2.1 md.2.2.2.1 md.2.2.2.2 e
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`sexRun D` is correct** for every `D` correct in the shape of `uDecideS_spec`. -/
theorem sexRun_spec (D : UE → Option Bool)
    (hD : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : UE) (ans : Bool) (h : sexRun D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold sexRun at h
  split at h
  · obtain ⟨q0, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨md, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec D hD _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- The odd-degree deciders run on the model: the trace, then the full decision. -/
def sexInner (e : UE) : Option Bool := (uDecideSHT e).orElse fun _ ↦ uDecideSHE e

/-- **`sexInner` is correct.** -/
theorem sexInner_spec (e : UE) (ans : Bool) (h : sexInner e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold sexInner at h
  rcases orElse_some_T h with h | h
  · exact uDecideSHT_spec e ans h hC hconst x ρ hx hR hG
  · exact uDecideSHE_spec e ans h hC hconst x ρ hx hR hG

/-- **A sextic with constant coefficients and a rational root**: the quintic model, then the
odd-degree routes on it. -/
def uDecideS6X (e : UE) : Option Bool := sexRun sexInner e

theorem uDecideS6X_spec (e : UE) (ans : Bool) (h : uDecideS6X e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  sexRun_spec sexInner
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      sexInner_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

/-- **`g(exp x)` on a constant sextic curve with a rational root** (`g(v)/v`, `uDecideE0G`):
`uDecideSHE` on the model answers both ways, the others only *not elementary*. -/
def uDecideC6X (e : UE) : Option Bool := uDecideE0G uDecideS6X e

/-- **`uDecideC6X` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideC6X_spec (e : UE) (ans : Bool) (h : uDecideC6X e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideS6X
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideS6X_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
