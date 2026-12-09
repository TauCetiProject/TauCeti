/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
public import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic
public import TauCeti.Topology.PathSpace.Moore.From

/-!
# The Moore-path replacement of a Hurewicz fibration

When `p : E → B` is a Hurewicz fibration, the inclusion `E → E'`, `e ↦ (e, const)`, into its
Moore-path replacement is a **fibre homotopy equivalence** over `B`
(`TauCeti.MooreReplacement.fiberHomotopyEquiv`), and so the fibre `F` of `p` over `b` is homotopy
equivalent to the fibre `F'` of the replacement
(`TauCeti.MooreReplacement.fiberHomotopyEquivFiber`).
So a map of Hurewicz fibrations covering a map of the bases, which restricts to a homotopy
equivalence of the fibres, induces a homotopy equivalence of the fibres of the replacements
(`TauCeti.MooreReplacement.Fiber.squareMapHomotopyEquiv`).
The fibre homotopy equivalence identifies each fibre of `p` with the corresponding fibre of the
replacement, `f ↦ (f, const)`, compatibly with the projections to `B`.  The hypothesis is the
homotopy lifting property with respect to `E'` itself, so the universe of test spaces is that of
`E'`.

The endpoint evaluation `P_{A→X} X → X` of the Moore paths starting in a subset `A` is the
Moore-path replacement of the inclusion `A → X`, up to a homeomorphism over `X`
(`TauCeti.MooreReplacement.homeomorphPathsFrom`), so it is a Hurewicz fibration
(`TauCeti.MoorePath.isHurewiczFibration_target`); for `A = {b}` this is the end point of the based
path space `P_b X` (`TauCeti.MoorePathFrom.isHurewiczFibration_endpoint`).

## Main definitions

* `TauCeti.MooreReplacement.homotopyInverse`: the homotopy inverse `E' → E` over `B`, for a
  Hurewicz fibration.
* `TauCeti.MooreReplacement.fiberHomotopyEquiv`: the fibre homotopy equivalence `E → E'`.
* `TauCeti.MooreReplacement.homeomorphPathsFrom`: `P_{A→X} X` as the replacement of `A → X`.

## Main results

* `TauCeti.MooreReplacement.fiberHomotopyEquivFiber`: `F ≃ₕ F'` for a Hurewicz fibration.
* `TauCeti.MooreReplacement.Fiber.squareMapHomotopyEquiv`: a map of Hurewicz fibrations that is a
  homotopy equivalence on the fibres induces a homotopy equivalence `F'_p ≃ₕ F'_{p'}` of the fibres
  of the replacements.
* `TauCeti.MoorePath.isHurewiczFibration_target`: the endpoint evaluation is a Hurewicz fibration.
* `TauCeti.MoorePathFrom.isHurewiczFibration_endpoint`: so is the end point of `P_b X`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 (after Dold and Kamps).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public noncomputable section

open scoped NNReal
open unitInterval ContinuousMap

universe w u v

namespace TauCeti

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

namespace MooreReplacement

/-- The homotopy of `B` traced by the paths of the pairs: `(s, (e, γ)) ↦ γ (s · γ.length)`. -/
def pathHomotopy (p : C(E, B)) : C(I × MooreReplacement p, B) :=
  ⟨fun y ↦ y.2.path (toNNReal y.1 * y.2.path.length),
    (continuous_path.comp continuous_snd).moorePath_eval ((toNNReal_continuous.comp
      continuous_fst).mul (MoorePath.continuous_length.comp (continuous_path.comp continuous_snd)))⟩

@[simp]
theorem pathHomotopy_apply {p : C(E, B)} (s : I) (x : MooreReplacement p) :
    pathHomotopy p (s, x) = x.path (toNNReal s * x.path.length) :=
  (rfl)

theorem pathHomotopy_zero {p : C(E, B)} (x : MooreReplacement p) :
    pathHomotopy p (0, x) = p (proj p x) := by
  rw [pathHomotopy_apply, toNNReal_zero, zero_mul, ← MoorePath.source_def, source_path,
    proj_apply]

/-- For a Hurewicz fibration `p`, the homotopy traced by each pair `(e, γ)` lifts from `e`. -/
theorem exists_liftedHomotopy {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p) :
    ∃ G : C(I × MooreReplacement p, E), p ∘ G = pathHomotopy p ∧ ∀ x, G (0, x) = proj p x :=
  hp.hasHomotopyLiftingProperty (MooreReplacement p) (proj p) (pathHomotopy p) pathHomotopy_zero

/-- For a Hurewicz fibration `p`, a lift from `e` of the homotopy `s ↦ γ (s · γ.length)` traced by
each pair `(e, γ)`. -/
def liftedHomotopy {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p) :
    C(I × MooreReplacement p, E) :=
  (exists_liftedHomotopy hp).choose

theorem apply_liftedHomotopy {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p)
    (y : I × MooreReplacement p) : p (liftedHomotopy hp y) = pathHomotopy p y :=
  congrFun (exists_liftedHomotopy hp).choose_spec.1 y

theorem liftedHomotopy_zero {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p)
    (x : MooreReplacement p) : liftedHomotopy hp (0, x) = x.point :=
  ((exists_liftedHomotopy hp).choose_spec.2 x).trans
    (proj_apply x)

/-- For a Hurewicz fibration `p`, the inverse `E' → E` over `B` of the inclusion: the end of the
lift of the path of each pair. -/
def homotopyInverse {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p) :
    C(MooreReplacement p, E) :=
  (liftedHomotopy hp).comp ⟨fun x ↦ (1, x), by fun_prop⟩

theorem homotopyInverse_apply {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p)
    (x : MooreReplacement p) : homotopyInverse hp x = liftedHomotopy hp (1, x) :=
  (rfl)

@[simp]
theorem apply_homotopyInverse {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p)
    (x : MooreReplacement p) : p (homotopyInverse hp x) = x.path.target := by
  rw [homotopyInverse_apply, apply_liftedHomotopy, pathHomotopy_apply, toNNReal_one, one_mul,
    MoorePath.target_def]

theorem source_drop_pathHomotopy {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p)
    (y : I × MooreReplacement p) :
    (y.2.path.drop (toNNReal y.1 * y.2.path.length)).source = p (liftedHomotopy hp y) := by
  rw [MoorePath.source_drop, apply_liftedHomotopy, pathHomotopy_apply]

/-- The vertical homotopy on `E` from the identity to `homotopyInverse ∘ incl`:
`(s, e) ↦ G (s, (e, const))`. -/
def leftHomotopy {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p) :
    HomotopyWith (.id E) ((homotopyInverse hp).comp (incl p)) fun f ↦ p.comp f = p where
  toFun y := liftedHomotopy hp (y.1, incl p y.2)
  continuous_toFun := (liftedHomotopy hp).continuous.comp
    (continuous_fst.prodMk ((incl p).continuous.comp continuous_snd))
  map_zero_left e := (liftedHomotopy_zero hp (incl p e)).trans (point_incl e)
  map_one_left _ := rfl
  prop' s := ContinuousMap.ext fun e ↦ by
    simp [apply_liftedHomotopy, pathHomotopy_apply]

/-- The vertical homotopy on `E'` from the identity to `incl ∘ homotopyInverse`:
`(s, (e, γ)) ↦ (G (s, (e, γ)), γ|[s · γ.length, γ.length])`. -/
def rightHomotopy {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p) :
    HomotopyWith (.id (MooreReplacement p)) ((incl p).comp (homotopyInverse hp))
      fun f ↦ (endpoint p).comp f = endpoint p where
  toFun y := mk (liftedHomotopy hp y) (y.2.path.drop (toNNReal y.1 * y.2.path.length))
    (source_drop_pathHomotopy hp y)
  continuous_toFun := continuous_mk (liftedHomotopy hp).continuous
    ((continuous_path.comp continuous_snd).moorePath_drop ((toNNReal_continuous.comp
      continuous_fst).mul (MoorePath.continuous_length.comp (continuous_path.comp
        continuous_snd)))) _
  map_zero_left x := ext (by simpa using liftedHomotopy_zero hp x) (by simp)
  map_one_left x := ext (by simp [homotopyInverse_apply]) (by simp)
  prop' s := ContinuousMap.ext fun x ↦ by simp

/-- **The inclusion of a Hurewicz fibration into its Moore-path replacement is a fibre homotopy
equivalence** over `B`, with inverse `homotopyInverse`. -/
def fiberHomotopyEquiv {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p) :
    FiberHomotopyEquiv p (endpoint p) where
  toFun := incl p
  invFun := homotopyInverse hp
  comp_toFun := endpoint_comp_incl p
  comp_invFun := ContinuousMap.ext fun x ↦ by simp
  left_inv := ⟨(leftHomotopy hp).symm⟩
  right_inv := ⟨(rightHomotopy hp).symm⟩

@[simp]
theorem fiberHomotopyEquiv_toFun {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p) :
    (fiberHomotopyEquiv hp).toFun = incl p :=
  (rfl)

@[simp]
theorem fiberHomotopyEquiv_invFun {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p) :
    (fiberHomotopyEquiv hp).invFun = homotopyInverse hp :=
  (rfl)

/-- For a Hurewicz fibration, the fibre over `b` is homotopy equivalent to the fibre `F'` of the
Moore-path replacement, by `f ↦ (f, const)`. -/
def fiberHomotopyEquivFiber {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p) (b : B) :
    HomotopyEquiv {e // p e = b} (Fiber p b) :=
  ((fiberHomotopyEquiv hp).fiber b).trans (Fiber.homeomorphEndpointFiber p b).symm.toHomotopyEquiv

theorem val_fiberHomotopyEquivFiber_apply {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p)
    (b : B) (f : {e // p e = b}) : (fiberHomotopyEquivFiber hp b f).val = incl p f := by
  rw [fiberHomotopyEquivFiber, HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
    Fiber.val_homeomorphEndpointFiber_symm_apply, FiberHomotopyEquiv.coe_fiber_apply,
    fiberHomotopyEquiv_toFun]

/-- The homotopy equivalence `F ≃ₕ F'` is the inclusion `f ↦ (f, const)` of the fibre. -/
@[simp]
theorem fiberHomotopyEquivFiber_apply {p : C(E, B)} (hp : IsHurewiczFibration.{max u v} p) (b : B)
    (f : {e // p e = b}) : fiberHomotopyEquivFiber hp b f = MooreLiftingFunction.fiberIncl p b f :=
  Fiber.ext <| by rw [val_fiberHomotopyEquivFiber_apply, MooreLiftingFunction.val_fiberIncl]

@[simp]
theorem coe_fiberHomotopyEquivFiber_symm_apply {p : C(E, B)}
    (hp : IsHurewiczFibration.{max u v} p) (b : B) (x : Fiber p b) :
    ((fiberHomotopyEquivFiber hp b).symm x : E) = homotopyInverse hp x.val := by
  rw [fiberHomotopyEquivFiber, HomotopyEquiv.symm_trans, HomotopyEquiv.trans_apply,
    ← Homeomorph.symm_toHomotopyEquiv, Homeomorph.symm_symm, Homeomorph.coe_toHomotopyEquiv,
    FiberHomotopyEquiv.coe_fiber_symm_apply, fiberHomotopyEquiv_invFun,
    Fiber.coe_homeomorphEndpointFiber_apply]

/-! ### Maps of fibres covering a map of the bases -/

section SquareMap

variable {E' : Type u} {B' : Type v} [TopologicalSpace E'] [TopologicalSpace B']

/-- For Hurewicz fibrations `p` and `p'`, a commutative square `p' ∘ h = g ∘ p` whose top map `h`
restricts to a homotopy equivalence `e` from the fibre of `p` over `b` to the fibre of `p'` over
`b' = g b` induces a **homotopy equivalence of the fibres of the Moore-path replacements**, with
forward map `Fiber.squareMap h g hsq hg`. -/
def Fiber.squareMapHomotopyEquiv {p : C(E, B)} {p' : C(E', B')}
    (hp : IsHurewiczFibration.{max u v} p) (hp' : IsHurewiczFibration.{max u v} p')
    (h : C(E, E')) (g : C(B, B'))
    (hsq : p'.comp h = g.comp p) {b : B} {b' : B'} (hg : g b = b')
    (e : {x // p x = b} ≃ₕ {x // p' x = b'}) (he : ∀ x, (e x : E') = h x) :
    Fiber p b ≃ₕ Fiber p' b' :=
  ((fiberHomotopyEquivFiber hp b).symm.trans (e.trans (fiberHomotopyEquivFiber hp' b'))).ofHomotopic
    (Fiber.squareMap h g hsq hg) <| by
      -- On the fibre of `p` the map of fibres is the composite of `e` and the inclusion of the
      -- fibre of `p'`: both send `x` to `(h x, const)`.
      have hsq' : (Fiber.squareMap h g hsq hg).comp (fiberHomotopyEquivFiber hp b).toFun =
          (fiberHomotopyEquivFiber hp' b').toFun.comp e.toFun := by
        ext x : 1
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, fiberHomotopyEquivFiber_apply,
          fiberHomotopyEquivFiber_apply, Fiber.squareMap_fiberIncl]
        exact congrArg _ (Subtype.ext (he x).symm)
      have := (Homotopic.refl (Fiber.squareMap h g hsq hg)).comp
        (fiberHomotopyEquivFiber hp b).right_inv
      rw [ContinuousMap.comp_id, ← ContinuousMap.comp_assoc, hsq'] at this
      exact this.symm

theorem Fiber.squareMapHomotopyEquiv_toFun {p : C(E, B)} {p' : C(E', B')}
    (hp : IsHurewiczFibration.{max u v} p) (hp' : IsHurewiczFibration.{max u v} p') (h : C(E, E'))
    (g : C(B, B')) (hsq : p'.comp h = g.comp p) {b : B} {b' : B'} (hg : g b = b')
    (e : {x // p x = b} ≃ₕ {x // p' x = b'}) (he : ∀ x, (e x : E') = h x) :
    (Fiber.squareMapHomotopyEquiv hp hp' h g hsq hg e he).toFun = Fiber.squareMap h g hsq hg :=
  HomotopyEquiv.ofHomotopic_toFun _ _ _

/-- The homotopy equivalence `Fiber.squareMapHomotopyEquiv` is the map of fibres
`Fiber.squareMap`. -/
@[simp]
theorem Fiber.coe_squareMapHomotopyEquiv {p : C(E, B)} {p' : C(E', B')}
    (hp : IsHurewiczFibration.{max u v} p) (hp' : IsHurewiczFibration.{max u v} p') (h : C(E, E'))
    (g : C(B, B')) (hsq : p'.comp h = g.comp p) {b : B} {b' : B'} (hg : g b = b')
    (e : {x // p x = b} ≃ₕ {x // p' x = b'}) (he : ∀ x, (e x : E') = h x) :
    ⇑(Fiber.squareMapHomotopyEquiv hp hp' h g hsq hg e he) = Fiber.squareMap h g hsq hg :=
  HomotopyEquiv.coe_ofHomotopic _ _ _

end SquareMap

/-! ### The endpoint evaluation -/

variable {X : Type u} [TopologicalSpace X]

theorem source_path_mem {A : Set X} (x : MooreReplacement (ContinuousMap.subtypeVal A)) :
    x.path.source ∈ A := by
  rw [source_path]
  exact x.point.property

/-- The Moore paths starting in `A` are the Moore-path replacement of the inclusion `A → X`. -/
def homeomorphPathsFrom (A : Set X) :
    MooreReplacement (ContinuousMap.subtypeVal A) ≃ₜ {γ : MoorePath X // γ.source ∈ A} where
  toFun x := ⟨x.path, source_path_mem x⟩
  invFun γ := mk ⟨γ.val.source, γ.property⟩ γ.val rfl
  left_inv x := ext (Subtype.ext (by simp)) (by simp)
  right_inv γ := Subtype.ext (path_mk _ _ _)
  continuous_toFun := continuous_path.subtype_mk _
  continuous_invFun := continuous_mk ((MoorePath.continuous_source.comp
    continuous_subtypeVal).subtype_mk _) continuous_subtypeVal _

@[simp]
theorem coe_homeomorphPathsFrom (A : Set X) (x : MooreReplacement (ContinuousMap.subtypeVal A)) :
    (homeomorphPathsFrom A x : MoorePath X) = x.path :=
  (rfl)

@[simp]
theorem path_homeomorphPathsFrom_symm (A : Set X) (γ : {γ : MoorePath X // γ.source ∈ A}) :
    ((homeomorphPathsFrom A).symm γ).path = γ.val :=
  path_mk _ _ _

end MooreReplacement

/-- The **endpoint evaluation** `P_{A→X} X → X` of the Moore paths starting in a subset `A` is a
Hurewicz fibration. -/
theorem MoorePath.isHurewiczFibration_target {X : Type u} [TopologicalSpace X] (A : Set X) :
    IsHurewiczFibration.{w} fun γ : {γ : MoorePath X // γ.source ∈ A} ↦ γ.val.target := by
  convert (MooreReplacement.isHurewiczFibration_endpoint.{w} _).comp_homeomorph
    (MooreReplacement.homeomorphPathsFrom A).symm using 1
  funext γ
  rw [Function.comp_apply, MooreReplacement.endpoint_apply,
    MooreReplacement.path_homeomorphPathsFrom_symm]

/-- The **end point** `P_b X → X` of the Moore paths starting at `b` is a Hurewicz fibration. -/
theorem MoorePathFrom.isHurewiczFibration_endpoint {X : Type u} [TopologicalSpace X] (b : X) :
    IsHurewiczFibration.{w} (MoorePathFrom.endpoint X b) := by
  have h : IsHurewiczFibration.{w} fun γ : MoorePathFrom X b ↦ γ.val.target :=
    MoorePath.isHurewiczFibration_target ({b} : Set X)
  convert h using 1
  funext γ
  exact (MoorePathFrom.endpoint_apply γ).trans
    (congrArg MoorePath.target (MoorePathFrom.toMoorePath_mk γ.val γ.property))

end TauCeti
