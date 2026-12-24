/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.FiberwiseExtension
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Slant
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.PointIncidence

/-!
# The universal line of charge one

Let `G` be a group of gauge transformations of a space `X`, that is, a topological group with a
continuous homomorphism `u : G → C(X, U(1))`, and let `P → B` be a principal `G`-bundle, for
instance the bundle of irreducible configurations over the space `B` of their gauge equivalence
classes. The evaluations `ρ x g = u g x` at the points of `X` are characters of `G`
(`TauCeti.PrincipalBundle.evalCharacter`). They define a complex line bundle
`TauCeti.PrincipalBundle.UniversalLine P ρ hρ` over `X × B`, the **universal line of charge one**,
whose fibre over `(x, b)` is the quotient of `P b × ℂ` by

`(p • g, z) ∼ (p, ρ x g • z)`.

If a gauge transformation `g` acts on the left on `P` by `g • p = p • g⁻¹`, this is the relation
`(p, x, z) ∼ (g • p, x, u g x • z)`. Only the joint continuity of `(x, g) ↦ ρ x g` is used, so the
construction takes any such family of characters `ρ x : G →ₜ* U(1)`.

The group `G` does not act on `ℂ` by one character here, so the universal line is not an associated
bundle of `P`. It is the line of a principal `U(1)`-bundle over `X × B`,
`TauCeti.PrincipalBundle.UniversalCircle P ρ hρ`, the extension of the structure group of
`pr_B^* P` along the family `ρ` (`TauCeti.PrincipalBundle.FiberwiseExtend`).

* **Slices.** The restriction of the universal circle bundle to `{x₀} × B` is the extension of `P`
  along the character `ρ x₀` (`TauCeti.PrincipalBundle.UniversalCircle.sliceEquiv`), so `c₁(U)`
  restricts to `μ = c₁(P ×_{ρ x₀} ℂ)`, the class of the based line at `x₀`. Equivalently, the slant
  product of `c₁(U)` by the class of the point `x₀` is `μ`. If two points of `X` are joined by a
  path, their classes `μ` agree.
* **Twisting.** If `D ≃ pr_X^* E ⊗ U` for a line `E` over `X`, the slant product of `c₁(D)` by the
  class of a point is still `μ`.
* **Sections.** Maps `α x : P b → E x` with `α x (p • g) = (ρ x g)⁻¹ • α x p`, such as the
  `E`-component of a spinor evaluated at `x`, define a section of `pr_X^* E ⊗ U`, which vanishes
  exactly where `α` does.

## Main definitions

* `TauCeti.PrincipalBundle.evalCharacter`: the evaluation characters of a group of gauge
  transformations.
* `TauCeti.PrincipalBundle.UniversalCircle`, `TauCeti.PrincipalBundle.UniversalLine`: the universal
  circle bundle and the universal line.
* `TauCeti.PrincipalBundle.UniversalCircle.equivOfEquivariant`: the universal property.
* `TauCeti.PrincipalBundle.UniversalLine.mk`: the class `[x, p, z]`.
* `TauCeti.PrincipalBundle.UniversalLine.twistedSection`: the section of `pr_X^* E ⊗ U` given by an
  equivariant family of maps.

## Main results

* `TauCeti.PrincipalBundle.UniversalLine.mk_eq_mk_iff`,
  `TauCeti.PrincipalBundle.UniversalLine.isOpenQuotientMap_totalSpaceMk_mk`: the universal line is
  the quotient of `X × P × ℂ` by the relation above.
* `TauCeti.PrincipalBundle.UniversalCircle.pullbackEquiv`: naturality in `X` and in `P → B`.
* `TauCeti.PrincipalBundle.singularCohomologyMap_slice_firstChernClass_universalLine`,
  `TauCeti.PrincipalBundle.singularSlant_singularHomology₀Section_firstChernClass_universalLine`:
  the restriction of `c₁(U)` to a slice, and its slant product by a point.
* `TauCeti.PrincipalBundle.characterFirstChernClass_eq_of_joined`: independence of the point.
* `TauCeti.PrincipalBundle.UniversalLine.twistedSection_eq_zero_iff`,
  `TauCeti.PrincipalBundle.UniversalLine.continuous_twistedSection`: the zeros and the continuity
  of the section of `pr_X^* E ⊗ U` given by an equivariant family.

## References

* S. K. Donaldson, P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §5.1 (universal bundles and base-point fibrations).
* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module MulOpposite AlgebraicTopology Set Topology
open scoped TensorProduct TauCeti.ModuleTopology

namespace TauCeti.PrincipalBundle

section Evaluation

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]

/-- The **evaluation characters** of a group of gauge transformations: for a continuous homomorphism
`u : G →ₜ* C(X, U(1))` and a point `x` of `X`, the character `g ↦ u g x` of `G`. -/
def evalCharacter (u : G →ₜ* C(X, Circle)) (x : X) : G →ₜ* Circle where
  toFun g := u g x
  map_one' := by rw [map_one, one_apply]
  map_mul' g h := by rw [map_mul, mul_apply]
  continuous_toFun := (continuous_eval_const x).comp (map_continuous u)

/-- The evaluation character at `x` sends `g` to the value of `u g` at `x`. -/
@[simp]
theorem evalCharacter_apply (u : G →ₜ* C(X, Circle)) (x : X) (g : G) :
    evalCharacter u x g = u g x :=
  (rfl)

/-- Over a locally compact space, the evaluation characters are jointly continuous in the point and
the gauge transformation. -/
theorem continuous_evalCharacter [LocallyCompactPair X Circle] (u : G →ₜ* C(X, Circle)) :
    Continuous fun q : X × G ↦ evalCharacter u q.1 q.2 :=
  ContinuousEval.continuous_eval.comp
    (((map_continuous u).comp continuous_snd).prodMk continuous_fst)

end Evaluation

section Construction

variable {G X B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace B]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  (ρ : X → G →ₜ* Circle) (hρ : Continuous fun q : X × G ↦ ρ q.1 q.2)

/-- The **universal circle bundle** over `X × B` of a principal `G`-bundle `P` over `B` and a family
of characters `ρ x : G →ₜ* U(1)`, `x : X`, jointly continuous in `x` and the group element. It is
the extension of the pullback of `P` to `X × B` along the characters `ρ x` over `(x, b)`. -/
abbrev UniversalCircle : X × B → Type :=
  haveI := nonempty_fiber_of_nonempty G P
  FiberwiseExtend (⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) (fun q ↦ (ρ q.1 : G →* Circle))
    (hρ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

/-- The **universal line of charge one** over `X × B` of a principal `G`-bundle `P` over `B` and a
jointly continuous family of characters `ρ x : G →ₜ* U(1)`, `x : X`: the complex line bundle whose
fibre over `(x, b)` is the quotient of `P b × ℂ` by `(p • g, z) ∼ (p, ρ x g • z)`. -/
abbrev UniversalLine : X × B → Type :=
  AssociatedBundle Circle (UniversalCircle P ρ hρ) ℂ

namespace UniversalCircle

variable {P}

/-- The point `[x, p]` of the universal circle bundle over `(x, b)` given by a point `p` of `P`
over `b`. -/
def mk (x : X) {b : B} (p : P b) : UniversalCircle P ρ hρ (x, b) :=
  haveI := nonempty_fiber_of_nonempty G P
  FiberwiseExtend.mk (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) _ _ (b := (x, b)) p 1

/-- The points of the universal circle bundle over `(x, b)` transform by the character `ρ x`:
`[x, p • g] = [x, p] • ρ x g`. -/
@[simp]
theorem mk_smul (x : X) {b : B} (p : P b) (g : G) :
    mk ρ hρ x (op g • p) = op (ρ x g) • mk ρ hρ x p :=
  haveI := nonempty_fiber_of_nonempty G P
  FiberwiseExtend.mk_smul_one (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) _ _ (b := (x, b)) p g

variable {ρ} in
/-- The point `[x, p]` depends continuously on `x` and `p`. -/
theorem continuous_totalSpaceMk_mk {Y : Type*} [TopologicalSpace Y] {f : Y → X} {k : Y → B}
    {p : ∀ y, P (k y)} (hf : Continuous f) (hp : Continuous fun y ↦ TotalSpace.mk' G (k y) (p y)) :
    Continuous fun y ↦ TotalSpace.mk' Circle (E := UniversalCircle P ρ hρ) (f y, k y)
      (mk ρ hρ (f y) (p y)) :=
  haveI := nonempty_fiber_of_nonempty G P
  Continuous.totalSpaceMk_fiberwiseExtendMk (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P)
    (f := fun y ↦ (f y, k y)) (p := p) _
    (Bundle.Pullback.continuous_iff.2
      ⟨hf.prodMk ((FiberBundle.continuous_proj G P).comp hp), hp⟩) continuous_const

/-- **The universal property of the universal circle bundle.** Let `Q` be a principal
`U(1)`-bundle over `X × B`, with maps `φ x : P b → Q (x, b)` that are jointly continuous and
satisfy `φ x (p • g) = φ x p • ρ x g`. Then the universal circle bundle is equivalent to `Q`, by
the equivalence that sends `[x, p]` to `φ x p`. -/
def equivOfEquivariant {Q : X × B → Type*} [TopologicalSpace (TotalSpace Circle Q)]
    [∀ q, TopologicalSpace (Q q)] [FiberBundle Circle Q] [∀ q, MulAction Circleᵐᵒᵖ (Q q)]
    [PrincipalBundle Circle Q] (φ : ∀ x {b}, P b → Q (x, b))
    (hφ : ∀ x {b} (p : P b) (g : G), φ x (op g • p) = op (ρ x g) • φ x p)
    (hφc : Continuous fun y : X × TotalSpace G P ↦
      TotalSpace.mk' Circle (y.1, y.2.proj) (φ y.1 y.2.snd)) :
    PrincipalBundle.Equiv Circle (UniversalCircle P ρ hρ) Q :=
  haveI := nonempty_fiber_of_nonempty G P
  FiberwiseExtend.equivOfEquivariant (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P)
    (Q := Q) _ _ (fun q p ↦ φ q.1 p) (fun q p g ↦ hφ q.1 p g)
    (hφc.comp ((continuous_fst.comp (Pullback.continuous_proj G P _)).prodMk
      (Pullback.continuous_lift G P _)))

/-- The equivalence of the universal property sends `[x, p]` to `φ x p`. -/
@[simp]
theorem equivOfEquivariant_mk {Q : X × B → Type*} [TopologicalSpace (TotalSpace Circle Q)]
    [∀ q, TopologicalSpace (Q q)] [FiberBundle Circle Q] [∀ q, MulAction Circleᵐᵒᵖ (Q q)]
    [PrincipalBundle Circle Q] (φ : ∀ x {b}, P b → Q (x, b))
    (hφ : ∀ x {b} (p : P b) (g : G), φ x (op g • p) = op (ρ x g) • φ x p)
    (hφc : Continuous fun y : X × TotalSpace G P ↦
      TotalSpace.mk' Circle (y.1, y.2.proj) (φ y.1 y.2.snd)) (x : X) {b : B} (p : P b) :
    (equivOfEquivariant ρ hρ φ hφ hφc).toEquiv (x, b) (mk ρ hρ x p) = φ x p :=
  haveI := nonempty_fiber_of_nonempty G P
  (FiberwiseExtend.equivOfEquivariant_mk (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P)
    (Q := Q) _ _ (fun q p ↦ φ q.1 p) (fun q p g ↦ hφ q.1 p g) _ (b := (x, b)) p 1).trans
      (one_smul _ _)

/-- **Naturality of the universal circle bundle.** For continuous maps `f : X' → X` and
`k : B' → B`, the universal circle bundle of `k *ᵖ P` and the family `ρ ∘ f` is the pullback of
that of `P` and `ρ` along `f × k`. -/
def pullbackEquiv [∀ b, Nonempty (P b)] {X' B' : Type*} [TopologicalSpace X']
    [TopologicalSpace B'] (f : C(X', X)) (k : C(B', B)) :
    PrincipalBundle.Equiv Circle
      (UniversalCircle (⇑k *ᵖ P) (fun x ↦ ρ (f x)) (hρ.comp (f.continuous.prodMap continuous_id)))
      (⇑(f.prodMap k) *ᵖ (UniversalCircle P ρ hρ)) :=
  equivOfEquivariant (P := ⇑k *ᵖ P) (Q := ⇑(f.prodMap k) *ᵖ (UniversalCircle P ρ hρ)) _ _
    (fun x b p ↦ mk (P := P) (b := k b) ρ hρ (f x) p)
    (fun x b p g ↦ mk_smul (P := P) (b := k b) ρ hρ (f x) p g)
    (Bundle.Pullback.continuous_iff.2
      ⟨continuous_fst.prodMk ((Pullback.continuous_proj G P k).comp continuous_snd),
        continuous_totalSpaceMk_mk hρ (k := fun y : X' × TotalSpace G (⇑k *ᵖ P) ↦ k y.2.proj)
          (p := fun y ↦ y.2.snd) (f.continuous.comp continuous_fst)
          ((Pullback.continuous_lift G P k).comp continuous_snd)⟩)

/-- The naturality equivalence sends `[x, p]`, for `p` in the fibre of `P` over `k b`, to
`[f x, p]`. -/
@[simp]
theorem pullbackEquiv_mk [∀ b, Nonempty (P b)] {X' B' : Type*} [TopologicalSpace X']
    [TopologicalSpace B'] (f : C(X', X)) (k : C(B', B)) (x : X') {b : B'} (p : P (k b)) :
    (pullbackEquiv ρ hρ f k).toEquiv (x, b) (mk (P := ⇑k *ᵖ P) (fun x ↦ ρ (f x))
      (hρ.comp (f.continuous.prodMap continuous_id)) x p) = mk ρ hρ (f x) p :=
  equivOfEquivariant_mk (P := ⇑k *ᵖ P) (Q := ⇑(f.prodMap k) *ᵖ (UniversalCircle P ρ hρ)) _ _
    (fun x b p ↦ mk (P := P) (b := k b) ρ hρ (f x) p) _ _ x p

/-- The restriction of the universal circle bundle to the slice `{x₀} × B` receives the map
`p ↦ [x₀, p]`, which is continuous. -/
theorem continuous_totalSpaceMk_mk_slice (x₀ : X) :
    Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' Circle
      (E := ⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ
        (UniversalCircle P ρ hρ)) y.proj (mk ρ hρ x₀ y.snd) :=
  Bundle.Pullback.continuous_iff.2 ⟨FiberBundle.continuous_proj G P,
    continuous_totalSpaceMk_mk hρ continuous_const continuous_id⟩

/-- **The universal circle bundle over a slice.** Its restriction to `{x₀} × B` is the extension of
`P` along the character `ρ x₀`. -/
def sliceEquiv (x₀ : X) :
    PrincipalBundle.Equiv Circle (Extend P (ρ x₀ : G →* Circle) (map_continuous (ρ x₀)))
      (⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalCircle P ρ hρ)) :=
  Extend.principalEquivOfEquivariant
    (Q := ⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalCircle P ρ hρ))
    _ _ (fun _ p ↦ mk ρ hρ x₀ p) (fun _ p g ↦ mk_smul ρ hρ x₀ p g)
    (continuous_totalSpaceMk_mk_slice ρ hρ x₀)

/-- The identification of the universal circle bundle over a slice sends `[p, 1]` to `[x₀, p]`. -/
@[simp]
theorem sliceEquiv_inl (x₀ : X) {b : B} (p : P b) :
    (sliceEquiv ρ hρ x₀).toEquiv b (Extend.inl (ρ x₀ : G →* Circle) (map_continuous (ρ x₀)) p) =
      mk ρ hρ x₀ p :=
  have h := Extend.principalEquivOfEquivariant_toEquiv
    (Q := ⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalCircle P ρ hρ))
    (ρ x₀ : G →* Circle) (map_continuous (ρ x₀)) (fun _ p ↦ mk ρ hρ x₀ p)
    (fun _ p g ↦ mk_smul ρ hρ x₀ p g) (continuous_totalSpaceMk_mk_slice ρ hρ x₀)
  (DFunLike.congr_fun (congrFun h b) _).trans (Extend.equivOfEquivariant_inl
    (Q := ⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalCircle P ρ hρ))
    _ _ _ (fun _ p g ↦ mk_smul ρ hρ x₀ p g) p)

end UniversalCircle

namespace UniversalLine

variable {P}

/-- The class `[x, p, z]` in the fibre over `(x, b)` of the universal line, for a point `p` of `P`
over `b` and `z : ℂ`. -/
def mk (x : X) {b : B} (p : P b) (z : ℂ) : UniversalLine P ρ hρ (x, b) :=
  AssociatedBundle.mk Circle (UniversalCircle.mk ρ hρ x p) z

/-- The class `[x, p, z]` as a class of the line associated with the universal circle bundle. -/
theorem mk_def (x : X) {b : B} (p : P b) (z : ℂ) :
    mk ρ hρ x p z = AssociatedBundle.mk Circle (UniversalCircle.mk ρ hρ x p) z :=
  (rfl)

/-- **The gluing relation of the universal line**: `[x, p • g, z] = [x, p, ρ x g • z]`. -/
@[simp]
theorem mk_smul (x : X) {b : B} (p : P b) (g : G) (z : ℂ) :
    mk ρ hρ x (op g • p) z = mk ρ hρ x p (ρ x g • z) := by
  rw [mk_def, UniversalCircle.mk_smul, AssociatedBundle.mk_smul, mk_def]

/-- A point `p` of `P` over `b` identifies `ℂ` with the fibre of the universal line over `(x, b)`,
by `z ↦ [x, p, z]`. -/
def mkContinuousLinearEquiv (x : X) {b : B} (p : P b) : ℂ ≃L[ℂ] UniversalLine P ρ hρ (x, b) :=
  AssociatedBundle.mkContinuousLinearEquiv ℂ Circle (UniversalCircle.mk ρ hρ x p)

/-- The identification of `ℂ` with a fibre of the universal line is the class map. -/
@[simp]
theorem mkContinuousLinearEquiv_apply (x : X) {b : B} (p : P b) (z : ℂ) :
    mkContinuousLinearEquiv ρ hρ x p z = mk ρ hρ x p z :=
  AssociatedBundle.mkContinuousLinearEquiv_apply _ z

/-- The class `[x, p, z]` vanishes exactly when `z` does. -/
@[simp]
theorem mk_eq_zero_iff (x : X) {b : B} (p : P b) (z : ℂ) : mk ρ hρ x p z = 0 ↔ z = 0 :=
  AssociatedBundle.mk_eq_zero_iff _ z

variable {ρ hρ} in
/-- Two classes over `(x, b)` agree exactly when `(p, z)` and `(q, w)` are related by the element
`g` of `G` with `p • g = q`: `z = ρ x g • w`. -/
theorem mk_eq_mk_iff {x : X} {b : B} {p q : P b} {z w : ℂ} :
    mk ρ hρ x p z = mk ρ hρ x q w ↔ z = ρ x (division G p q) • w := by
  conv_lhs => rw [← smul_division (G := G) p q, mk_smul]
  exact (AssociatedBundle.mk_bijective _).injective.eq_iff

variable {ρ} in
/-- The class `[x, p, z]` depends continuously on `x`, `p` and `z`. -/
theorem continuous_totalSpaceMk_mk {Y : Type*} [TopologicalSpace Y] {f : Y → X} {k : Y → B}
    {p : ∀ y, P (k y)} {z : Y → ℂ} (hf : Continuous f)
    (hp : Continuous fun y ↦ TotalSpace.mk' G (k y) (p y)) (hz : Continuous z) :
    Continuous fun y ↦ TotalSpace.mk' ℂ (E := UniversalLine P ρ hρ) (f y, k y)
      (mk ρ hρ (f y) (p y) (z y)) :=
  (UniversalCircle.continuous_totalSpaceMk_mk hρ hf hp).totalSpaceMk_associatedBundleMk hz

variable (P) in
/-- **The universal line is the quotient of `X × P × ℂ`.** The map `(x, p, z) ↦ [x, p, z]` onto the
total space of the universal line is an open quotient map. So the total space has the quotient
topology for the relation `(x, p • g, z) ∼ (x, p, ρ x g • z)`. -/
theorem isOpenQuotientMap_totalSpaceMk_mk :
    IsOpenQuotientMap fun y : (X × TotalSpace G P) × ℂ ↦
      TotalSpace.mk' ℂ (E := UniversalLine P ρ hρ) (y.1.1, y.1.2.proj)
        (mk ρ hρ y.1.1 y.1.2.snd y.2) := by
  have := nonempty_fiber_of_nonempty G P
  -- The composite of the two quotient maps `(P × U(1)) × ℂ → circle bundle × ℂ → line`.
  have h := (AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk Circle (UniversalCircle P ρ hρ)
    ℂ).comp ((FiberwiseExtend.isOpenQuotientMap_totalSpaceMk_mk
      (⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) (fun q ↦ (ρ q.1 : G →* Circle))
      (hρ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMap .id)
  -- It factors through `((x, p), c, z) ↦ (x, p, c • z)`, because `[[x, p] • c, z] = [x, p, c • z]`.
  set s : (TotalSpace G (⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) × Circle) × ℂ →
      (X × TotalSpace G P) × ℂ :=
    fun y ↦ ((y.1.1.proj.1, Pullback.lift _ y.1.1), y.1.2 • y.2)
  have hs : Continuous s :=
    (((continuous_fst.comp (Pullback.continuous_proj G P _)).prodMk
      (Pullback.continuous_lift G P _)).comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).smul continuous_snd)
  have hs' : Function.Surjective s := fun y ↦
    ⟨((⟨(y.1.1, y.1.2.proj), y.1.2.snd⟩, 1), y.2), Prod.ext rfl (one_smul _ _)⟩
  have hmk (q : X × B) (p : (⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) q) (c : Circle) :
      op c • UniversalCircle.mk (P := P) (b := q.2) ρ hρ q.1 p = FiberwiseExtend.mk
        (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) (fun q ↦ (ρ q.1 : G →* Circle))
        (hρ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) p c :=
    (FiberwiseExtend.op_smul_mk (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) (b := q)
      (fun q ↦ (ρ q.1 : G →* Circle)) _ p 1 c).trans (by rw [one_mul])
  have hfac : IsOpenQuotientMap ((fun y : (X × TotalSpace G P) × ℂ ↦
      TotalSpace.mk' ℂ (E := UniversalLine P ρ hρ) (y.1.1, y.1.2.proj)
        (mk ρ hρ y.1.1 y.1.2.snd y.2)) ∘ s) := by
    convert h using 1
    exact funext fun ⟨⟨⟨q, p⟩, c⟩, z⟩ ↦ congrArg (TotalSpace.mk (E := UniversalLine P ρ hρ) q) <|
      (AssociatedBundle.mk_smul (UniversalCircle.mk (P := P) (b := q.2) ρ hρ q.1 p) c z).symm.trans
        <| congrArg (AssociatedBundle.mk Circle · z) (hmk q p c)
  exact ⟨hfac.surjective.of_comp, UniversalLine.continuous_totalSpaceMk_mk hρ
    (f := fun y : (X × TotalSpace G P) × ℂ ↦ y.1.1) (k := fun y ↦ y.1.2.proj)
    (p := fun y ↦ y.1.2.snd) (continuous_fst.comp continuous_fst)
    (continuous_snd.comp continuous_fst) continuous_snd, fun V hV ↦ by
      rw [← hs'.image_preimage V, ← image_comp]
      exact hfac.isOpenMap _ (hV.preimage hs)⟩

section Section

/-! ### Sections twisted by a bundle over `X` -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

/-- Opposite rotations of the two factors of a pure tensor cancel. -/
private theorem inv_smul_tmul_smul {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (c : Circle) (v : V) (w : W) : (c⁻¹ • v) ⊗ₜ[ℂ] (c • w) = v ⊗ₜ[ℂ] w := by
  rw [Circle.smul_def, Circle.smul_def, ← TensorProduct.smul_tmul, smul_smul, Circle.coe_inv,
    mul_inv_cancel₀ c.coe_ne_zero, one_smul]

/-- The section over `X × B` of `pr_X^* E ⊗ U`, for the universal line `U`, given by maps
`α x : P b → E x` with `α x (p • g) = (ρ x g)⁻¹ • α x p`: its value at `(x, b)` is
`α x p ⊗ [x, p, 1]` for every point `p` of `P` over `b`
(`TauCeti.PrincipalBundle.UniversalLine.twistedSection_eq`). -/
def twistedSection (α : ∀ x {b}, P b → E x) (q : X × B) :
    (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] UniversalLine P ρ hρ q :=
  (α q.1 ((FiberBundle.homeomorphAt G P q.2).symm 1) : (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q)
    ⊗ₜ mk ρ hρ q.1 ((FiberBundle.homeomorphAt G P q.2).symm 1) 1

variable {α : ∀ x {b}, P b → E x}
  (hα : ∀ x {b} (p : P b) (g : G), α x (op g • p) = (ρ x g)⁻¹ • α x p)

include hα in
/-- The section of `pr_X^* E ⊗ U` given by `α` is `α x p ⊗ [x, p, 1]` for every point `p` of `P`
over `b`. -/
theorem twistedSection_eq (x : X) {b : B} (p : P b) :
    twistedSection ρ hρ α (x, b) =
      (α x p : (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) (x, b)) ⊗ₜ[ℂ] mk ρ hρ x p 1 := by
  set p₀ := (FiberBundle.homeomorphAt G P b).symm 1
  have hp : op (division G p₀ p) • p₀ = p := smul_division p₀ p
  set c := ρ x (division G p₀ p)
  have h₁ : α x p = (c⁻¹ : Circle) • α x p₀ := by rw [← hp, hα]
  have h₂ : mk ρ hρ x p 1 = (c : Circle) • mk ρ hρ x p₀ 1 := by
    rw [← hp, mk_smul]
    exact (AssociatedBundle.mk_smul_scalar _ (c : ℂ) _)
  exact (inv_smul_tmul_smul c (α x p₀) _).symm.trans (congrArg₂ (fun v w ↦ v ⊗ₜ[ℂ] w) h₁ h₂).symm

include hα in
/-- The section of `pr_X^* E ⊗ U` given by `α` vanishes at `(x, b)` exactly when `α x p = 0` for a
point `p` of `P` over `b`. -/
theorem twistedSection_eq_zero_iff (x : X) {b : B} (p : P b) :
    twistedSection ρ hρ α (x, b) = 0 ↔ α x p = 0 := by
  rw [twistedSection_eq ρ hρ hα x p]
  have h₁ : mk ρ hρ x p 1 ≠ 0 := (mk_eq_zero_iff ρ hρ x p 1).not.2 one_ne_zero
  exact ⟨fun h ↦ by_contra fun h₀ ↦ tmul_ne_zero h₀ h₁ h, fun h ↦
    (congrArg (· ⊗ₜ[ℂ] mk ρ hρ x p 1) h).trans (TensorProduct.zero_tmul _ _)⟩

include hα in
/-- The section of `pr_X^* E ⊗ U` given by a jointly continuous `α` is continuous. -/
theorem continuous_twistedSection [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (hαc : Continuous fun y : X × TotalSpace G P ↦ TotalSpace.mk' F y.1 (α y.1 y.2.snd)) :
    Continuous fun q : X × B ↦ TotalSpace.mk' (ProjectiveTensor ℂ F ℂ)
      (E := fun q ↦ (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] UniversalLine P ρ hρ q) q
      (twistedSection ρ hρ α q) := by
  have hq : IsOpenQuotientMap (Prod.map id (π G P) : X × TotalSpace G P → X × B) :=
    .prodMap .id ⟨FiberBundle.surjective_proj G P, FiberBundle.continuous_proj G P,
      FiberBundle.isOpenMap_proj G P⟩
  have (x : X) : IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℂ F E x
  have (x : X) : ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F E x
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have h₁ : Continuous fun y : X × TotalSpace G P ↦
      TotalSpace.mk' F (E := ⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) (y.1, y.2.proj)
        (α y.1 y.2.snd) :=
    Bundle.Pullback.continuous_iff.2 ⟨hq.continuous, hαc⟩
  have h₂ := continuous_totalSpaceMk_mk hρ (P := P) (f := fun y : X × TotalSpace G P ↦ y.1)
    (k := fun y ↦ y.2.proj) (p := fun y ↦ y.2.snd) (z := fun _ ↦ 1) continuous_fst continuous_snd
    continuous_const
  exact (h₁.tmul_section (𝕜 := ℂ) h₂).congr fun y ↦ congrArg (TotalSpace.mk (y.1, y.2.proj))
    (twistedSection_eq ρ hρ hα y.1 y.2.snd).symm

end Section

end UniversalLine

end Construction

section FirstChernClass

variable {G X B : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  (ρ : X → G →ₜ* Circle) (hρ : Continuous fun q : X × G ↦ ρ q.1 q.2)

/-- **The universal line over a slice.** The first Chern class of the universal line restricts on
the slice `{x₀} × B` to the first Chern class of the line `P ×_{ρ x₀} ℂ` of the character
`ρ x₀`. -/
theorem singularCohomologyMap_slice_firstChernClass_universalLine (x₀ : X) :
    TopCat.singularCohomologyMap
        (TopCat.ofHom ((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B))) 2
        (firstChernClass ℂ (UniversalLine P ρ hρ)) =
      characterFirstChernClass P (ρ x₀) := by
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), ← lineFirstChernClass_pullback]
  exact (characterFirstChernClass_eq_of_equivariant P
    (⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalCircle P ρ hρ)) (ρ x₀)
    (fun _ p ↦ UniversalCircle.mk ρ hρ x₀ p) (fun _ p g ↦ UniversalCircle.mk_smul ρ hρ x₀ p g)
    (UniversalCircle.continuous_totalSpaceMk_mk_slice ρ hρ x₀)).symm

/-- The first Chern class of the restriction of the universal line to the slice `{x₀} × B` is that
of the line `P ×_{ρ x₀} ℂ` of the character `ρ x₀`. -/
theorem firstChernClass_pullback_slice_universalLine (x₀ : X) :
    firstChernClass ℂ
        (⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalLine P ρ hρ)) =
      characterFirstChernClass P (ρ x₀) := by
  rw [firstChernClass_pullback, singularCohomologyMap_slice_firstChernClass_universalLine]

variable {ρ} in
/-- **The point class does not depend on the point.** If `x₀` and `x₁` are joined by a path in `X`,
then the lines `P ×_{ρ x₀} ℂ` and `P ×_{ρ x₁} ℂ` over `B` have the same first Chern class. -/
theorem characterFirstChernClass_eq_of_joined {x₀ x₁ : X} (h : Joined x₀ x₁)
    (hρ : Continuous fun q : X × G ↦ ρ q.1 q.2) :
    characterFirstChernClass P (ρ x₀) = characterFirstChernClass P (ρ x₁) := by
  rw [← firstChernClass_pullback_slice_universalLine P ρ hρ x₀,
    ← firstChernClass_pullback_slice_universalLine P ρ hρ x₁]
  exact firstChernClass_pullback_prodMk_const_eq_of_joined h

section Slant

/- Slant products carry the `ℤ`-linear structure `ModuleCat.instLinear`, and first Chern classes
the structure `Linear.preadditiveIntLinear`; see
`TauCeti.singularSlant_singularHomology₀Section_firstChernClass`. -/
attribute [local instance 1100] ModuleCat.instLinear

variable {R : ModuleCat.{0} ℤ}

/-- **The point class of the universal line.** The slant product of the first Chern class of the
universal line by the class of a point `x₀` of `X` is the first Chern class of the line
`P ×_{ρ x₀} ℂ` over `B`. -/
theorem singularSlant_singularHomology₀Section_firstChernClass_universalLine
    (u : R ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) (x₀ : X) (r : R)
    (hu : ∀ s, u (r ⊗ₜ s) = s) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of B) u 0 2 2
        (zero_add 2) (singularHomology₀Section R x₀ r)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of B) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass ℂ (UniversalLine P ρ hρ))) =
      eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of B) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
        (characterFirstChernClass P (ρ x₀)) :=
  (singularSlant_singularHomology₀Section_firstChernClass u x₀ r hu).trans
    (congrArg _ (firstChernClass_pullback_slice_universalLine P ρ hρ x₀))

/-- **The point class of a twisted universal line.** Let `E` be a complex line bundle over `X`, and
let `D` be a line bundle over `X × B` isomorphic to `pr_X^* E ⊗ U`, for the universal line `U`.
Then the slant product of `c₁(D)` by the class of a point `x₀` of `X` is the first Chern class of
the line `P ×_{ρ x₀} ℂ` over `B`, with no contribution from `E`. -/
theorem singularSlant_singularHomology₀Section_firstChernClass_eq_of_fiberwise_universalLine
    {F F₁ : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
    {D : X × B → Type} [∀ q, AddCommGroup (D q)] [∀ q, Module ℂ (D q)]
    [∀ q, TopologicalSpace (D q)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
    [VectorBundle ℂ F D]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F₁ E)] [FiberBundle F₁ E] [VectorBundle ℂ F₁ E]
    (hF₁ : finrank ℂ F₁ = 1)
    {φ : ∀ q, D q ≃L[ℂ] (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] UniversalLine P ρ hρ q}
    (hφ : Continuous fun v : TotalSpace F D ↦ TotalSpace.mk' (ProjectiveTensor ℂ F₁ ℂ)
      (E := fun q ↦ (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] UniversalLine P ρ hρ q)
      v.proj (φ v.proj v.snd))
    (u : R ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) (x₀ : X) (r : R)
    (hu : ∀ s, u (r ⊗ₜ s) = s) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of B) u 0 2 2
        (zero_add 2) (singularHomology₀Section R x₀ r)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of B) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) =
      eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of B) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
        (characterFirstChernClass P (ρ x₀)) :=
  (singularSlant_singularHomology₀Section_firstChernClass_of_fiberwise
    hF₁ (finrank_self ℂ) hφ u x₀ r hu).trans
      (congrArg _ (firstChernClass_pullback_slice_universalLine P ρ hρ x₀))

end Slant

end FirstChernClass

end TauCeti.PrincipalBundle
