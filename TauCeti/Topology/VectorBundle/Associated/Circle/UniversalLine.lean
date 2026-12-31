/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.FiberwiseExtension
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
public import TauCeti.Topology.VectorBundle.Associated.Equiv
public import TauCeti.Topology.VectorBundle.Associated.Pullback
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Slant
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.PointIncidence

/-!
# The universal line of charge one

Let `G` be a group of gauge transformations of a space `X`, that is, a topological group with a
continuous homomorphism `u : G → C(X, U(1))`, and let `P → B` be a principal `G`-bundle, for
instance the bundle of irreducible configurations over the space `B` of their gauge equivalence
classes. The evaluations `ρ x g = u g x` at the points of `X` are characters of `G`
(`ContinuousMonoidHom.evalAt`). If `X` is locally compact, they are jointly continuous in
`x` and `g` (`ContinuousMonoidHom.continuous_evalAt`), and they define a complex line bundle
`TauCeti.PrincipalBundle.UniversalLine P ρ hρ` over `X × B`, the **universal line of charge one**,
whose fibre over `(x, b)` is the quotient of `P b × ℂ` by

`(p • g, z) ∼ (p, ρ x g • z)`.

If a gauge transformation `g` acts on the left on `P` by `g • p = p • g⁻¹`, this is the relation
`(p, x, z) ∼ (g • p, x, u g x • z)`. The construction takes as hypothesis `hρ` the joint continuity
of `(x, g) ↦ ρ x g` and uses nothing else, so it applies to any family of characters
`ρ x : G →ₜ* U(1)` with this property, over any space `X`.

For a non-constant family the action of `G` on `ℂ` depends on `x`, so `TauCeti.AssociatedBundle`
and `TauCeti.PrincipalBundle.Extend`, which take a single action or homomorphism, do not apply
directly to `pr_B^* P`. The universal line is instead the line of a principal `U(1)`-bundle over
`X × B`, `TauCeti.PrincipalBundle.UniversalCircle P ρ hρ`, the extension of the structure group of
`pr_B^* P` along the family `ρ` (`TauCeti.PrincipalBundle.FiberwiseExtend`).

* **Slices.** The restriction of the universal circle bundle to `{x₀} × B` is the extension of `P`
  along the character `ρ x₀` (`TauCeti.PrincipalBundle.UniversalCircle.slicePrincipalEquiv`,
  `TauCeti.PrincipalBundle.UniversalLine.sliceContinuousLinearEquiv`), so `c₁(U)`
  restricts to `μ = c₁(P ×_{ρ x₀} ℂ)`, the class of the based line at `x₀`. Equivalently, the slant
  product of `c₁(U)` by the class of the point `x₀` is `μ`. If two points of `X` are joined by a
  path, their classes `μ` agree.
* **Twisting.** If `D ≃ pr_X^* E ⊗ U` for a line `E` over `X`, the slant product of `c₁(D)` by the
  class of a point is still `μ`.
* **Sections.** Maps `α x : P b → E x` with `α x (p • g) = (ρ x g)⁻¹ • α x p`, such as the
  `E`-component of a spinor evaluated at `x`, define a section of `pr_X^* E ⊗ U`, which vanishes
  exactly where `α` does.

## Main definitions

* `TauCeti.PrincipalBundle.UniversalCircle`, `TauCeti.PrincipalBundle.UniversalLine`: the universal
  circle bundle and the universal line.
* `TauCeti.PrincipalBundle.UniversalCircle.principalEquivOfEquivariant`: the universal property.
* `TauCeti.PrincipalBundle.UniversalLine.mk`: the class `[x, p, z]`.
* `TauCeti.PrincipalBundle.UniversalLine.twistedSection`: the section of `pr_X^* E ⊗ U` given by an
  equivariant family of maps.

## Main results

* `TauCeti.PrincipalBundle.UniversalLine.mk_eq_mk_iff`,
  `TauCeti.PrincipalBundle.UniversalLine.isOpenQuotientMap_totalSpaceMk_mk`: the universal line is
  the quotient of `X × P × ℂ` by the relation above.
* `TauCeti.PrincipalBundle.UniversalCircle.pullbackPrincipalEquiv`,
  `TauCeti.PrincipalBundle.UniversalLine.pullbackContinuousLinearEquiv`: naturality in `X` and in
  `P → B`.
* `TauCeti.PrincipalBundle.singularCohomologyMap_slice_firstChernClass_universalLine`,
  `TauCeti.PrincipalBundle.singularSlant_singularHomology₀Section_firstChernClass_universalLine`:
  the restriction of `c₁(U)` to a slice, and its slant product by a point.
* `TauCeti.PrincipalBundle.characterFirstChernClass_eq_of_joined`: independence of the point within
  a path component.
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

/-- The point `[x, p]` is the class `[p, 1]` of the extension of `pr_B^* P` along the family `ρ`;
the fibre of `pr_B^* P` over `(x, b)` is `P b`. -/
theorem mk_def (x : X) {b : B} (p : P b) :
    mk ρ hρ x p = (haveI := nonempty_fiber_of_nonempty G P
      FiberwiseExtend.mk (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) _ _ (b := (x, b)) p 1) :=
  (rfl)

/-- The points of the universal circle bundle over `(x, b)` transform by the character `ρ x`:
`[x, p • g] = [x, p] • ρ x g`. -/
@[simp]
theorem mk_smul (x : X) {b : B} (p : P b) (g : G) :
    mk ρ hρ x (op g • p) = op (ρ x g) • mk ρ hρ x p := by
  have := nonempty_fiber_of_nonempty G P
  rw [mk_def, mk_def]
  -- The fibre of `pr_B^* P` over `(x, b)` is by definition `P b`, so the transformation rule of
  -- the class `[p, 1]` of the fibrewise extension applies to `p`.
  exact FiberwiseExtend.mk_smul_one (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) _ _ (b := (x, b))
    p g

/-- The division of two points of the universal circle bundle over `(x, b)` is the value of the
character `ρ x` on the division of their points of `P`. -/
@[simp]
theorem division_mk (x : X) {b : B} (p q : P b) :
    division Circle (mk ρ hρ x p) (mk ρ hρ x q) = ρ x (division G p q) :=
  division_eq_iff.2 <| by rw [← mk_smul, smul_division]

/-- Two points `[x, p]` and `[x, q]` of the universal circle bundle agree exactly when the character
`ρ x` is trivial on the division of `p` and `q`. -/
theorem mk_eq_mk_iff {x : X} {b : B} {p q : P b} :
    mk ρ hρ x p = mk ρ hρ x q ↔ ρ x (division G p q) = 1 := by
  rw [← division_mk, division_eq_iff, op_one, one_smul]

variable {ρ} in
/-- The point `[x, p]` depends continuously on `x` and `p`. -/
theorem continuous_totalSpaceMk_mk {Y : Type*} [TopologicalSpace Y] {f : Y → X} {k : Y → B}
    {p : ∀ y, P (k y)} (hf : Continuous f) (hp : Continuous fun y ↦ TotalSpace.mk' G (k y) (p y)) :
    Continuous fun y ↦ TotalSpace.mk' Circle (E := UniversalCircle P ρ hρ) (f y, k y)
      (mk ρ hρ (f y) (p y)) :=
  haveI := nonempty_fiber_of_nonempty G P
  -- By `mk_def`, the points are the classes `[p y, 1]` over `(f y, k y)`.
  Continuous.totalSpaceMk_fiberwiseExtendMk (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P)
    (f := fun y ↦ (f y, k y)) (p := p) _
    (Bundle.Pullback.continuous_iff.2
      ⟨hf.prodMk ((FiberBundle.continuous_proj G P).comp hp), hp⟩) continuous_const

/-- **The universal property of the universal circle bundle.** Let `Q` be a principal
`U(1)`-bundle over `X × B`, with maps `φ x : P b → Q (x, b)` that are jointly continuous and
satisfy `φ x (p • g) = φ x p • ρ x g`. Then the universal circle bundle is equivalent to `Q`, by
the equivalence that sends `[x, p]` to `φ x p`. -/
def principalEquivOfEquivariant {Q : X × B → Type*} [TopologicalSpace (TotalSpace Circle Q)]
    [∀ q, TopologicalSpace (Q q)] [FiberBundle Circle Q] [∀ q, MulAction Circleᵐᵒᵖ (Q q)]
    [PrincipalBundle Circle Q] (φ : ∀ x {b}, P b → Q (x, b))
    (hφ : ∀ x {b} (p : P b) (g : G), φ x (op g • p) = op (ρ x g) • φ x p)
    (hφc : Continuous fun y : X × TotalSpace G P ↦
      TotalSpace.mk' Circle (y.1, y.2.proj) (φ y.1 y.2.snd)) :
    PrincipalBundle.Equiv Circle (UniversalCircle P ρ hρ) Q :=
  haveI := nonempty_fiber_of_nonempty G P
  FiberwiseExtend.principalEquivOfEquivariant (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P)
    (Q := Q) _ _ (fun q p ↦ φ q.1 p) (fun q p g ↦ hφ q.1 p g)
    (hφc.comp ((continuous_fst.comp (Pullback.continuous_proj G P _)).prodMk
      (Pullback.continuous_lift G P _)))

/-- The equivalence of the universal property sends `[x, p]` to `φ x p`. -/
@[simp]
theorem principalEquivOfEquivariant_mk {Q : X × B → Type*} [TopologicalSpace (TotalSpace Circle Q)]
    [∀ q, TopologicalSpace (Q q)] [FiberBundle Circle Q] [∀ q, MulAction Circleᵐᵒᵖ (Q q)]
    [PrincipalBundle Circle Q] (φ : ∀ x {b}, P b → Q (x, b))
    (hφ : ∀ x {b} (p : P b) (g : G), φ x (op g • p) = op (ρ x g) • φ x p)
    (hφc : Continuous fun y : X × TotalSpace G P ↦
      TotalSpace.mk' Circle (y.1, y.2.proj) (φ y.1 y.2.snd)) (x : X) {b : B} (p : P b) :
    (principalEquivOfEquivariant ρ hρ φ hφ hφc).toEquiv (x, b) (mk ρ hρ x p) = φ x p := by
  have := nonempty_fiber_of_nonempty G P
  rw [mk_def, principalEquivOfEquivariant]
  -- The fibre of `pr_B^* P` over `(x, b)` is by definition `P b`, so the class formula of the
  -- fibrewise extension applies to `p`.
  exact (FiberwiseExtend.principalEquivOfEquivariant_mk
    (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) (Q := Q) _ _ (fun q p ↦ φ q.1 p)
    (fun q p g ↦ hφ q.1 p g) _ (b := (x, b)) p 1).trans (one_smul _ _)

/-- An equivalence of principal `U(1)`-bundles from the universal circle bundle to `Q` that sends
`[x, p]` to `φ x p` is the equivalence of the universal property. -/
theorem principalEquivOfEquivariant_unique {Q : X × B → Type*}
    [TopologicalSpace (TotalSpace Circle Q)] [∀ q, TopologicalSpace (Q q)] [FiberBundle Circle Q]
    [∀ q, MulAction Circleᵐᵒᵖ (Q q)] [PrincipalBundle Circle Q] (φ : ∀ x {b}, P b → Q (x, b))
    (hφ : ∀ x {b} (p : P b) (g : G), φ x (op g • p) = op (ρ x g) • φ x p)
    (hφc : Continuous fun y : X × TotalSpace G P ↦
      TotalSpace.mk' Circle (y.1, y.2.proj) (φ y.1 y.2.snd))
    (ψ : PrincipalBundle.Equiv Circle (UniversalCircle P ρ hρ) Q)
    (hψ : ∀ x {b} (p : P b), ψ.toEquiv (x, b) (mk ρ hρ x p) = φ x p) :
    ψ = principalEquivOfEquivariant ρ hρ φ hφ hφc :=
  haveI := nonempty_fiber_of_nonempty G P
  -- By `mk_def`, `mk ρ hρ q.1 p` is the class `[p, 1]` of the fibrewise extension over
  -- `(q.1, q.2)`, which is `q`; so `hψ` is the hypothesis of the fibrewise universal property.
  FiberwiseExtend.principalEquivOfEquivariant_unique
    (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) (Q := Q) _ _ (fun q p ↦ φ q.1 p)
    (fun q p g ↦ hφ q.1 p g) _ ψ fun q p ↦ hψ q.1 (b := q.2) p

/-- **Naturality of the universal circle bundle.** For continuous maps `f : X' → X` and
`k : B' → B`, the universal circle bundle of `k *ᵖ P` and the family `ρ ∘ f` is the pullback of
that of `P` and `ρ` along `f × k`. -/
def pullbackPrincipalEquiv [∀ b, Nonempty (P b)] {X' B' : Type*} [TopologicalSpace X']
    [TopologicalSpace B'] (f : C(X', X)) (k : C(B', B)) :
    PrincipalBundle.Equiv Circle
      (UniversalCircle (⇑k *ᵖ P) (fun x ↦ ρ (f x)) (hρ.comp (f.continuous.prodMap continuous_id)))
      (⇑(f.prodMap k) *ᵖ (UniversalCircle P ρ hρ)) :=
  principalEquivOfEquivariant (P := ⇑k *ᵖ P) (Q := ⇑(f.prodMap k) *ᵖ (UniversalCircle P ρ hρ)) _ _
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
theorem pullbackPrincipalEquiv_mk [∀ b, Nonempty (P b)] {X' B' : Type*} [TopologicalSpace X']
    [TopologicalSpace B'] (f : C(X', X)) (k : C(B', B)) (x : X') {b : B'} (p : P (k b)) :
    (pullbackPrincipalEquiv ρ hρ f k).toEquiv (x, b) (mk (P := ⇑k *ᵖ P) (fun x ↦ ρ (f x))
      (hρ.comp (f.continuous.prodMap continuous_id)) x p) = mk ρ hρ (f x) p := by
  rw [pullbackPrincipalEquiv]
  -- The fibre of `k *ᵖ P` over `b` is by definition `P (k b)`, and the fibre of the pullback of
  -- the universal circle bundle along `f × k` over `(x, b)` is that over `(f x, k b)`.
  exact principalEquivOfEquivariant_mk (P := ⇑k *ᵖ P)
    (Q := ⇑(f.prodMap k) *ᵖ (UniversalCircle P ρ hρ)) _ _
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
def slicePrincipalEquiv (x₀ : X) :
    PrincipalBundle.Equiv Circle (Extend P (ρ x₀ : G →* Circle) (map_continuous (ρ x₀)))
      (⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalCircle P ρ hρ)) :=
  Extend.principalEquivOfEquivariant
    (Q := ⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalCircle P ρ hρ))
    _ _ (fun _ p ↦ mk ρ hρ x₀ p) (fun _ p g ↦ mk_smul ρ hρ x₀ p g)
    (continuous_totalSpaceMk_mk_slice ρ hρ x₀)

/-- The identification of the universal circle bundle over a slice sends `[p, 1]` to `[x₀, p]`. -/
@[simp]
theorem slicePrincipalEquiv_inl (x₀ : X) {b : B} (p : P b) :
    (slicePrincipalEquiv ρ hρ x₀).toEquiv b
      (Extend.inl (ρ x₀ : G →* Circle) (map_continuous (ρ x₀)) p) =
      mk ρ hρ x₀ p := by
  rw [slicePrincipalEquiv]
  -- The fibre of the pullback of the universal circle bundle along `b ↦ (x₀, b)` over `b` is by
  -- definition the fibre over `(x₀, b)`, which contains `[x₀, p]`. This identification keeps
  -- `rw` from matching, so the formula for the underlying fibre equivalences is applied by
  -- congruence instead.
  have h := Extend.principalEquivOfEquivariant_toEquiv
    (Q := ⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalCircle P ρ hρ))
    (ρ x₀ : G →* Circle) (map_continuous (ρ x₀)) (fun _ p ↦ mk ρ hρ x₀ p)
    (fun _ p g ↦ mk_smul ρ hρ x₀ p g) (continuous_totalSpaceMk_mk_slice ρ hρ x₀)
  exact (DFunLike.congr_fun (congrFun h b) _).trans (Extend.equivOfEquivariant_inl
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

/-- The classes `[x, p, z]` for a fixed point `p` are additive in `z`. -/
@[simp]
theorem mk_add (x : X) {b : B} (p : P b) (z w : ℂ) :
    mk ρ hρ x p (z + w) = mk ρ hρ x p z + mk ρ hρ x p w :=
  AssociatedBundle.mk_add _ z w

/-- The class `[x, p, 0]` is the zero of the fibre. -/
@[simp]
theorem mk_zero (x : X) {b : B} (p : P b) : mk ρ hρ x p 0 = 0 :=
  AssociatedBundle.mk_zero _

/-- The classes `[x, p, z]` for a fixed point `p` respect negation. -/
@[simp]
theorem mk_neg (x : X) {b : B} (p : P b) (z : ℂ) : mk ρ hρ x p (-z) = -mk ρ hρ x p z :=
  AssociatedBundle.mk_neg _ z

/-- The classes `[x, p, z]` for a fixed point `p` are `ℂ`-linear in `z`. As `r • z` is `r * z`,
this is not a `simp` lemma; `TauCeti.PrincipalBundle.UniversalLine.mkContinuousLinearEquiv` bundles
the linearity. -/
theorem mk_smul_scalar (x : X) {b : B} (p : P b) (r z : ℂ) :
    mk ρ hρ x p (r • z) = r • mk ρ hρ x p z :=
  AssociatedBundle.mk_smul_scalar _ r z

/-- For a fixed point `p` of `P` over `b`, the map `z ↦ [x, p, z]` is a bijection from `ℂ` onto the
fibre of the universal line over `(x, b)`. -/
theorem mk_bijective (x : X) {b : B} (p : P b) : Function.Bijective (mk ρ hρ x p) :=
  AssociatedBundle.mk_bijective _

variable {ρ hρ} in
/-- Every point of the universal line over `(x, b)` is a class `[x, p, z]`. -/
theorem exists_mk {x : X} {b : B} (v : UniversalLine P ρ hρ (x, b)) :
    ∃ (p : P b) (z : ℂ), mk ρ hρ x p z = v :=
  haveI := nonempty_fiber_of_nonempty G P
  let p := Classical.arbitrary (P b)
  ⟨p, (mk_bijective ρ hρ x p).2 v⟩

variable {ρ hρ} in
/-- Two classes over `(x, b)` agree exactly when `(p, z)` and `(q, w)` are related by the element
`g` of `G` with `p • g = q`: `z = ρ x g • w`. -/
theorem mk_eq_mk_iff {x : X} {b : B} {p q : P b} {z w : ℂ} :
    mk ρ hρ x p z = mk ρ hρ x q w ↔ z = ρ x (division G p q) • w := by
  conv_lhs => rw [← smul_division (G := G) p q, mk_smul]
  exact (mk_bijective ρ hρ x p).injective.eq_iff

/-- The inverse of the identification of `ℂ` with a fibre given by `p` reads the class `[x, q, z]`
as `ρ x g • z`, where `g` is the element of `G` with `p • g = q`. -/
@[simp]
theorem mkContinuousLinearEquiv_symm_apply_mk (x : X) {b : B} (p q : P b) (z : ℂ) :
    (mkContinuousLinearEquiv ρ hρ x p).symm (mk ρ hρ x q z) = ρ x (division G p q) • z :=
  (mkContinuousLinearEquiv ρ hρ x p).symm_apply_eq.2 <| by
    rw [mkContinuousLinearEquiv_apply]
    exact (mk_eq_mk_iff.2 rfl).symm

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
    -- By `UniversalCircle.mk_def`, `UniversalCircle.mk q.1 p` is the class `[p, 1]` over `q`.
    (FiberwiseExtend.op_smul_mk (P := ⇑(ContinuousMap.snd : C(X × B, B)) *ᵖ P) (b := q)
      (fun q ↦ (ρ q.1 : G →* Circle)) _ p 1 c).trans (by rw [one_mul])
  have hfac : IsOpenQuotientMap ((fun y : (X × TotalSpace G P) × ℂ ↦
      TotalSpace.mk' ℂ (E := UniversalLine P ρ hρ) (y.1.1, y.1.2.proj)
        (mk ρ hρ y.1.1 y.1.2.snd y.2)) ∘ s) := by
    convert h using 1
    exact funext fun ⟨⟨⟨q, p⟩, c⟩, z⟩ ↦ congrArg (TotalSpace.mk (E := UniversalLine P ρ hρ) q) <|
      (AssociatedBundle.mk_smul (UniversalCircle.mk (P := P) (b := q.2) ρ hρ q.1 p) c z).symm.trans
        <| congrArg (AssociatedBundle.mk Circle · z) (hmk q p c)
  exact hfac.of_comp hs hs' (UniversalLine.continuous_totalSpaceMk_mk hρ
    (f := fun y : (X × TotalSpace G P) × ℂ ↦ y.1.1) (k := fun y ↦ y.1.2.proj)
    (p := fun y ↦ y.1.2.snd) (continuous_fst.comp continuous_fst)
    (continuous_snd.comp continuous_fst) continuous_snd)

section Naturality

/-! ### Naturality and slices -/

variable [∀ b, Nonempty (P b)] {X' B' : Type*} [TopologicalSpace X'] [TopologicalSpace B']
  (f : C(X', X)) (k : C(B', B))

/-- **Naturality of the universal line.** For continuous maps `f : X' → X` and `k : B' → B`, the
universal line of `k *ᵖ P` and the family `ρ ∘ f` is the pullback of that of `P` and `ρ` along
`f × k`, by `[x, p, z] ↦ [f x, p, z]`. It is the line of
`TauCeti.PrincipalBundle.UniversalCircle.pullbackPrincipalEquiv`. -/
def pullbackContinuousLinearEquiv (q : X' × B') :
    UniversalLine (⇑k *ᵖ P) (fun x ↦ ρ (f x)) (hρ.comp (f.continuous.prodMap continuous_id)) q ≃L[ℂ]
      (⇑(f.prodMap k) *ᵖ (UniversalLine P ρ hρ)) q :=
  ((UniversalCircle.pullbackPrincipalEquiv ρ hρ f k).associatedContinuousLinearEquiv ℂ ℂ q).trans
    (AssociatedBundle.pullbackContinuousLinearEquiv ℂ (f.prodMap k) q)

/-- The naturality equivalence of the universal line sends `[x, p, z]`, for `p` in the fibre of `P`
over `k b`, to `[f x, p, z]`. -/
@[simp]
theorem pullbackContinuousLinearEquiv_mk (x : X') {b : B'} (p : P (k b)) (z : ℂ) :
    pullbackContinuousLinearEquiv ρ hρ f k (x, b)
        (mk (P := ⇑k *ᵖ P) (fun x ↦ ρ (f x)) (hρ.comp (f.continuous.prodMap continuous_id)) x p z) =
      mk ρ hρ (f x) p z := by
  rw [pullbackContinuousLinearEquiv, ContinuousLinearEquiv.trans_apply]
  -- By `mk_def`, the class is `[[x, p], z]`; `rw` cannot see `p : P (k b)` in the fibre of
  -- `k *ᵖ P` over `b`, so the class formula of the line of an equivalence is applied with
  -- `Eq.trans`.
  refine (congrArg _ (PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk _
    (UniversalCircle.mk (P := ⇑k *ᵖ P) (fun x ↦ ρ (f x))
      (hρ.comp (f.continuous.prodMap continuous_id)) x p) z)).trans ?_
  rw [UniversalCircle.pullbackPrincipalEquiv_mk]
  -- The fibre of the pullback along `f × k` over `(x, b)` is by definition the fibre over
  -- `(f x, k b)`, which contains `[f x, p]`.
  exact (AssociatedBundle.pullbackContinuousLinearEquiv_mk _ _ _ z).trans
    (mk_def ρ hρ (f x) p z).symm

/-- The naturality equivalence of the universal line is continuous on total spaces. -/
theorem continuous_pullbackContinuousLinearEquiv :
    Continuous fun v : TotalSpace ℂ
        (UniversalLine (⇑k *ᵖ P) (fun x ↦ ρ (f x)) (hρ.comp (f.continuous.prodMap continuous_id))) ↦
      TotalSpace.mk' ℂ (E := ⇑(f.prodMap k) *ᵖ (UniversalLine P ρ hρ)) v.proj
        (pullbackContinuousLinearEquiv ρ hρ f k v.proj v.snd) := by
  unfold pullbackContinuousLinearEquiv
  exact (AssociatedBundle.continuous_pullbackContinuousLinearEquiv ℂ _).comp
    (PrincipalBundle.Equiv.continuous_associatedContinuousLinearEquiv _)

omit [∀ b, Nonempty (P b)] in
/-- **The universal line over a slice.** Its restriction to `{x₀} × B` is the line of the extension
of `P` along the character `ρ x₀`, by `[[p, 1], z] ↦ [x₀, p, z]`. It is the line of
`TauCeti.PrincipalBundle.UniversalCircle.slicePrincipalEquiv`. -/
def sliceContinuousLinearEquiv (x₀ : X) (b : B) :
    AssociatedBundle Circle (Extend P (ρ x₀ : G →* Circle) (map_continuous (ρ x₀))) ℂ b ≃L[ℂ]
      (⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalLine P ρ hρ)) b :=
  ((UniversalCircle.slicePrincipalEquiv ρ hρ x₀).associatedContinuousLinearEquiv ℂ ℂ b).trans
    (AssociatedBundle.pullbackContinuousLinearEquiv ℂ
      ((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) b)

omit [∀ b, Nonempty (P b)] in
/-- The identification of the universal line over a slice sends `[[p, 1], z]` to `[x₀, p, z]`. -/
@[simp]
theorem sliceContinuousLinearEquiv_mk_inl (x₀ : X) {b : B} (p : P b) (z : ℂ) :
    sliceContinuousLinearEquiv ρ hρ x₀ b
        (AssociatedBundle.mk Circle
          (Extend.inl (ρ x₀ : G →* Circle) (map_continuous (ρ x₀)) p) z) =
      mk ρ hρ x₀ p z := by
  rw [sliceContinuousLinearEquiv, ContinuousLinearEquiv.trans_apply,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    UniversalCircle.slicePrincipalEquiv_inl]
  -- The fibre of the pullback along `b ↦ (x₀, b)` over `b` is by definition the fibre over
  -- `(x₀, b)`.
  refine (AssociatedBundle.pullbackContinuousLinearEquiv_mk _ _ _ z).trans ?_
  -- The class `[[x₀, p], z]` of the line over `(x₀, b)` is `[x₀, p, z]` by `mk_def`.
  exact (mk_def ρ hρ x₀ p z).symm

omit [∀ b, Nonempty (P b)] in
/-- The identification of the universal line over a slice is continuous on total spaces. -/
theorem continuous_sliceContinuousLinearEquiv (x₀ : X) :
    Continuous fun v : TotalSpace ℂ
        (AssociatedBundle Circle (Extend P (ρ x₀ : G →* Circle) (map_continuous (ρ x₀))) ℂ) ↦
      TotalSpace.mk' ℂ
        (E := ⇑((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) *ᵖ (UniversalLine P ρ hρ))
        v.proj (sliceContinuousLinearEquiv ρ hρ x₀ v.proj v.snd) := by
  unfold sliceContinuousLinearEquiv
  exact (AssociatedBundle.continuous_pullbackContinuousLinearEquiv ℂ _).comp
    (PrincipalBundle.Equiv.continuous_associatedContinuousLinearEquiv _)

end Naturality

section Section

/-! ### Sections twisted by a bundle over `X` -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

/-- The section over `X × B` of `pr_X^* E ⊗ U`, for the universal line `U`, given by maps
`α x : P b → E x` with `α x (p • g) = (ρ x g)⁻¹ • α x p`: its value at `(x, b)` is
`α x p ⊗ [x, p, 1]` for every point `p` of `P` over `b`
(`TauCeti.PrincipalBundle.UniversalLine.twistedSection_eq`). -/
def twistedSection (α : ∀ x {b}, P b → E x) (q : X × B) :
    (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] UniversalLine P ρ hρ q :=
  (α q.1 ((FiberBundle.homeomorphAt G P q.2).symm 1) : (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q)
    ⊗ₜ mk ρ hρ q.1 ((FiberBundle.homeomorphAt G P q.2).symm 1) 1

/-- The section of `pr_X^* E ⊗ U` given by `α`, read in the point of `P` over `b` with coordinate
`1` in the preferred chart; the fibre of `pr_X^* E` over `(x, b)` is `E x`. -/
theorem twistedSection_def (α : ∀ x {b}, P b → E x) (q : X × B) :
    twistedSection ρ hρ α q =
      (α q.1 ((FiberBundle.homeomorphAt G P q.2).symm 1) :
        (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q) ⊗ₜ
        mk ρ hρ q.1 ((FiberBundle.homeomorphAt G P q.2).symm 1) 1 :=
  (rfl)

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
  have h₂ : mk ρ hρ x p 1 = (c : ℂ) • mk ρ hρ x p₀ 1 := by
    rw [← hp, mk_smul, Circle.smul_def, mk_smul_scalar]
  -- Opposite rotations of the two factors cancel; the fibre of `pr_X^* E` over `(x, b)` is `E x`.
  rw [twistedSection_def, h₁, h₂, Circle.smul_def, TensorProduct.smul_tmul, smul_smul,
    Circle.coe_inv, inv_mul_cancel₀ c.coe_ne_zero, one_smul]
  -- `twistedSection_def` at `(x, b)` reads the point of `P` with coordinate `1` over `b`, which is
  -- `p₀`.
  rfl

include hα in
/-- The section of `pr_X^* E ⊗ U` given by `α` vanishes at `(x, b)` exactly when `α x p = 0` for a
point `p` of `P` over `b`. -/
theorem twistedSection_eq_zero_iff (x : X) {b : B} (p : P b) :
    twistedSection ρ hρ α (x, b) = 0 ↔ α x p = 0 := by
  rw [twistedSection_eq ρ hρ hα x p]
  have h₁ : mk ρ hρ x p 1 ≠ 0 := (mk_eq_zero_iff ρ hρ x p 1).not.2 one_ne_zero
  -- The fibre of `pr_X^* E` over `(x, b)` is by definition `E x`, with the same zero, so the
  -- equations `α x p = 0` in `E x` apply to the left factor of the tensor product.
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

include hα in
/-- **Local frames of `pr_X^* E ⊗ U`.** Let `p` be a local section of `P`, continuous at `b`, and
`e` a local section of `pr_X^* E`, continuous and nonzero at `q = (x, b)`. Then `e ⊗ [x, p, 1]` is
continuous and nonzero at `q`, and if `α x (p b) = c • e q`, the section of `pr_X^* E ⊗ U` given by
`α` is `c` times this frame at `q`. -/
theorem continuousAt_tmul_mk_and_ne_zero_and_twistedSection_eq_smul
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℂ F E] {p : ∀ b, P b} {e : ∀ q : X × B, E q.1} {q : X × B} {c : ℂ}
    (hp : ContinuousAt (fun b ↦ TotalSpace.mk' G b (p b)) q.2)
    (he : ContinuousAt (fun q : X × B ↦ TotalSpace.mk' F q.1 (e q)) q) (he₀ : e q ≠ 0)
    (hαe : α q.1 (p q.2) = c • e q) :
    ContinuousAt (fun q ↦ TotalSpace.mk' (ProjectiveTensor ℂ F ℂ)
      (E := fun q ↦ (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] UniversalLine P ρ hρ q) q
      ((e q : (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q) ⊗ₜ[ℂ] mk ρ hρ q.1 (p q.2) 1)) q ∧
    (e q : (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q) ⊗ₜ[ℂ] mk ρ hρ q.1 (p q.2) 1 ≠ 0 ∧
    twistedSection ρ hρ α q =
      c • ((e q : (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q) ⊗ₜ[ℂ] mk ρ hρ q.1 (p q.2) 1) := by
  have (x : X) : IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℂ F E x
  have (x : X) : ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F E x
  refine ⟨?_, tmul_ne_zero he₀ ((mk_eq_zero_iff ρ hρ q.1 (p q.2) 1).not.2 one_ne_zero), ?_⟩
  · have h₁ : ContinuousAt (fun q : X × B ↦
        TotalSpace.mk' F (E := ⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q (e q)) q :=
      (inducing_pullbackTotalSpaceEmbedding F E _).continuousAt_iff.2 (continuousAt_id.prodMk he)
    have hmk : Continuous fun y : X × TotalSpace G P ↦ TotalSpace.mk' ℂ (E := UniversalLine P ρ hρ)
        (y.1, y.2.proj) (mk ρ hρ y.1 y.2.snd 1) :=
      continuous_totalSpaceMk_mk hρ (p := fun y : X × TotalSpace G P ↦ y.2.snd) continuous_fst
        continuous_snd continuous_const
    have h₂ : ContinuousAt (fun q : X × B ↦ TotalSpace.mk' ℂ (E := UniversalLine P ρ hρ) q
        (mk ρ hρ q.1 (p q.2) 1)) q :=
      hmk.continuousAt.comp (f := fun q : X × B ↦ (q.1, TotalSpace.mk' G q.2 (p q.2)))
        (continuousAt_fst.prodMk (hp.comp continuousAt_snd))
    exact h₁.tmul_section (𝕜 := ℂ) (E₂ := UniversalLine P ρ hρ) (b := fun q ↦ q)
      (w := fun q ↦ mk ρ hρ q.1 (p q.2) 1) h₂
  · refine (twistedSection_eq ρ hρ hα q.1 (p q.2)).trans ?_
    rw [hαe]
    exact (TensorProduct.smul_tmul' _ _ _).symm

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
/-- **The point class does not depend on the point within a path component.** If `x₀` and `x₁` are
joined by a path in `X`,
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
theorem singularSlant_singularHomology₀Section_firstChernClass_of_tensorProduct_universalLine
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
  (singularSlant_singularHomology₀Section_firstChernClass_of_tensorProduct
    hF₁ (finrank_self ℂ) hφ u x₀ r hu).trans
      (congrArg _ (firstChernClass_pullback_slice_universalLine P ρ hρ x₀))

end Slant

end FirstChernClass

end TauCeti.PrincipalBundle
