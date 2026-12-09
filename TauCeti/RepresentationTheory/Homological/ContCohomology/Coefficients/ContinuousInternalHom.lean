/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Basic
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Continuous

/-!
# Continuous homomorphisms out of a compact coefficient module

Let `X` be a topological representation of `G` over `ℤ` whose underlying module `P = X.V` is
compact, such as a profinite `G`-module, and let `A` be a discrete `G`-module. The group
`Hom_cts(P, A)` of continuous homomorphisms `TauCeti.ContinuousInternalHom G P A`, with the
compact-open topology and the conjugation action `(g • f)(x) = g • f(g⁻¹ • x)`, is then discrete,
so it enters continuous cohomology as the discrete module
`TauCeti.ofDiscreteModule ℤ G (ContinuousInternalHom G X.V A)`. When `G` acts jointly continuously
on `P` and on `A`, the conjugation action is jointly continuous as well, so that module is smooth
(`TauCeti.ofDiscreteModule_isSmoothDiscrete`).

This file packages evaluation `Hom_cts(P, A) × P → A` as a coefficient pairing
`TauCeti.ContinuousInternalHom.evalTopPairing`. It is jointly continuous because `Hom_cts(P, A)` is
discrete and each `f` is continuous, so the Alexander–Whitney cup product of homogeneous cochains
(`TauCeti.TopPairing.cupCochain`, with its Leibniz rule) and the cup product
`TauCeti.TopPairing.cup : Hʲ(G, Hom_cts(P, A)) × Hⁱ(G, P) → H^{j+i}(G, A)` on Mathlib's continuous
cohomology apply to it; the opposite pairing (`TauCeti.TopPairing.flip`) puts the `P`-valued
cochains first. No finiteness of `P` is needed. For infinite `P` the algebraic `Hom(P, A)` with the
pointwise topology (`TauCeti.PointwiseHom`) could not take the place of `Hom_cts(P, A)`, since that
topology need not be discrete.

The action of `G` on `P` is read off from the operators of `X` (`TopRep.distribMulAction`), and
`TopRep.continuousConstSMul` records that each of them is continuous, as the conjugation action
requires.

## Main definitions

* `TauCeti.ContinuousInternalHom.evalTopPairing`: the evaluation pairing
  `Hom_cts(X.V, A) × X → A` of topological representations.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §4,
  for cup products with an evaluation pairing, and Chapter II, §4, for `Hom_cts(H^ab, A)`.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Notations and Conventions, for the
  continuous dual of a profinite abelian group.
-/

public section

open CategoryTheory

namespace TopRep

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type*} [Monoid G]

attribute [local instance] distribMulAction

/-- Each operator of an object of `TopRep R G` is continuous, so the derived action
`TopRep.distribMulAction` has continuous scalars. Like that action it is not a global instance;
files that use it declare it a `local instance`. -/
lemma continuousConstSMul (X : TopRep R G) : ContinuousConstSMul G X.V :=
  ⟨fun g ↦ (X.ρ g).continuous⟩

end TopRep

namespace TauCeti

namespace ContinuousInternalHom

attribute [local instance] TopRep.distribMulAction TopRep.continuousConstSMul

universe u

variable {G : Type u} [Group G] (X : TopRep.{u} ℤ G) [CompactSpace X.V]
  (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]

/-- **The evaluation pairing** `Hom_cts(P, A) × P → A`, `(f, x) ↦ f x`, for a compact
representation `X` with underlying module `P = X.V` and a discrete `G`-module `A`, as a coefficient
pairing of topological representations. `Hom_cts(P, A)` enters as a discrete module; the pairing
is jointly continuous because that module is discrete and each `f` is continuous. -/
def evalTopPairing :
    TopPairing (ofDiscreteModule ℤ G (ContinuousInternalHom G X.V A)) X
      (ofDiscreteModule ℤ G A) where
  -- built with `LinearMap.mk₂` rather than `AddMonoidHom.toIntLinearMap₂`, because the
  -- `ℤ`-module structure of `X.V` is the one carried by `X`, which instance search does not find
  bil :=
    letI : Module ℤ X.V := X.hV2
    LinearMap.mk₂ ℤ (fun (f : ContinuousInternalHom G X.V A) (x : X.V) => f x)
      (fun f f' x => add_apply f f' x) (fun n f x => zsmul_apply n f x)
      (fun (f : ContinuousInternalHom G X.V A) x x' => map_add f x x')
      (fun n (f : ContinuousInternalHom G X.V A) x =>
        (congrArg f (int_smul_eq_zsmul X.hV2 n x)).trans (map_zsmul f n x))
  cont := continuous_prod_of_discrete_left.mpr fun (f : ContinuousInternalHom G X.V A) =>
    map_continuous f
  -- the operators of `ofDiscreteModule` and of `X` are the actions `g • ·`
  equivariant g (f : ContinuousInternalHom G X.V A) (x : X.V) :=
    smul_apply_smul g f x

variable {X A}

/-- The evaluation pairing evaluates. -/
@[simp]
theorem evalTopPairing_bil_apply (f : ContinuousInternalHom G X.V A) (x : X.V) :
    (evalTopPairing X A).bil f x = f x :=
  (rfl)

end ContinuousInternalHom

end TauCeti
