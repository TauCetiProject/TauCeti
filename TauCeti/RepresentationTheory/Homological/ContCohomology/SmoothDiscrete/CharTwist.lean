/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic

/-!
# The twist of a module by a sign character

For a continuous character `χ : G →ₜ* ℤˣ` and a `G`-module `M`, the twist `Mᵡ`
(`ContinuousMonoidHom.CharTwist χ M`) is a copy of `M` on which `g` acts by `m ↦ χ g • g • m`.
The action is `Representation.charTwist` of the action on `M`. Over a subgroup on which `χ` is
trivial, `ContinuousMonoidHom.charTwistIso` identifies the discrete modules `Mᵡ` and `M`.

## Main definitions

* `ContinuousMonoidHom.CharTwist`: the twist `Mᵡ`, with
  `ContinuousMonoidHom.charTwistEquiv : M ≃+ Mᵡ`.
* `ContinuousMonoidHom.charTwistIso`: the isomorphism of discrete `U`-modules `Mᵡ ≅ M` when
  `χ = 1` on `U`.
-/

public section

open CategoryTheory TauCeti

namespace ContinuousMonoidHom

section Twist

variable {G : Type*} [Monoid G] [TopologicalSpace G] (χ : G →ₜ* ℤˣ) (M : Type*)

/-- The twist `Mᵡ` of `M` by a continuous character `χ : G →ₜ* ℤˣ`: a copy of `M`, on which `g`
acts by `m ↦ χ g • g • m` (`ContinuousMonoidHom.smul_charTwistEquiv`). -/
-- `@[expose]`: the compiled code of the instances on `Mᵡ` below needs the body of this synonym.
@[expose, nolint unusedArguments]
def CharTwist (_χ : G →ₜ* ℤˣ) (M : Type*) : Type _ := M

namespace CharTwist

/-- The twist `Mᵡ` has the additive group structure of `M`. -/
instance [AddCommGroup M] : AddCommGroup (χ.CharTwist M) := inferInstanceAs (AddCommGroup M)

/-- The twist `Mᵡ` has the topology of `M`. -/
instance [TopologicalSpace M] : TopologicalSpace (χ.CharTwist M) :=
  inferInstanceAs (TopologicalSpace M)

/-- The twist of a discrete module is discrete. -/
instance [TopologicalSpace M] [DiscreteTopology M] : DiscreteTopology (χ.CharTwist M) :=
  inferInstanceAs (DiscreteTopology M)

/-- The twisted action of `G` on `Mᵡ`: `Representation.charTwist` of the action on `M`, so
`g` acts by `m ↦ χ g • g • m`. -/
instance [AddCommGroup M] [DistribMulAction G M] : DistribMulAction G (χ.CharTwist M) :=
  DistribMulAction.compHom (χ.CharTwist M)
    (Representation.charTwist (χ : G →* ℤˣ) (Representation.ofDistribMulAction ℤ G M) :
      Representation ℤ G (χ.CharTwist M))

end CharTwist

/-- The identification of `M` with its twist `Mᵡ`, as additive groups. -/
def charTwistEquiv [AddCommGroup M] : M ≃+ χ.CharTwist M := AddEquiv.refl M

variable {χ M} in
/-- In the twist, `g` acts by `m ↦ χ g • g • m`. -/
@[simp]
theorem smul_charTwistEquiv [AddCommGroup M] [DistribMulAction G M] (g : G) (m : M) :
    g • χ.charTwistEquiv M m = χ.charTwistEquiv M ((χ g : ℤ) • g • m) :=
  Representation.charTwist_apply_apply _ _ g m

/-- The twisted action is continuous when the action on `M` and the integer scalars are. -/
instance CharTwist.instContinuousSMul [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [ContinuousSMul ℤ M] [ContinuousSMul G M] :
    ContinuousSMul G (χ.CharTwist M) where
  continuous_smul := by
    refine (((Units.continuous_val.comp χ.continuous).comp continuous_fst).smul
      (continuous_smul (M := G) (X := M))).congr fun p => ?_
    exact (smul_charTwistEquiv p.1 p.2).symm

end Twist

section Iso

variable {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤˣ) (M : Type*)
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]

/-- Over a subgroup `U` on which `χ` is trivial, the twist `Mᵡ` and `M` are the same discrete
`U`-module. -/
noncomputable def charTwistIso (U : Subgroup G) (hU : ∀ u ∈ U, χ u = 1) :
    ofDiscreteModule ℤ U (χ.CharTwist M) ≅ ofDiscreteModule ℤ U M :=
  ofDiscreteModuleIso (χ.charTwistEquiv M).symm.toIntLinearEquiv fun u m => by
    obtain ⟨m, rfl⟩ := (χ.charTwistEquiv M).surjective m
    simp [Subgroup.smul_def, hU u u.property]

/-- `charTwistIso` is the identity of the underlying additive group, read from `Mᵡ` to `M`. -/
@[simp]
theorem charTwistIso_hom_hom_apply (U : Subgroup G) (hU : ∀ u ∈ U, χ u = 1) (m : M) :
    (χ.charTwistIso M U hU).hom.hom (χ.charTwistEquiv M m) = m := by
  rw [charTwistIso, ofDiscreteModuleIso_hom, ofDiscreteModuleMap_hom_apply]
  exact (χ.charTwistEquiv M).symm_apply_apply m

/-- `charTwistIso` is the identity of the underlying additive group, read from `M` to `Mᵡ`. -/
@[simp]
theorem charTwistIso_inv_hom_apply (U : Subgroup G) (hU : ∀ u ∈ U, χ u = 1) (m : M) :
    (χ.charTwistIso M U hU).inv.hom m = χ.charTwistEquiv M m := by
  rw [charTwistIso, ofDiscreteModuleIso_inv, ofDiscreteModuleMap_hom_apply]
  exact (χ.charTwistEquiv M).congr_arg rfl

end Iso

end ContinuousMonoidHom
