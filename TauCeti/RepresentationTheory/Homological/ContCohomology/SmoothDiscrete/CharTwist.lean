/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic

/-!
# The twist of a discrete module by a sign character

For a continuous character `χ : G →ₜ* ℤˣ` and a `G`-module `M`, the twist `Mᵡ`
(`TauCeti.CharTwist χ M`) is a copy of `M` on which `g` acts by `m ↦ χ g • g • m`. Over a subgroup
on which `χ` is trivial, `TauCeti.charTwistIso` identifies the discrete modules `Mᵡ` and `M`.

## Main definitions

* `TauCeti.CharTwist`: the twist `Mᵡ`, with `TauCeti.CharTwist.of : M ≃+ Mᵡ`.
* `TauCeti.charTwistIso`: the isomorphism of discrete `U`-modules `Mᵡ ≅ M` when `χ = 1` on `U`.
-/

-- `@[expose]`: `Corestriction/IndexTwo/Twist.lean` unfolds `CharTwist` and `CharTwist.of` to
-- compute the action on elements.
@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v

section Twist

variable {G : Type u} [Monoid G] [TopologicalSpace G] (χ : G →ₜ* ℤˣ) (M : Type v)

/-- The twist `Mᵡ` of `M` by a continuous character `χ : G →ₜ* ℤˣ`: a copy of `M`, on which `g`
acts by `m ↦ χ g • g • m` (`TauCeti.CharTwist.smul_of`). -/
def CharTwist (_χ : G →ₜ* ℤˣ) (M : Type v) : Type v := M

namespace CharTwist

/-- The twist `Mᵡ` has the additive group structure of `M`. -/
instance [AddCommGroup M] : AddCommGroup (CharTwist χ M) := inferInstanceAs (AddCommGroup M)

/-- The twist `Mᵡ` has the topology of `M`. -/
instance [TopologicalSpace M] : TopologicalSpace (CharTwist χ M) :=
  inferInstanceAs (TopologicalSpace M)

/-- The twist of a discrete module is discrete. -/
instance [TopologicalSpace M] [DiscreteTopology M] : DiscreteTopology (CharTwist χ M) :=
  inferInstanceAs (DiscreteTopology M)

/-- The identification of `M` with its twist `Mᵡ`, as additive groups. -/
def of [AddCommGroup M] : M ≃+ CharTwist χ M := AddEquiv.refl M

variable [AddCommGroup M] [DistribMulAction G M]

/-- The twisted action of `G` on `Mᵡ`: `g` acts by `m ↦ χ g • g • m`. -/
instance : SMul G (CharTwist χ M) where
  smul g m := of χ M ((χ g : ℤ) • g • (of χ M).symm m)

variable {χ M}

/-- In the twist, `g` acts by `m ↦ χ g • g • m`. -/
@[simp]
theorem smul_of (g : G) (m : M) : g • of χ M m = of χ M ((χ g : ℤ) • g • m) := (rfl)

/-- The twisted action is a distributive action on `Mᵡ`. -/
instance : DistribMulAction G (CharTwist χ M) where
  one_smul m := by
    obtain ⟨m, rfl⟩ := (of χ M).surjective m
    rw [smul_of, map_one, Units.val_one, one_smul, one_smul]
  mul_smul g h m := by
    obtain ⟨m, rfl⟩ := (of χ M).surjective m
    simp only [smul_of, map_mul, Units.val_mul, mul_smul]
    rw [smul_comm g (χ h : ℤ)]
  smul_zero g := by rw [← map_zero (of χ M), smul_of, smul_zero, smul_zero]
  smul_add g m m' := by
    obtain ⟨m, rfl⟩ := (of χ M).surjective m
    obtain ⟨m', rfl⟩ := (of χ M).surjective m'
    rw [← map_add, smul_of]
    simp only [smul_of, smul_add, map_add]

/-- The twisted action on a discrete module is continuous. -/
instance [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M] :
    ContinuousSMul G (CharTwist χ M) where
  continuous_smul :=
    (continuous_of_discreteTopology (f := fun q : ℤˣ × M => (q.1 : ℤ) • q.2)).comp
      ((χ.continuous.comp continuous_fst).prodMk (continuous_smul (M := G) (X := M)))

end CharTwist

end Twist

section Iso

variable {G : Type u} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤˣ) (M : Type v)
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]

/-- Over a subgroup `U` on which `χ` is trivial, the twist `Mᵡ` and `M` are the same discrete
`U`-module. -/
noncomputable def charTwistIso (U : Subgroup G) (hU : ∀ u ∈ U, χ u = 1) :
    ofDiscreteModule ℤ U (CharTwist χ M) ≅ ofDiscreteModule ℤ U M :=
  ofDiscreteModuleIso (CharTwist.of χ M).symm.toIntLinearEquiv fun u m => by
    obtain ⟨m, rfl⟩ := (CharTwist.of χ M).surjective m
    simp [Subgroup.smul_def, hU u u.property]

/-- `charTwistIso` is the identity of the underlying additive group, read from `Mᵡ` to `M`. -/
@[simp]
theorem charTwistIso_hom_hom_apply (U : Subgroup G) (hU : ∀ u ∈ U, χ u = 1) (m : M) :
    (charTwistIso χ M U hU).hom.hom (CharTwist.of χ M m) = m := by
  rw [charTwistIso, ofDiscreteModuleIso_hom, ofDiscreteModuleMap_hom_apply]
  exact (CharTwist.of χ M).symm_apply_apply m

end Iso

end TauCeti
