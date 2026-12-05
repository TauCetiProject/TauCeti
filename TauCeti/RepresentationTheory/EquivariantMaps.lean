/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Stabilizer
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Equivariant maps from a `G`-set into a representation

For a representation `ρ` of a monoid `G` on a `k`-module `W` and a `G`-set `X`, the maps
`Ψ : X → W` with `Ψ (g • x) = ρ g (Ψ x)` form a submodule `Representation.equivariantMaps ρ X` of
`X → W`. They are the sections of the bundle `X × W → X` that commute with the diagonal action,
or equivalently the `G`-maps from `X` into the underlying `G`-set of `ρ`.

For a group `G`, the value of an equivariant map at `x` is fixed by the stabilizer of `x`
(`Representation.stabilizer_le_stabilizer_apply`), and every vector fixed by the stabilizer is
such a value (`Representation.range_evalEquivariantMaps`): the values at `x` of the equivariant
maps are exactly the invariants of the stabilizer of `x`. For `X = G ⧸ H`, where an equivariant
map is determined by its value at the identity coset, this is the identification of
`Hom_G(k[G ⧸ H], W)` with the `H`-invariants of `W`
(`TauCeti.quotientHomEquivInvariants`, in the categorical form); for a general `G`-set, each
orbit contributes such a factor.

## Main definitions

* `Representation.equivariantMaps ρ X`: the submodule of maps `Ψ : X → W` with
  `Ψ (g • x) = ρ g (Ψ x)`.
* `Representation.evalEquivariantMaps ρ X x`: evaluation of equivariant maps at `x`.

## Main results

* `Representation.stabilizer_le_stabilizer_apply`: the stabilizer of `x` fixes `Ψ x`.
* `Representation.range_evalEquivariantMaps`: the values at `x` of the equivariant maps are the
  invariants of the stabilizer of `x`.
-/

public section

open MulAction

namespace Representation

section Monoid

variable {k G W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid W] [Module k W]
  (ρ : Representation k G W) (X : Type*) [MulAction G X]

/-- The equivariant maps from a `G`-set `X` into a representation `ρ` of `G` on `W`: the maps
`Ψ : X → W` with `Ψ (g • x) = ρ g (Ψ x)`, as a submodule of `X → W`. -/
def equivariantMaps : Submodule k (X → W) where
  carrier := {Ψ | ∀ (g : G) x, Ψ (g • x) = ρ g (Ψ x)}
  add_mem' hΨ hΦ g x := by simp [hΨ g x, hΦ g x]
  zero_mem' g x := by simp
  smul_mem' c Ψ hΨ g x := by simp [hΨ g x]

variable {ρ X} in
@[simp]
theorem mem_equivariantMaps {Ψ : X → W} :
    Ψ ∈ ρ.equivariantMaps X ↔ ∀ (g : G) x, Ψ (g • x) = ρ g (Ψ x) :=
  Iff.rfl

/-- Evaluation of the equivariant maps at a point `x`. -/
def evalEquivariantMaps (x : X) : ρ.equivariantMaps X →ₗ[k] W :=
  (LinearMap.proj x).comp (ρ.equivariantMaps X).subtype

@[simp]
theorem evalEquivariantMaps_apply (x : X) (Ψ : ρ.equivariantMaps X) :
    ρ.evalEquivariantMaps X x Ψ = (Ψ : X → W) x :=
  (rfl)

end Monoid

section Group

variable {k G W : Type*} [Group G] {X : Type*} [MulAction G X]

/-- The value at `x` of an equivariant map is fixed by the stabilizer of `x`. -/
theorem stabilizer_le_stabilizer_apply [CommSemiring k] [AddCommMonoid W] [Module k W]
    {ρ : Representation k G W} {Ψ : X → W} (hΨ : Ψ ∈ ρ.equivariantMaps X) (x : X) :
    MulAction.stabilizer G x ≤ ρ.stabilizer (Ψ x) := fun g hg => by
  rw [mem_stabilizer, ← mem_equivariantMaps.1 hΨ, MulAction.mem_stabilizer_iff.1 hg]

variable [CommRing k] [AddCommGroup W] [Module k W] (ρ : Representation k G W)

/-- The values at `x` of the equivariant maps from `X` into `ρ` are exactly the vectors fixed by
the stabilizer of `x`. An invariant vector `w` is the value of the map sending `g • x` to `ρ g w`
and vanishing off the orbit of `x`. -/
theorem range_evalEquivariantMaps (x : X) :
    LinearMap.range (ρ.evalEquivariantMaps X x) =
      invariants (ρ.comp (MulAction.stabilizer G x).subtype) := by
  classical
  ext w
  refine ⟨?_, fun hw => ?_⟩
  · rintro ⟨Ψ, rfl⟩
    exact mem_invariants_comp_subtype_iff.2 (stabilizer_le_stabilizer_apply Ψ.property x)
  have hw' := mem_invariants_comp_subtype_iff.1 hw
  have key {g h : G} (hgh : g • x = h • x) : ρ g w = ρ h w := by
    have : g⁻¹ * h ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hgh, inv_smul_smul]
    conv_lhs => rw [← mem_stabilizer.1 (hw' this)]
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  let Ψ : X → W := fun y => if hy : ∃ g : G, g • x = y then ρ hy.choose w else 0
  have hΨ (g : G) : Ψ (g • x) = ρ g w := by
    simp only [Ψ, dite_eq_left (⟨g, rfl⟩ : ∃ h : G, h • x = g • x)]
    exact key (Exists.choose_spec (⟨g, rfl⟩ : ∃ h : G, h • x = g • x))
  refine ⟨⟨Ψ, mem_equivariantMaps.2 fun h y => ?_⟩, by simpa using hΨ 1⟩
  by_cases hy : ∃ g : G, g • x = y
  · obtain ⟨g, rfl⟩ := hy
    rw [smul_smul, hΨ, hΨ, map_mul, mul_apply_eq_comp]
  · have hy' : ¬∃ g : G, g • x = h • y := fun ⟨g, hg⟩ =>
      hy ⟨h⁻¹ * g, by rw [mul_smul, hg, inv_smul_smul]⟩
    simp only [Ψ, dite_eq_right hy, dite_eq_right hy', map_zero]

end Group

end Representation
