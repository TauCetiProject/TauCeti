/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Exterior powers of representations

This file equips each exterior power of a representation with the induced diagonal action.
Intertwining maps and equivalences pass functorially to exterior powers, and the zeroth and first
exterior powers recover the trivial and original representations.

## Main definitions

* `Representation.exteriorPower` is the induced action on `⋀[R]^d M`.
* `IntertwiningMap.exteriorPower` is the induced map between exterior-power representations.
* `Representation.Equiv.exteriorPower` is the induced equivalence.

## Main results

* `Representation.exteriorPowerDual_exteriorPower_apply`: if an equivalence of a finite projective
  module with its dual intertwines two elements of a group, then so does the induced equivalence on
  exterior powers.

## References

The functorial exterior-power API transported here — `exteriorPower.map`, its identity and
composition laws, and the equivalences `exteriorPower.zeroEquiv` and `exteriorPower.oneEquiv` —
is Mathlib's `Mathlib.LinearAlgebra.ExteriorPower.Basic`, by Sophie Morel and Joël Riou.
-/

public section

open scoped TensorProduct

universe u v w w'

variable {R : Type u} {G : Type v} {M : Type w} {N : Type w'}

namespace Representation

section CommRing

variable [CommRing R] [Monoid G]
variable [AddCommGroup M] [Module R M]

/-- The action induced by a representation on its `d`th exterior power. -/
noncomputable def exteriorPower (ρ : Representation R G M) (d : ℕ) :
    Representation R G (⋀[R]^d M) where
  toFun g := _root_.exteriorPower.map d (ρ g)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by simp [Module.End.mul_eq_comp]

/-- The action on an exterior power is induced by the action on the original representation. -/
@[simp]
theorem exteriorPower_apply (ρ : Representation R G M) (d : ℕ) (g : G) :
    ρ.exteriorPower d g = _root_.exteriorPower.map d (ρ g) :=
  (rfl)

/-- Exterior powers commute with restriction along a monoid homomorphism. -/
@[simp]
theorem exteriorPower_comp {H : Type*} [Monoid H] (ρ : Representation R G M) (f : H →* G)
    (d : ℕ) : exteriorPower (ρ.comp f) d = (ρ.exteriorPower d).comp f :=
  MonoidHom.ext fun _ ↦ by simp

/-- The exterior-power action applies the original action to every factor of a pure wedge.

This is intentionally not a simp lemma: `exteriorPower_apply` followed by Mathlib's
`exteriorPower.map_apply_ιMulti` already performs this simplification. -/
theorem exteriorPower_apply_ιMulti (ρ : Representation R G M) (d : ℕ) (g : G) (m : Fin d → M) :
    ρ.exteriorPower d g (_root_.exteriorPower.ιMulti R d m) =
      _root_.exteriorPower.ιMulti R d (ρ g ∘ m) := by
  rw [exteriorPower_apply, _root_.exteriorPower.map_apply_ιMulti]

/-- The zeroth exterior power is equivalent to the trivial representation on the scalars. -/
noncomputable def exteriorPowerZeroEquiv (ρ : Representation R G M) :
    (ρ.exteriorPower 0).Equiv (trivial R G R) :=
  .mk (_root_.exteriorPower.zeroEquiv R M) fun g => by
    ext
    simp

/-- The underlying linear equivalence is Mathlib's identification of the zeroth exterior power
with the scalars. -/
@[simp]
theorem exteriorPowerZeroEquiv_toLinearEquiv (ρ : Representation R G M) :
    ρ.exteriorPowerZeroEquiv.toLinearEquiv = _root_.exteriorPower.zeroEquiv R M :=
  (rfl)

/-- The first exterior power is equivalent to the original representation. -/
noncomputable def exteriorPowerOneEquiv (ρ : Representation R G M) : (ρ.exteriorPower 1).Equiv ρ :=
  .mk (_root_.exteriorPower.oneEquiv R M) fun g =>
    _root_.exteriorPower.oneEquiv_naturality (ρ g)

/-- The underlying linear equivalence is Mathlib's identification of the first exterior power
with the module itself. -/
@[simp]
theorem exteriorPowerOneEquiv_toLinearEquiv (ρ : Representation R G M) :
    ρ.exteriorPowerOneEquiv.toLinearEquiv = _root_.exteriorPower.oneEquiv R M :=
  (rfl)

end CommRing

section Dual

variable [CommRing R] [Group G] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]

/-- If `B` intertwines two elements of the group through the dual, then so does the induced
equivalence on exterior powers. -/
theorem exteriorPowerDual_exteriorPower_apply {ρ : Representation R G M}
    {B : M ≃ₗ[R] Module.Dual R M} {g g' : G} (h : ∀ v, B (ρ g v) = ρ.dual g' (B v)) (d : ℕ)
    (x : ⋀[R]^d M) : B.exteriorPowerDual d (ρ.exteriorPower d g x) =
      (ρ.exteriorPower d).dual g' (B.exteriorPowerDual d x) := by
  have hB : B.toLinearMap ∘ₗ ρ g = (ρ g'⁻¹).dualMap ∘ₗ B.toLinearMap := LinearMap.ext fun v ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, dual_apply,
      LinearMap.dualMap_def]
  rw [LinearEquiv.exteriorPowerDual_apply, LinearEquiv.exteriorPowerDual_apply,
    exteriorPower_apply, dual_apply, exteriorPower_apply, ← LinearMap.dualMap_def,
    ← LinearMap.comp_apply (_root_.exteriorPower.map d B.toLinearMap),
    ← _root_.exteriorPower.map_comp, hB, _root_.exteriorPower.map_comp, LinearMap.comp_apply,
    ← LinearMap.comp_apply (_root_.exteriorPower.pairingDual R M d),
    _root_.exteriorPower.pairingDual_comp_map_dualMap, LinearMap.comp_apply]

end Dual

end Representation

namespace Representation.IntertwiningMap

section CommRing

variable [CommRing R] [Monoid G]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {ρ : Representation R G M} {σ : Representation R G N}

/-- An intertwining map induces an intertwining map on every exterior power. -/
noncomputable def exteriorPower (f : IntertwiningMap ρ σ) (d : ℕ) :
    IntertwiningMap (ρ.exteriorPower d) (σ.exteriorPower d) where
  toLinearMap := _root_.exteriorPower.map d f.toLinearMap
  isIntertwining' g := by
    simp only [Representation.exteriorPower_apply, ← _root_.exteriorPower.map_comp,
      f.isIntertwining']

/-- The underlying linear map is the usual map induced on exterior powers. -/
@[simp]
theorem exteriorPower_toLinearMap (f : IntertwiningMap ρ σ) (d : ℕ) :
    (f.exteriorPower d).toLinearMap = _root_.exteriorPower.map d f.toLinearMap :=
  (rfl)

/-- The induced map sends a pure wedge to the wedge of the images of its factors. -/
@[simp]
theorem exteriorPower_apply_ιMulti (f : IntertwiningMap ρ σ) (d : ℕ) (m : Fin d → M) :
    f.exteriorPower d (_root_.exteriorPower.ιMulti R d m) =
      _root_.exteriorPower.ιMulti R d (f ∘ m) :=
  _root_.exteriorPower.map_apply_ιMulti f.toLinearMap m

/-- Exterior powers preserve identity intertwining maps. -/
@[simp]
theorem exteriorPower_id (d : ℕ) :
    (IntertwiningMap.id ρ).exteriorPower d = IntertwiningMap.id (ρ.exteriorPower d) :=
  IntertwiningMap.ext _root_.exteriorPower.map_id

/-- Exterior powers preserve composition of intertwining maps. -/
@[simp]
theorem exteriorPower_comp {P : Type*} [AddCommGroup P] [Module R P]
    {τ : Representation R G P} (f : IntertwiningMap ρ σ) (g : IntertwiningMap σ τ) (d : ℕ) :
    (g.comp f).exteriorPower d = (g.exteriorPower d).comp (f.exteriorPower d) :=
  IntertwiningMap.ext <| _root_.exteriorPower.map_comp f.toLinearMap g.toLinearMap

end CommRing

end Representation.IntertwiningMap

namespace Representation.Equiv

section CommRing

variable [CommRing R] [Monoid G]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {ρ : Representation R G M} {σ : Representation R G N}

/-- An equivalence of representations induces an equivalence of every exterior power. Its
underlying linear map is the map induced by `e` on `d`th exterior powers, and its inverse is the
map induced by `e.symm`. -/
noncomputable def exteriorPower (e : ρ.Equiv σ) (d : ℕ) :
    (ρ.exteriorPower d).Equiv (σ.exteriorPower d) :=
  -- `LinearEquiv.exteriorPower` takes the inverse to be the map induced by `e.symm`, so that
  -- `exteriorPower_symm` holds by definition, as for `TensorProduct.congr`.
  .mk (e.toLinearEquiv.exteriorPower d) (e.toIntertwiningMap.exteriorPower d).isIntertwining'

/-- The underlying linear map is the usual map induced on exterior powers. -/
@[simp]
theorem exteriorPower_toLinearMap (e : ρ.Equiv σ) (d : ℕ) :
    (e.exteriorPower d).toLinearMap = _root_.exteriorPower.map d e.toLinearMap :=
  (rfl)

/-- The induced equivalence sends a pure wedge to the wedge of the images of its factors. -/
@[simp]
theorem exteriorPower_apply_ιMulti (e : ρ.Equiv σ) (d : ℕ) (m : Fin d → M) :
    e.exteriorPower d (_root_.exteriorPower.ιMulti R d m) =
      _root_.exteriorPower.ιMulti R d (e ∘ m) :=
  _root_.exteriorPower.map_apply_ιMulti e.toLinearMap m

/-- Exterior powers preserve identity equivalences. -/
@[simp]
theorem exteriorPower_refl (d : ℕ) :
    (Equiv.refl ρ).exteriorPower d = .refl (ρ.exteriorPower d) :=
  toLinearEquiv_injective <| LinearEquiv.toLinearMap_injective <| by simp

/-- Exterior powers preserve inverses of equivalences. -/
@[simp]
theorem exteriorPower_symm (e : ρ.Equiv σ) (d : ℕ) :
    e.symm.exteriorPower d = (e.exteriorPower d).symm :=
  (rfl)

/-- Exterior powers preserve composition of equivalences. -/
@[simp]
theorem exteriorPower_trans {P : Type*} [AddCommGroup P] [Module R P]
    {τ : Representation R G P} (e : ρ.Equiv σ) (f : σ.Equiv τ) (d : ℕ) :
    (e.trans f).exteriorPower d = (e.exteriorPower d).trans (f.exteriorPower d) :=
  toLinearEquiv_injective <| LinearEquiv.toLinearMap_injective <| by simp

end CommRing

end Representation.Equiv
