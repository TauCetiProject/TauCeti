/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.RepresentationTheory.Smooth.Res
public import TauCeti.Topology.Algebra.Group.OpenKerHom.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.RepresentationTheory.ScalarAction

/-!
# Smooth characters and twists of smooth representations

Let `G` be a topological group with separately continuous multiplication and `A` a commutative
semiring. A character `χ : G →* Aˣ` is smooth (`TauCeti.IsSmoothCharacter χ`, its kernel is open)
exactly when the rank-one representation `A(χ)` (`Representation.ofLinearCharacter χ`) is smooth,
and twisting a representation by a smooth character (`Representation.charTwist`) preserves and
reflects smoothness.

Over a commutative ring, `TauCeti.IsSmoothCharacter.smoothRep` bundles the character line
as an object of the smooth category. The restriction of the line of `χ` along a homomorphism `φ` is
the line of `χ ∘ φ` (`TauCeti.IsSmoothCharacter.resSmoothRepIso`).

## Main results

* `Representation.isOpen_ker_ofLinearCharacter`: if the kernel of `χ` is open, so is that of `A(χ)`.
* `TauCeti.isSmooth_ofLinearCharacter_iff`: `A(χ)` is smooth exactly when `χ` is.
* `Representation.isSmoothCharacter_of_forall_apply_eq_smul`: a character through which a group acts
  smoothly on a nonzero torsion-free module is smooth.
* `TauCeti.IsSmoothCharacter.isSmooth_charTwist`,
  `TauCeti.IsSmoothCharacter.isSmooth_charTwist_iff`: the twist of a representation by a smooth
  character is smooth exactly when the representation is.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group GL(n, F) where F is a
  non-archimedean local field*, Russian Math. Surveys 31:3 (1976), Ch. I §1, 1.19, p. 11, and
  Ch. I §2, 2.25(c), p. 23.
-/

public section

open Representation

/-- The one-dimensional representation of a character with open kernel has open kernel. -/
theorem Representation.isOpen_ker_ofLinearCharacter {A G : Type*} [CommSemiring A] [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] (χ : TauCeti.openKerHom G Aˣ) :
    IsOpen ((ofLinearCharacter χ.val).ker : Set G) := by
  rw [ker_ofLinearCharacter]
  exact TauCeti.mem_openKerHom.mp χ.property

/-- If a topological group acts smoothly on a nonzero torsion-free module through a character, then
the character is smooth. -/
theorem Representation.isSmoothCharacter_of_forall_apply_eq_smul {k G V : Type*} [CommRing k]
    [IsCancelMulZero k] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module k V]
    [Module.IsTorsionFree k V] [Nontrivial V] {ρ : Representation k G V} [ρ.IsSmooth] {ω : G →* kˣ}
    (hω : ∀ g v, ρ g v = ω g • v) : TauCeti.IsSmoothCharacter ω := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [TauCeti.isSmoothCharacter_iff, ker_eq_stabilizer_of_forall_apply_eq_smul hω hv]
  exact IsSmooth.isOpen_stabilizer v

namespace TauCeti

section Semiring

variable {A G V : Type*} [Group G] [TopologicalSpace G] [CommSemiring A]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V]

/-- The rank-one representation `A(χ)` of a character is smooth exactly when the character is. -/
@[simp]
theorem isSmooth_ofLinearCharacter_iff {χ : G →* Aˣ} :
    IsSmooth (ofLinearCharacter χ) ↔ IsSmoothCharacter χ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun x ↦ Subgroup.isOpen_mono
    (ker_le_stabilizer_ofLinearCharacter χ x) (isSmoothCharacter_iff.1 h)⟩⟩
  rw [isSmoothCharacter_iff, ← stabilizer_ofLinearCharacter_one]
  exact IsSmooth.isOpen_stabilizer 1

/-- The twist of a smooth representation by a smooth character is smooth. -/
theorem IsSmoothCharacter.isSmooth_charTwist {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    (ρ : Representation A G V) [IsSmooth ρ] : IsSmooth (charTwist χ ρ) := by
  refine ⟨fun v ↦ Subgroup.isOpen_mono (ker_inf_stabilizer_le_stabilizer_charTwist χ ρ v) ?_⟩
  rw [Subgroup.coe_inf]
  exact (isSmoothCharacter_iff.1 hχ).inter (IsSmooth.isOpen_stabilizer v)

/-- Twisting by a smooth character preserves and reflects smoothness. -/
@[simp]
theorem IsSmoothCharacter.isSmooth_charTwist_iff {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    (ρ : Representation A G V) : IsSmooth (charTwist χ ρ) ↔ IsSmooth ρ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ hχ.isSmooth_charTwist ρ⟩
  have := hχ.inv.isSmooth_charTwist (charTwist χ ρ)
  rwa [charTwist_charTwist, show χ⁻¹ * χ = 1 by ext; simp, charTwist_one] at this

end Semiring

universe u

variable {A : Type u} [CommRing A] {G : Type*} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {χ : G →* Aˣ}

/-- The character line `A(χ)` as an object of the smooth category. -/
noncomputable abbrev IsSmoothCharacter.smoothRep (hχ : IsSmoothCharacter χ) : SmoothRep.{u} A G :=
  letI := isSmooth_ofLinearCharacter_iff.mpr hχ
  SmoothRep.of (ofLinearCharacter χ)

/-- The action on the character line is the representation associated to the character. -/
@[simp] theorem IsSmoothCharacter.smoothRep_obj_ρ (hχ : IsSmoothCharacter χ) :
    hχ.smoothRep.obj.ρ = ofLinearCharacter χ := rfl

section Res

variable {H : Type*} [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]

/-- **The restriction of a character line** `A(χ)` along `φ : H →ₜ* G` is the line `A(χ ∘ φ)`. The
isomorphism is the identity of `A`. -/
noncomputable def IsSmoothCharacter.resSmoothRepIso (hχ : IsSmoothCharacter χ) (φ : H →ₜ* G) :
    (SmoothRep.resFunctor A φ).obj hχ.smoothRep ≅ (hχ.comp φ.continuous).smoothRep :=
  SmoothRep.mkIso (LinearEquiv.refl A A) fun h ↦ LinearMap.ext fun x ↦
    -- Both sides are the value at `x` of the action of `φ h`.
    (LinearMap.congr_fun (SmoothRep.resFunctor_obj_obj_ρ_apply φ hχ.smoothRep h) x).trans <|
      LinearMap.congr_fun (DFunLike.congr_fun (ofLinearCharacter_comp χ (φ : H →* G)) h) x

/-- The isomorphism `resSmoothRepIso` is the identity of `A`. -/
theorem IsSmoothCharacter.resSmoothRepIso_hom_hom_hom_apply (hχ : IsSmoothCharacter χ)
    (φ : H →ₜ* G) (x : A) :
    (hχ.resSmoothRepIso φ).hom.hom.hom x = x :=
  (rfl)

/-- The inverse of `resSmoothRepIso` is the identity of `A`. -/
theorem IsSmoothCharacter.resSmoothRepIso_inv_hom_hom_apply (hχ : IsSmoothCharacter χ)
    (φ : H →ₜ* G) (x : A) :
    (hχ.resSmoothRepIso φ).inv.hom.hom x = x :=
  (rfl)

end Res

end TauCeti
