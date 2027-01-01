/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Category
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
as an object of the smooth category.

## Main results

* `Representation.isOpen_ker_ofLinearCharacter`: if the kernel of `χ` is open, so is that of `A(χ)`.
* `TauCeti.isSmooth_ofLinearCharacter_iff`: `A(χ)` is smooth exactly when `χ` is.
* `Representation.isSmoothCharacter_of_forall_apply_eq_smul`: a character through which a group acts
  smoothly on a nonzero torsion-free module is smooth.
* `TauCeti.IsSmoothCharacter.isSmooth_charTwist`,
  `TauCeti.IsSmoothCharacter.isSmooth_charTwist_iff`: the twist of a representation by a smooth
  character is smooth exactly when the representation is.
* `TauCeti.IsSmoothCharacter.isAdmissible_charTwist`: the twist of an admissible representation by a
  smooth character trivial on the compact open subgroups is admissible.
* `TauCeti.IsSmoothCharacter.toSubmodule_smoothVectors_charTwist`,
  `TauCeti.IsSmoothCharacter.mem_smoothVectors_charTwist_iff`: the twist by a smooth character has
  the same smooth vectors.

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

/-- A representation and its twist by a smooth character have the same smooth vectors. -/
@[simp]
theorem IsSmoothCharacter.toSubmodule_smoothVectors_charTwist {χ : G →* Aˣ}
    (hχ : IsSmoothCharacter χ) (ρ : Representation A G V) :
    (charTwist χ ρ).smoothVectors.toSubmodule = ρ.smoothVectors.toSubmodule := by
  have key {ψ : G →* Aˣ} (hψ : IsSmoothCharacter ψ) (σ : Representation A G V) :
      σ.smoothVectors.toSubmodule ≤ (charTwist ψ σ).smoothVectors.toSubmodule := fun v hv ↦
    mem_smoothVectors_iff.2 <| Subgroup.isOpen_mono
      (ker_inf_stabilizer_le_stabilizer_charTwist ψ σ v) ((isSmoothCharacter_iff.1 hψ).inter
        (mem_smoothVectors_iff.1 hv))
  refine le_antisymm ?_ (key hχ ρ)
  exact (key hχ.inv (charTwist χ ρ)).trans_eq (by rw [charTwist_inv_charTwist])

/-- A vector is smooth for the twist by a smooth character exactly when it is smooth for the
representation. This is not a `simp` lemma, because `mem_smoothVectors_iff` already rewrites the
left side. -/
theorem IsSmoothCharacter.mem_smoothVectors_charTwist_iff {χ : G →* Aˣ}
    (hχ : IsSmoothCharacter χ) (ρ : Representation A G V) {v : V} :
    v ∈ (charTwist χ ρ).smoothVectors ↔ v ∈ ρ.smoothVectors := by
  rw [← Subrepresentation.mem_toSubmodule, hχ.toSubmodule_smoothVectors_charTwist,
    Subrepresentation.mem_toSubmodule]

/-- Twisting by a smooth character preserves and reflects smoothness. -/
@[simp]
theorem IsSmoothCharacter.isSmooth_charTwist_iff {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    (ρ : Representation A G V) : IsSmooth (charTwist χ ρ) ↔ IsSmooth ρ := by
  simp_rw [isSmooth_iff_forall_mem_smoothVectors, hχ.mem_smoothVectors_charTwist_iff]

/-- The twist of a smooth representation by a smooth character is smooth. -/
theorem IsSmoothCharacter.isSmooth_charTwist {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    (ρ : Representation A G V) [IsSmooth ρ] : IsSmooth (charTwist χ ρ) :=
  (hχ.isSmooth_charTwist_iff ρ).2 inferInstance

end Semiring

universe u

variable {A : Type u} [CommRing A] {G : Type*} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {χ : G →* Aˣ}

/-- The twist of an admissible representation by a smooth character that is trivial on the compact
open subgroups is admissible: it has the same invariants under these subgroups. -/
theorem IsSmoothCharacter.isAdmissible_charTwist (hχ : IsSmoothCharacter χ)
    (hχK : ∀ U : OpenSubgroup G, IsCompact (U : Set G) → (U : Subgroup G) ≤ χ.ker) {V : Type*}
    [AddCommGroup V] [Module A V] (ρ : Representation A G V) [IsAdmissible ρ] :
    IsAdmissible (charTwist χ ρ) where
  toIsSmooth := hχ.isSmooth_charTwist ρ
  finite_invariants U hU := by
    rw [charTwist_comp_subtype_of_le_ker χ ρ (hχK U hU)]
    exact IsAdmissible.finite_invariants U hU

/-- The character line `A(χ)` as an object of the smooth category. -/
noncomputable abbrev IsSmoothCharacter.smoothRep (hχ : IsSmoothCharacter χ) : SmoothRep.{u} A G :=
  letI := isSmooth_ofLinearCharacter_iff.mpr hχ
  SmoothRep.of (ofLinearCharacter χ)

/-- The action on the character line is the representation associated to the character. -/
@[simp] theorem IsSmoothCharacter.smoothRep_obj_ρ (hχ : IsSmoothCharacter χ) :
    hχ.smoothRep.obj.ρ = ofLinearCharacter χ := rfl

end TauCeti
