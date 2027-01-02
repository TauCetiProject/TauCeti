/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Jacquet
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.RepresentationTheory.LinearCharacter.Intertwining
import TauCeti.RepresentationTheory.Smooth.Jacquet
import TauCeti.RepresentationTheory.Smooth.Jacquet.FinitelyGenerated

/-!
# The Jacquet module and maps to the principal series

Let `F` be a nonarchimedean local field and `k` an algebraically closed field. The principal series
of a character `χ` of the diagonal torus of `GL_m(F)` is the coinduction to `GL_m(F)` of `χ`,
regarded as a character of the upper triangular matrices. This file proves that a finitely generated
smooth representation of `GL_m(F)` over `k` with nonzero Jacquet module has a nonzero intertwining
map to the principal series of a character with open kernel. The coinduction is not normalised by a
square root of the modulus character, and its functions are arbitrary.

By Frobenius reciprocity (`Representation.jacquetRepCoindHomEquiv`) the intertwining maps to the
principal series of `χ` are the equivariant linear forms on the Jacquet module with values in the
line of `χ`. The Jacquet module is a finitely generated representation of the torus, which is
commutative and compactly generated, so it has a nonzero form of this kind for some `χ`.

## Main results

* `Representation.exists_intertwiningMap_coind_ne_zero_of_coinvariantsMk_ne_zero`: a vector with
  nonzero class in the Jacquet module gives a nonzero intertwining map to the principal series of a
  character with open kernel that is trivial on the diagonal matrices fixing the vector.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.3.
-/

public section

open Matrix TauCeti
open scoped MonoidAlgebra

namespace Representation

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Maps to the principal series from the Jacquet module.** Let `ρ` be a finitely generated smooth
representation of `GL_m(F)` over an algebraically closed field, and `v` a vector with nonzero class
in the Jacquet module. Then there are a character `χ` of the diagonal torus with open kernel, which
is trivial on every diagonal matrix fixing `v`, and a nonzero intertwining map from `ρ` to the
principal series of `χ`. -/
theorem exists_intertwiningMap_coind_ne_zero_of_coinvariantsMk_ne_zero {k V m : Type*} [Field k]
    [IsAlgClosed k] [AddCommGroup V] [Module k V] [Fintype m] [LinearOrder m]
    (ρ : Representation k (GL m F) V) [IsSmooth ρ] [Module.Finite k[GL m F] ρ.asModule] {v : V}
    (hv : Coinvariants.mk (ρ.comp (upperUnitriangularGroup m F).subtype) v ≠ 0) :
    ∃ χ : (m → Fˣ) →* kˣ, IsOpen (χ.ker : Set (m → Fˣ)) ∧
      (∀ t, ρ (GeneralLinearGroup.diagonal t) v = v → χ t = 1) ∧
      ∃ Φ : IntertwiningMap ρ (coind (upperTriangularGroup m F).subtype
        ((ofLinearCharacter χ).comp UpperTriangularGroup.diag)), Φ ≠ 0 := by
  have : CompactSpace (GL m F ⧸ upperTriangularGroup m F) :=
    blockTriangularGroup_eq_upperTriangularGroup_of_strictMono (R := F) (m := m) strictMono_id ▸
      compactSpace_quotient_blockTriangularGroup id
  have := ρ.finite_asModule_jacquetRep
  have hS := IsSmooth.isOpen_stabilizer (ρ := ρ.jacquetRep)
    (Coinvariants.mk (ρ.comp (upperUnitriangularGroup m F).subtype) v)
  have := (IsCompactlyGeneratedGroup.pi
    fun _ : m ↦ isCompactlyGeneratedGroup_units F).fg_quotient hS
  obtain ⟨χ, hχ, ℓ, hℓ⟩ := ρ.jacquetRep.exists_linearCharacter_intertwiningMap_ne_zero hv
  exact ⟨χ, Subgroup.isOpen_mono (fun t ht ↦ hχ t ht) hS,
    fun t ht ↦ hχ t (by rw [jacquetRep_apply_mk, ht]),
    ρ.jacquetRepCoindHomEquiv _ ℓ, (LinearEquiv.map_ne_zero_iff _).2 hℓ⟩

end Representation
