/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
public import TauCeti.RepresentationTheory.Smooth.Tempered.Basic
import TauCeti.NumberTheory.LocalField.SteinbergCharacter
import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg.GeneralLinear
import TauCeti.RepresentationTheory.Smooth.Jacquet.Steinberg.Normalized

/-!
# The Steinberg representation of `GL₂` is tempered

Let `F` be a nonarchimedean local field and `St` the complex Steinberg representation of `GL₂(F)`,
the space of locally constant functions on the projective line modulo the constant functions. Along
every parabolic subgroup `P` which contains the diagonal torus, the only exponent of `St` is the
modulus character `δ_P`. On the negative cone `δ_P ≤ 1`, with equality only at the elements which
are compact modulo the centre, so `δ_P < δ_P ^ (1/2)` at all other elements of the cone. Hence `St`
satisfies Casselman's strict criterion on exponents,
`Representation.SatisfiesStrictCasselmanCriterion`, and it is tempered. This file makes no statement
about the matrix coefficients of `St`.

## Main results

* `TauCeti.GL2.satisfiesStrictCasselmanCriterion_generalizedSteinberg_empty`: the Steinberg
  representation satisfies Casselman's strict criterion.
* `TauCeti.GL2.isTempered_generalizedSteinberg_empty`: the Steinberg representation is tempered.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 4.4.6 and §8.
-/

public section

open Matrix Representation ValuativeRel

namespace TauCeti.GL2

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The Steinberg representation of `GL₂(F)` satisfies Casselman's strict criterion**: it is
admissible, its central character is trivial, and its only exponent `δ_P` along a parabolic subgroup
`P` is smaller than `δ_P ^ (1/2)` on the negative cone, away from the elements which are compact
modulo the centre. -/
theorem satisfiesStrictCasselmanCriterion_generalizedSteinberg_empty :
    ((glTitsSystem F 1).generalizedSteinberg ℂ ℂ ∅).SatisfiesStrictCasselmanCriterion := by
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine (satisfiesStrictCasselmanCriterion_iff _).2 ⟨⟨fun U hU ↦
      have : CompactSpace U := isCompact_iff_compactSpace.1 hU
      HasFiniteProjectiveInvariants.finite_invariants U hU (hasUnitProOrder_of_algebra ℚ)⟩,
    (hasIotaUnitaryCentralCharacter_iff _ _ _).2 ⟨1, fun z v ↦ by simp, by simp⟩,
    fun r b χ hχ a ha ha' ↦ ?_⟩
  have hlt : blockScalarModulus F b a < 1 := by
    rw [mem_blockCompactModCenter_iff] at ha'
    push Not at ha'
    obtain ⟨i, j, hij⟩ := ha'
    have hb : b i ≠ b j := fun h ↦ hij (by rw [h])
    obtain h | h := hb.lt_or_gt
    · exact blockScalarModulus_lt_one ha h ((mem_blockNegativeCone_iff.1 ha _ _ h).lt_of_ne hij)
    · exact blockScalarModulus_lt_one ha h
        ((mem_blockNegativeCone_iff.1 ha _ _ h).lt_of_ne hij.symm)
  have h : blockScalarModulus F b a ^ 2 < blockScalarModulus F b a :=
    pow_lt_self_of_lt_one₀ (blockScalarModulus_pos a) hlt one_lt_two
  rw [(isBlockExponent_generalizedSteinberg_empty_iff (q := Units.mk0 _ hq0) rfl).1 hχ,
    MonoidHom.comp_apply, val_blockModulusChar_blockScalar rfl, Complex.norm_nnratCast]
  exact_mod_cast h

/-- **The Steinberg representation of `GL₂(F)` is tempered.** -/
theorem isTempered_generalizedSteinberg_empty :
    ((glTitsSystem F 1).generalizedSteinberg ℂ ℂ ∅).IsTempered :=
  satisfiesStrictCasselmanCriterion_generalizedSteinberg_empty.isTempered

end TauCeti.GL2
