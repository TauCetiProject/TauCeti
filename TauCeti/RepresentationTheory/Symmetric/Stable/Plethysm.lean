/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.InductionProduct
public import TauCeti.RepresentationTheory.Tensor.WreathProduct
public import TauCeti.RepresentationTheory.Symmetric.Stable.WreathProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Map
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Map
import TauCeti.RepresentationTheory.Symmetric.Stable.SchurPositive
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Schur

/-!
# Plethysm and characters induced from wreath products

Let `σ` and `τ` be complex representations of `Sₖ` and of `Sₘ`, with `k ≥ 1`, and let `σ ≀ τ` be
the representation `Representation.wreathRep` of `Sₖ ≀ Sₘ` on `σ^{⊗m} ⊗ τ`. The block
embedding `TauCeti.wreathEmbedding` identifies `Sₖ ≀ Sₘ` with a subgroup of `S_(mk)`. The Frobenius
characteristic of the character induced from this subgroup is the plethysm of the two
characteristics,

`ch(Ind χ_(σ ≀ τ)) = (ch χ_τ)[ch χ_σ]`.

The character of an infinite-dimensional representation is zero. If `σ` is infinite-dimensional,
each cycle contributes zero, but for `m = 0` the product is empty and `χ_(σ ≀ τ)(1) = χ_τ(1)`.

Over `ℂ` this is an identity in the ring of symmetric functions with complex coefficients. The
characteristics of `σ` and `τ` have integral Schur coordinates, so they are the images of symmetric
functions `G` and `F` over `ℤ`, and the induced character has as characteristic the image of `F[G]`.

A symmetric function over `ℤ` whose image over `ℂ` is the characteristic of an induced character is
Schur positive: its coordinates in the Schur basis are nonnegative. For Specht modules `σ` and `τ`
this makes the plethysm `s_λ[s_μ]` of two Schur functions Schur positive, and with the behavior of
plethysm on sums in the inner argument it follows that `f[g]` is Schur positive whenever `f` and `g`
are.

## Main definitions

* `Representation.wreathClassFunction`: the character of `σ ≀ τ` as a class function of the image of
  the block embedding of `Sₖ ≀ Sₘ` in `S_(mk)`.

## Main results

* `Representation.wreathClassFunction_eq_ofCharacter`: this class function is the character of a
  representation of the image.
* `Representation.of_stableFrobeniusCharacteristic_indClassFunction_wreathClassFunction`: the
  Frobenius characteristic of the character of `S_(mk)` induced from `σ ≀ τ` is
  `(ch χ_τ)[ch χ_σ]`.
* `TauCeti.SymmetricFunction.map_plethysm_eq_indClassFunction_wreathClassFunction`: the same
  statement for symmetric functions over `ℤ` with images `ch χ_τ` and `ch χ_σ`.
* `TauCeti.SymmetricFunction.schurBasis_repr_plethysm_nonneg`: the plethysm of two Schur positive
  symmetric functions over `ℤ` is Schur positive.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8 and Appendix A.
* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of
  Mathematics and its Applications 16, Addison–Wesley, 1981, Chapter 5.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, Chapter 7,
  Appendix 2, Theorems A2.7 and A2.8, pp. 448–449.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, whose proofs are followed here. In
  `EnumerativeCombinatorics/SymmetricGroupCharacter/WreathInduction.lean`, the characteristic of the
  induced character is `EnumerativeCombinatorics.charMap_indClassFun_wreathChar`, and the sum over
  the base group is `EnumerativeCombinatorics.sum_fiber`. In
  `EnumerativeCombinatorics/SymmetricFunction/Plethysm/SchurPositivity.lean`, Schur positivity is
  `EnumerativeCombinatorics.plethysm_schurFun_schurFun_mem_schurNatSpan` for two Schur functions and
  `EnumerativeCombinatorics.plethysm_mem_schurNatSpan` in general.
-/

public section

open Equiv Function MulAction TauCeti

namespace TauCeti.SymmetricFunction

/-- **The plethysm of the power-sum product of a cycle type**: for a permutation `v` of `Fin m` and
an element `g` of a pre-λ ring, `p_(cyc(v))[g] = ∏_c ψ^ℓ(g)`, the product over the cycles `c` of
`v`, fixed points included, with `ℓ` the length of `c`. -/
theorem plethysm_of_stablePsumPart_partitionEquivConjClasses_symm_mk {R B : Type*} [CommRing R]
    [CommRing B] [Algebra R B] {Λ : PreLambdaStructure B} (g : B) {m : ℕ} (v : Perm (Fin m))
    [Fintype (orbitRel.Quotient (Subgroup.zpowers v) (Fin m))] :
    plethysm R Λ g (DirectSum.of _ m (stablePsumPart R
        ((partitionEquivConjClasses m).symm (ConjClasses.mk v)))) =
      ∏ q : orbitRel.Quotient (Subgroup.zpowers v) (Fin m), Λ.adams (minimalPeriod v q.out) g := by
  rw [plethysm_of_stablePsumPart, parts_partitionEquivConjClasses_symm_mk,
    ← Perm.fullCycleType_def, Perm.fullCycleType_eq_map_minimalPeriod_out, Multiset.map_map]
  rfl

end TauCeti.SymmetricFunction

namespace Representation

open PreLambdaStructure SymmetricFunction

variable {k m : ℕ}

/-! ### The character of `σ ≀ τ` on the image of the block embedding -/

section ClassFunction

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [NeZero k]

/-- **The character of `σ ≀ τ` as a class function of a subgroup of `S_(mk)`**: the character of the
representation `σ ≀ τ` of `Sₖ ≀ Sₘ`, for `k ≠ 0`, moved to the image of the block embedding
`TauCeti.wreathEmbedding k m`. -/
noncomputable def wreathClassFunction (σ : Representation R (Perm (Fin k)) M)
    (τ : Representation R (Perm (Fin m)) N) : ClassFunction R (wreathEmbedding k m).range :=
  ClassFunction.comap (MonoidHom.ofInjective (wreathEmbedding_injective k m)).symm.toMonoidHom
    (ClassFunction.ofCharacter (σ.wreathRep τ))

/-- The value of `σ.wreathClassFunction τ` at the block permutation given by `w` is the character of
`σ ≀ τ` at `w`. -/
@[simp]
theorem wreathClassFunction_apply (σ : Representation R (Perm (Fin k)) M)
    (τ : Representation R (Perm (Fin m)) N) (w : WreathProduct (Perm (Fin k)) (Fin m))
    (hw : wreathEmbedding k m w ∈ (wreathEmbedding k m).range) :
    (σ.wreathClassFunction τ).val ⟨wreathEmbedding k m w, hw⟩ = (σ.wreathRep τ).character w := by
  have h : (⟨wreathEmbedding k m w, hw⟩ : (wreathEmbedding k m).range) =
      MonoidHom.ofInjective (wreathEmbedding_injective k m) w :=
    Subtype.ext (MonoidHom.ofInjective_apply _).symm
  simp [wreathClassFunction, h]

/-- `σ.wreathClassFunction τ` is the character of a representation of the image of the block
embedding: `σ ≀ τ` composed with the inverse of the isomorphism from `Sₖ ≀ Sₘ` to this image. -/
theorem wreathClassFunction_eq_ofCharacter (σ : Representation R (Perm (Fin k)) M)
    (τ : Representation R (Perm (Fin m)) N) :
    σ.wreathClassFunction τ = ClassFunction.ofCharacter ((σ.wreathRep τ).comp
      (MonoidHom.ofInjective (wreathEmbedding_injective k m)).symm.toMonoidHom) :=
  MonoidHom.comap_ofCharacter _ _

end ClassFunction

/-! ### The characteristic of the induced character -/

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The sum over the base group of the terms of the characteristic induced from `σ ≀ τ`, for a fixed
top permutation `v`: it is `(k!)^m χ_τ(v) p_(cyc(v))[ch χ_σ]`. -/
private theorem sum_character_wreathRep_smul_of_stablePsumPart
    (σ : Representation ℂ (Perm (Fin k)) M) (τ : Representation ℂ (Perm (Fin m)) N)
    (v : Perm (Fin m)) :
    ∑ f : Fin m → Perm (Fin k), (σ.wreathRep τ).character ⟨f, v⟩ •
        DirectSum.of _ (m * k) (stablePsumPart ℂ ((partitionEquivConjClasses (m * k)).symm
          (ConjClasses.mk (wreathEmbedding k m ⟨f, v⟩)))) =
      (k.factorial : ℂ) ^ m • τ.character v • plethysm ℂ (symmetricFunction (binomial ℂ))
        (DirectSum.of _ k (stableFrobeniusCharacteristic k (ClassFunction.ofCharacter σ)))
        (DirectSum.of _ m (stablePsumPart ℂ
          ((partitionEquivConjClasses m).symm (ConjClasses.mk v)))) := by
  have := Fintype.ofFinite (orbitRel.Quotient (Subgroup.zpowers v) (Fin m))
  have hc : Fintype.card (orbitRel.Quotient (Subgroup.zpowers v) (Fin m)) ≤ m := by
    simpa [orbitCount_eq_natCard_orbitRelQuotient_zpowers, Nat.card_eq_fintype_card] using
      v.orbitCount_le_card
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hσ : ∑ π : Perm (Fin k), σ.character π • DirectSum.of _ k (stablePsumPart ℂ
      ((partitionEquivConjClasses k).symm (ConjClasses.mk π))) = (k.factorial : ℂ) •
        (DirectSum.of _ k (stableFrobeniusCharacteristic k (ClassFunction.ofCharacter σ)) :
          SymmetricFunction ℂ) := by
    simp only [stableFrobeniusCharacteristic_eq_inv_factorial_smul_sum, DirectSum.of_smul, map_sum,
      smul_inv_smul₀ hk, ClassFunction.ofCharacter_apply]
  simp only [character_wreathRep, mul_smul, ← Finset.smul_sum]
  rw [sum_prod_smul_of_stablePsumPart_wreathEmbedding ℂ v σ.character, hσ,
    plethysm_of_stablePsumPart_partitionEquivConjClasses_symm_mk]
  simp only [map_smul, Finset.prod_smul, Finset.prod_const, Finset.card_univ,
    symmetricFunction_binomial_adams_apply]
  rw [smul_smul (_ ^ _), pow_sub_mul_pow _ hc, smul_comm]

/-- **The Frobenius characteristic of a character induced from `Sₖ ≀ Sₘ` is a plethysm**: for
`k ≥ 1` and complex representations `σ` of `Sₖ` and `τ` of `Sₘ`, the character of `σ ≀ τ`,
moved to the image of the block embedding in `S_(mk)` and induced to `S_(mk)`, has
characteristic `(ch χ_τ)[ch χ_σ]`. The outer function comes from the top group `Sₘ`. -/
theorem of_stableFrobeniusCharacteristic_indClassFunction_wreathClassFunction [NeZero k]
    (σ : Representation ℂ (Perm (Fin k)) M) (τ : Representation ℂ (Perm (Fin m)) N) :
    DirectSum.of _ (m * k) (stableFrobeniusCharacteristic (m * k)
        (Subgroup.indClassFunction (wreathEmbedding k m).range (σ.wreathClassFunction τ))) =
      plethysm ℂ (symmetricFunction (binomial ℂ))
        (DirectSum.of _ k (stableFrobeniusCharacteristic k (ClassFunction.ofCharacter σ)))
        (DirectSum.of _ m (stableFrobeniusCharacteristic m (ClassFunction.ofCharacter τ))) := by
  have hk : (k.factorial : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  rw [wreathClassFunction, stableFrobeniusCharacteristic_indClassFunction_range,
    stableFrobeniusCharacteristic_eq_inv_factorial_smul_sum (ClassFunction.ofCharacter τ)]
  simp only [DirectSum.of_smul, map_sum, map_smul, ClassFunction.ofCharacter_apply,
    SemidirectProduct.sum_univ_eq_sum_sum, sum_character_wreathRep_smul_of_stablePsumPart,
    ← Finset.smul_sum]
  rw [WreathProduct.card, Nat.card_perm, Nat.card_fin, Nat.card_fin, Nat.cast_mul, Nat.cast_pow,
    mul_inv_rev, mul_smul, inv_smul_smul₀ hk]

end Representation

namespace TauCeti.SymmetricFunction

open PreLambdaStructure

/-- **The Frobenius characteristic of a character induced from `Sₖ ≀ Sₘ`, with integer
coefficients**: let `k ≥ 1`, and let `F` and `G` be the symmetric functions over `ℤ` whose images
over `ℂ` are the characteristics of the characters of `τ`, a representation of `Sₘ`, and of `σ`, a
representation of `Sₖ`. Then the image over `ℂ` of the plethysm `F[G]` is the characteristic of the
character of `S_(mk)` induced from `σ ≀ τ`. Such `F` and `G` exist, by
`TauCeti.ClassFunction.ofCharacter_mem_virtualCharacters` and
`TauCeti.mem_virtualCharacters_iff_stableFrobeniusCharacteristic_mem_range`, and are unique, by
`TauCeti.SymmetricFunction.map_injective`. -/
theorem map_plethysm_eq_indClassFunction_wreathClassFunction {k m : ℕ} [NeZero k] {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {σ : Representation ℂ (Perm (Fin k)) M} {τ : Representation ℂ (Perm (Fin m)) N}
    {F G : SymmetricFunction ℤ}
    (hF : map (Int.castRingHom ℂ) F =
      DirectSum.of _ m (stableFrobeniusCharacteristic m (ClassFunction.ofCharacter τ)))
    (hG : map (Int.castRingHom ℂ) G =
      DirectSum.of _ k (stableFrobeniusCharacteristic k (ClassFunction.ofCharacter σ))) :
    map (Int.castRingHom ℂ) (plethysm ℤ (symmetricFunction (binomial ℤ)) G F) =
      DirectSum.of _ (m * k) (stableFrobeniusCharacteristic (m * k)
        (Subgroup.indClassFunction (wreathEmbedding k m).range (σ.wreathClassFunction τ))) := by
  rw [map_plethysm_binomial, hF, hG,
    σ.of_stableFrobeniusCharacteristic_indClassFunction_wreathClassFunction τ]

/-- The plethysm `s_κ[s_μ]` of two Schur functions over `ℤ` has nonnegative Schur coordinates. -/
private theorem schurBasis_repr_plethysm_schurBasis_nonneg (μ κ ν : Σ n : ℕ, n.Partition) :
    0 ≤ (schurBasis ℤ).repr
      (plethysm ℤ (symmetricFunction (binomial ℤ)) (schurBasis ℤ μ) (schurBasis ℤ κ)) ν := by
  obtain ⟨k, μ⟩ := μ
  obtain ⟨m, κ⟩ := κ
  simp only [schurBasis_apply]
  rcases eq_or_ne k 0 with rfl | hk
  · -- `s_∅ = 1` is a line element, so `s_κ[1]` is `1` or `0`
    have h1 : DirectSum.of _ 0 (stableSchur ℤ μ) = (1 : SymmetricFunction ℤ) := by
      rw [stableSchur_eq_stableSymmetricOne, of_stableSymmetricOne]
    rw [h1, plethysm_of_stableSchur_of_isLine (isLine_symmetricFunction_one isLine_binomial_one)]
    split_ifs
    · rw [one_pow, ← h1, ← schurBasis_apply ⟨0, μ⟩]
      exact (schurBasis ℤ).repr_self_nonneg _ ν
    · simp
  · have : NeZero k := ⟨hk⟩
    have h {n : ℕ} (ρ : n.Partition) : map (Int.castRingHom ℂ)
        (DirectSum.of _ n (stableSchur ℤ ρ)) = DirectSum.of _ n (stableFrobeniusCharacteristic n
          (ClassFunction.ofCharacter (spechtModuleℂ ρ).ρ)) := by
      rw [map_of, stableSymmetricMap_stableSchur, stableFrobeniusCharacteristic_spechtCharacter]
    have hmap := map_plethysm_eq_indClassFunction_wreathClassFunction (h κ) (h μ)
    rw [Representation.wreathClassFunction_eq_ofCharacter] at hmap
    exact schurBasis_repr_nonneg_of_map_eq_indClassFunction_ofCharacter hmap ν

/-- **Schur positivity of plethysm**: if the symmetric functions `f` and `g` over `ℤ` have
nonnegative coordinates in the Schur basis, then so has the plethysm `f[g]`. -/
theorem schurBasis_repr_plethysm_nonneg {f g : SymmetricFunction ℤ}
    (hf : ∀ μ, 0 ≤ (schurBasis ℤ).repr f μ) (hg : ∀ μ, 0 ≤ (schurBasis ℤ).repr g μ)
    (ν : Σ n : ℕ, n.Partition) :
    0 ≤ (schurBasis ℤ).repr (plethysm ℤ (symmetricFunction (binomial ℤ)) g f) ν := by
  rw [(schurBasis ℤ).eq_sum_sigma_range_of_repr_nonneg hg]
  exact schurBasis_repr_plethysm_sum_nonneg
    (fun i _ κ μ ↦ schurBasis_repr_plethysm_schurBasis_nonneg i.1 κ μ) hf ν

end TauCeti.SymmetricFunction
