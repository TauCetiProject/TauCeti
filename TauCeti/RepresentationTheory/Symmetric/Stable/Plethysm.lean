/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Tensor.WreathProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Embedding
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.RepresentationTheory.Symmetric.Stable.InductionProduct
import TauCeti.RepresentationTheory.Symmetric.Stable.WreathProduct
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Map

/-!
# Plethysm as the characteristic of a character induced from `Sₖ ≀ Sₘ`

Let `σ` and `τ` be finite-dimensional complex representations of the symmetric groups `Sₖ` and
`Sₘ`, with `k ≥ 1`. The representation `σ ≀ τ` of the wreath product `Sₖ ≀ Sₘ` acts on
`(⨂ i : Fin m, M) ⊗ N`, for `M` and `N` the spaces of `σ` and `τ`. The block embedding identifies
`Sₖ ≀ Sₘ` with a subgroup of `S_(mk)`, and inducing the character of `σ ≀ τ` to `S_(mk)` gives a
character whose Frobenius characteristic is the plethysm of the characteristic of `τ` with that of
`σ`:

`ch(Ind χ_(σ ≀ τ)) = (ch χ_τ)[ch χ_σ]`.

The outer function comes from the top group `Sₘ` and the inner function from the group `Sₖ` acting
inside the blocks. The formula makes a plethysm of characteristics of characters the characteristic
of a character, so its coordinates in the Schur basis are multiplicities.

The characteristics lie in the symmetric functions over `ℂ`, where the plethysm is the one for the
binomial λ-ring structure on `ℂ`, with `pₙ[g] = ψ_n(g)`. If symmetric functions `F` and `G` over `ℤ`
have the images `ch χ_τ` and `ch χ_σ` over `ℂ`, then the characteristic of the induced character is
the image of the plethysm `F[G]` over `ℤ`.

## Main definitions

* `Representation.wreathClassFunction`: the character of `σ ≀ τ` as a class function of the image of
  the block embedding of `Sₖ ≀ Sₘ` in `S_(mk)`.

## Main results

* `Representation.of_stableFrobeniusCharacteristic_indClassFunction_wreathClassFunction`: the
  characteristic of the induced character is `(ch χ_τ)[ch χ_σ]`, over `ℂ`.
* `Representation.of_stableFrobeniusCharacteristic_indClassFunction_wreathClassFunction_of_map_eq`:
  it is the image of `F[G]`, for `F` and `G` over `ℤ` with images `ch χ_τ` and `ch χ_σ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8 and Appendix A.
* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of
  Mathematics and its Applications 16, Addison–Wesley, 1981, Chapter 5.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, Chapter 7,
  Appendix 2, Theorem A2.8.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/SymmetricGroupCharacter/WreathInduction.lean`. The proof here follows
  `EnumerativeCombinatorics.charMap_indClassFun_wreathChar` there, which states the theorem for
  rational-valued characters and power series over `ℚ`, and its lemma
  `EnumerativeCombinatorics.sum_fiber` for the sum over the base group.
-/

public section

open Equiv Function MulAction

open TauCeti TauCeti.PreLambdaStructure TauCeti.SymmetricFunction

namespace Representation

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

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]

/-- **The sum over the base group.** For a fixed top permutation `v`, the sum over `f` of the
power-sum products of the cycle types of the block permutations `(f, v)`, weighted by the character
of `σ ≀ τ`, is `(k!)ᵐ χ_τ(v) p_(cyc(v))[ch χ_σ]`. -/
private theorem sum_character_wreathRep_smul_of_stablePsumPart
    (σ : Representation ℂ (Perm (Fin k)) M) (τ : Representation ℂ (Perm (Fin m)) N)
    (v : Perm (Fin m)) :
    ∑ f : Fin m → Perm (Fin k), (σ.wreathRep τ).character ⟨f, v⟩ •
        DirectSum.of _ (m * k) (stablePsumPart ℂ ((partitionEquivConjClasses (m * k)).symm
          (ConjClasses.mk (wreathEmbedding k m ⟨f, v⟩)))) =
      (k.factorial : ℂ) ^ m • τ.character v • plethysm ℂ (symmetricFunction (binomial ℂ))
        (DirectSum.of (fun n ↦ stableSymmetricSubmodule ℂ n) k
          (stableFrobeniusCharacteristic k (ClassFunction.ofCharacter σ)))
        (DirectSum.of _ m (stablePsumPart ℂ
          ((partitionEquivConjClasses m).symm (ConjClasses.mk v)))) := by
  classical
  let Q := orbitRel.Quotient (Subgroup.zpowers v) (Fin m)
  let G : SymmetricFunction ℂ :=
    DirectSum.of _ k (stableFrobeniusCharacteristic k (ClassFunction.ofCharacter σ))
  let F (q : Q) (g : Perm (Fin k)) : SymmetricFunction ℂ :=
    σ.character g • adams ℂ (minimalPeriod v q.out) (DirectSum.of _ k (stablePsumPart ℂ
      ((partitionEquivConjClasses k).symm (ConjClasses.mk g))))
  -- a cycle of length `ℓ` contributes `k! ψ_ℓ(ch χ_σ)`
  have hF (q : Q) : ∑ g, F q g = (k.factorial : ℂ) • adams ℂ (minimalPeriod v q.out) G := by
    rw [← map_smul, ← DirectSum.of_smul, stableFrobeniusCharacteristic_eq_inv_factorial_smul_sum,
      smul_inv_smul₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
    simp only [F, map_sum, map_smul, DirectSum.of_smul, ClassFunction.ofCharacter_apply]
  -- `p_(cyc(v))[g]` is the product of `ψ_ℓ(g)` over the cycles of `v`
  have hG : plethysm ℂ (symmetricFunction (binomial ℂ)) G (DirectSum.of _ m (stablePsumPart ℂ
      ((partitionEquivConjClasses m).symm (ConjClasses.mk v)))) =
        ∏ q : Q, adams ℂ (minimalPeriod v q.out) G := by
    simp only [plethysm_of_stablePsumPart, parts_partitionEquivConjClasses_symm_mk,
      ← Perm.fullCycleType_def, Perm.fullCycleType_eq_map_minimalPeriod_out, Multiset.map_map,
      comp_def, symmetricFunction_binomial_adams_apply, Finset.prod_map_val, Q]
  have hcard : Fintype.card (orbitRel.Quotient (Subgroup.zpowers v) (Fin m)) ≤ m :=
    (Fintype.card_quotient_le _).trans_eq (Fintype.card_fin m)
  simp only [character_wreathRep, of_stablePsumPart_wreathEmbedding, mul_smul, ← Finset.smul_sum,
    ← Finset.prod_smul]
  rw [WreathProduct.sum_prod_cycleProduct v F, hG, smul_comm]
  refine congrArg (τ.character v • ·) ?_
  simp only [hF, Finset.prod_smul, Finset.prod_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rw [← map_natCast (algebraMap ℂ (SymmetricFunction ℂ)), ← map_pow, ← Algebra.smul_def, smul_smul,
    pow_sub_mul_pow _ hcard]

variable [NeZero k]

/-- **The characteristic of a character induced from `Sₖ ≀ Sₘ` is a plethysm**: for
finite-dimensional complex representations `σ` of `Sₖ` and `τ` of `Sₘ`, with `k ≠ 0`, the Frobenius
characteristic of the character of `σ ≀ τ` induced to `S_(mk)` is `(ch χ_τ)[ch χ_σ]`, the plethysm
of the characteristic of `τ` with the characteristic of `σ`. -/
theorem of_stableFrobeniusCharacteristic_indClassFunction_wreathClassFunction
    (σ : Representation ℂ (Perm (Fin k)) M) (τ : Representation ℂ (Perm (Fin m)) N) :
    DirectSum.of _ (m * k) (stableFrobeniusCharacteristic (m * k)
        (Subgroup.indClassFunction (wreathEmbedding k m).range (σ.wreathClassFunction τ))) =
      plethysm ℂ (symmetricFunction (binomial ℂ))
        (DirectSum.of (fun n ↦ stableSymmetricSubmodule ℂ n) k
          (stableFrobeniusCharacteristic k (ClassFunction.ofCharacter σ)))
        (DirectSum.of _ m (stableFrobeniusCharacteristic m (ClassFunction.ofCharacter τ))) := by
  have hcard : (Nat.card (WreathProduct (Perm (Fin k)) (Fin m)) : ℂ)⁻¹ * (k.factorial : ℂ) ^ m =
      (m.factorial : ℂ)⁻¹ := by
    have : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [WreathProduct.card, Nat.card_perm, Nat.card_fin, Nat.card_fin]
    push_cast
    field
  rw [wreathClassFunction, stableFrobeniusCharacteristic_indClassFunction_range,
    stableFrobeniusCharacteristic_eq_inv_factorial_smul_sum (ClassFunction.ofCharacter τ),
    (SemidirectProduct.equivProd.symm.sum_comp _).symm.trans (Fintype.sum_prod_type_right _)]
  simp only [map_sum, DirectSum.of_smul, map_smul, ClassFunction.ofCharacter_apply,
    SemidirectProduct.equivProd, coe_fn_symm_mk, sum_character_wreathRep_smul_of_stablePsumPart,
    ← Finset.smul_sum]
  rw [smul_smul, hcard]

/-- **The characteristic of a character induced from `Sₖ ≀ Sₘ` is the image of a plethysm over
`ℤ`**: let `σ` and `τ` be finite-dimensional complex representations of `Sₖ` and `Sₘ`, with `k ≠ 0`,
and let `F` and `G` be symmetric functions with integer coefficients whose images over `ℂ` are the
Frobenius characteristics of `τ` and of `σ`. Then the characteristic of the character of `σ ≀ τ`
induced to `S_(mk)` is the image over `ℂ` of the plethysm `F[G]`. Such `F` and `G` exist, by
`TauCeti.ClassFunction.ofCharacter_mem_virtualCharacters` and
`TauCeti.mem_virtualCharacters_iff_stableFrobeniusCharacteristic_mem_range`, and are unique, by
`TauCeti.SymmetricFunction.map_injective`. -/
theorem of_stableFrobeniusCharacteristic_indClassFunction_wreathClassFunction_of_map_eq
    (σ : Representation ℂ (Perm (Fin k)) M) (τ : Representation ℂ (Perm (Fin m)) N)
    {F G : SymmetricFunction ℤ}
    (hF : map (Int.castRingHom ℂ) F =
      DirectSum.of _ m (stableFrobeniusCharacteristic m (ClassFunction.ofCharacter τ)))
    (hG : map (Int.castRingHom ℂ) G =
      DirectSum.of _ k (stableFrobeniusCharacteristic k (ClassFunction.ofCharacter σ))) :
    DirectSum.of _ (m * k) (stableFrobeniusCharacteristic (m * k)
        (Subgroup.indClassFunction (wreathEmbedding k m).range (σ.wreathClassFunction τ))) =
      map (Int.castRingHom ℂ) (plethysm ℤ (symmetricFunction (binomial ℤ)) G F) := by
  rw [map_plethysm_binomial, hF, hG,
    of_stableFrobeniusCharacteristic_indClassFunction_wreathClassFunction]

end Representation
