/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.PowerSum
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
public import TauCeti.RepresentationTheory.Symmetric.Specht.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HallInner

/-!
# The finite-variable Frobenius characteristic and Frobenius's formula

For a finite alphabet `σ` of at least `n` letters, the complex class functions of `Sₙ` and the
symmetric homogeneous polynomials of degree `n` in the variables `σ` have bases indexed by the
partitions of `n`. The first basis consists of the characters of the complex Specht modules; the
second consists of the Schur polynomials. The Frobenius characteristic is the linear equivalence
taking one basis to the other.

Its classical description is the **cycle-type formula**: the Frobenius characteristic of a class
function `f` is the average of the power-sum products over the cycle types,

`ch(f) = (1 / n!) · ∑_{π ∈ Sₙ} f(π) · p_{ρ(π)}`.

That formula rests on **Frobenius's formula**, which expands the power-sum products in the Schur
polynomials with the character table of `Sₙ` as the matrix of coefficients,

`p_ρ = ∑_{λ ⊢ n} χ^λ(ρ) · s_λ`,

and on its inverse `∑_{π ∈ Sₙ} χ^μ(π) · p_{ρ(π)} = n! · s_μ`. Both are proved here, in any finite
alphabet and over any commutative ring, through the monomial symmetric polynomials `m_ν`. The
power sums expand as `p_ρ = ∑_ν ψ^ν(ρ) m_ν` with the permutation characters `ψ^ν` as coefficients
(`TauCeti.psumPart_eq_sum_character_smul_msymm`), and the Schur polynomials as
`s_λ = ∑_ν K_{λν} m_ν` with the Kostka numbers (`TauCeti.schurPoly_eq_sum_kostkaNumber_smul_msymm`).
Young's rule `ψ^ν = ∑_λ K_{λν} χ^λ`
(`TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar`) converts the first expansion
into the second, which is Frobenius's formula; its character-pairing form
`∑_π χ^μ(π) ψ^ν(π) = n! K_{μν}` (`TauCeti.sum_spechtChar_mul_char_permutationModule`) gives the
inverse directly.

Grouping permutations by cycle type gives `ch(f) = ∑_ρ (f(ρ) / z_ρ) p_ρ`. For the inverse formula
we can keep the class sizes `n! / z_ρ` in `ℕ` and then map them to the coefficient ring, so the
grouped identity still holds when `n!` is not invertible.

## Main definitions

* `TauCeti.frobeniusCharacteristic`: the basis-preserving linear equivalence to symmetric
  homogeneous polynomials.

## Main results

* `TauCeti.frobeniusCharacteristic_spechtCharacter`: the image of the character of `S^μ` is
  the Schur polynomial `s_μ`.
* `TauCeti.schurPolyBasis_repr_frobeniusCharacteristic`: each Schur coordinate is the pairing
  with the corresponding Specht character.
* `TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly`: **Frobenius's formula**
  `p_ρ = ∑_λ χ^λ(ρ) s_λ`.
* `TauCeti.sum_spechtChar_smul_psumPart`: **its inverse**, `∑_π χ^μ(π) p_{ρ(π)} = n! s_μ`.
* `TauCeti.factorial_smul_schurPoly_eq_sum_psumPart`: the inverse grouped by cycle type, with
  `TauCeti.schurPoly_eq_sum_smul_psumPart` its normalized form when `n!` is a unit.
* `TauCeti.sum_characterPairing_smul_schurPoly`: the cycle-type formula in every alphabet,
  `∑_μ ⟨χ^μ, f⟩ s_μ = (1 / n!) ∑_π f(π) p_{ρ(π)}`.
* `TauCeti.frobeniusCharacteristic_eq_sum_psumPart` and
  `TauCeti.frobeniusCharacteristic_eq_sum_div_zPart_smul_psumPart`: **the cycle-type formula**
  for the Frobenius characteristic, summed over permutations and over partitions respectively.
* `TauCeti.hallInner_psumPart_schurPolyBasis`: for the Hall inner product `TauCeti.hallInner`,
  `⟨p_ρ, s_μ⟩ = χ^μ(ρ)`.
* `TauCeti.hallInner_psumPart`: **the power sums are orthogonal**, `⟨p_ρ, p_ρ'⟩ = z_ρ δ_{ρρ'}`.
* `TauCeti.hallInner_frobeniusCharacteristic`: **the Frobenius characteristic is an isometry**
  from the character pairing to the Hall inner product.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7, especially (7.2) for the characteristic map and its class-size weights, and the
  expansions between power sums and Schur functions; Section 4 for power-sum orthogonality.
* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 4, §4.1
  (Frobenius's formula) and Appendix A.
-/

public section

namespace TauCeti

variable {n : ℕ} {σ : Type*} [Fintype σ]

section Characteristic

variable (σ)

/-- The finite-variable Frobenius characteristic, for an alphabet `σ` of at least `n` letters, is
the linear equivalence sending the character of each complex Specht module to the Schur polynomial
of the same shape. -/
noncomputable def frobeniusCharacteristic (n : ℕ) (h : n ≤ Fintype.card σ) :
    ClassFunction ℂ (Equiv.Perm (Fin n)) ≃ₗ[ℂ] symmetricHomogeneousSubmodule σ ℂ n :=
  (spechtCharacterBasis n).equiv (schurPolyBasis σ ℂ n) (partitionEquivSchurIndex σ n h)

/-- The Frobenius characteristic takes an irreducible character to its Schur polynomial. -/
@[simp]
theorem frobeniusCharacteristic_spechtCharacter (h : n ≤ Fintype.card σ) (μ : n.Partition) :
    ((frobeniusCharacteristic σ n h (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) :
        symmetricHomogeneousSubmodule σ ℂ n) : MvPolynomial σ ℂ) =
      schurPoly σ ℂ μ := by
  rw [← spechtCharacterBasis_apply, frobeniusCharacteristic, Module.Basis.equiv_apply]
  simpa only [partitionEquivSchurIndex_apply] using
    coe_schurPolyBasis (partitionEquivSchurIndex σ n h μ)

/-- The Schur coefficient of a class function under the Frobenius characteristic is its
character pairing with the corresponding Specht character. This gives an explicit formula for
the map on arbitrary class functions. -/
theorem frobeniusCharacteristic_apply (h : n ≤ Fintype.card σ)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    ((frobeniusCharacteristic σ n h f : symmetricHomogeneousSubmodule σ ℂ n) :
      MvPolynomial σ ℂ) =
      ∑ μ : n.Partition,
        ClassFunction.characterPairing (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) f •
          schurPoly σ ℂ μ := by
  conv_lhs => rw [← (spechtCharacterBasis n).sum_repr f]
  simp [spechtCharacterBasis_repr, frobeniusCharacteristic_spechtCharacter]

/-- The Schur coordinate of a Frobenius characteristic is the pairing with the corresponding
Specht character. -/
@[simp]
theorem schurPolyBasis_repr_frobeniusCharacteristic (h : n ≤ Fintype.card σ)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n)))
    (μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ}) :
    (schurPolyBasis σ ℂ n).repr (frobeniusCharacteristic σ n h f) μ =
      ClassFunction.characterPairing (ClassFunction.ofCharacter (spechtModuleℂ μ.val).ρ) f :=
  schurPolyBasis_repr_of_coe_eq_sum (frobeniusCharacteristic_apply σ h f) μ

end Characteristic

/-! ### Frobenius's formula -/

section Formula

open Equiv MvPolynomial

variable (R : Type*) [CommRing R]

/-- **Frobenius's formula**: the power-sum product of a partition `ρ` of `n` expands in the Schur
polynomials as `p_ρ = ∑_{λ ⊢ n} χ^λ(ρ) s_λ`, the coefficients being the column of `ρ` in the
character table of `Sₙ`. This holds in every finite alphabet and over every commutative ring; the
Schur polynomials of the partitions with more parts than the alphabet has letters vanish. -/
theorem psumPart_eq_sum_spechtCharValue_smul_schurPoly (ρ : n.Partition) :
    psumPart σ R ρ = ∑ l : n.Partition, spechtCharValue l ρ • schurPoly σ R l := by
  obtain ⟨π, hπ⟩ := (partitionEquivConjClasses n ρ).exists_rep
  have hχ (l : n.Partition) : spechtCharValue l ρ = spechtChar l π :=
    spechtCharValue_eq_spechtChar l ρ hπ
  classical
  rw [psumPart_eq_sum_character_smul_msymm R hπ]
  conv_lhs =>
    enter [2, ν]
    rw [char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar, Finset.sum_smul]
  simp_rw [hχ, schurPoly_eq_sum_kostkaNumber_smul_msymm, Finset.smul_sum, ← smul_assoc,
    zsmul_eq_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- **The inverse of Frobenius's formula**: weighting the power-sum products over the cycle types by
a Specht character recovers the Schur polynomial, `∑_{π ∈ Sₙ} χ^μ(π) p_{ρ(π)} = n! s_μ`. Over a
`ℚ`-algebra this says that `(1 / n!) ∑_π χ^μ(π) p_{ρ(π)}` is `s_μ`. -/
theorem sum_spechtChar_smul_psumPart (μ : n.Partition) :
    ∑ π : Perm (Fin n), spechtChar μ π • psumPart σ R π.partition =
      n.factorial • schurPoly σ R μ := by
  classical
  have hπ (π : Perm (Fin n)) :=
    ((partitionEquivConjClasses n).apply_symm_apply (ConjClasses.mk π)).symm
  simp_rw [← psumPart_eq_psumPart_partition R (hπ _), psumPart_eq_sum_character_smul_msymm R (hπ _),
    schurPoly_eq_sum_kostkaNumber_smul_msymm, Finset.smul_sum, ← smul_assoc, zsmul_eq_mul,
    nsmul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  exact sum_spechtChar_mul_char_permutationModule μ ν

/-- Group the weighted power-sum products by conjugacy class, counting fixed points as
parts of size one. The class size `n! / z_ρ` is computed before casting to `S`. -/
private theorem sum_smul_psumPart_partition {S : Type*} [CommSemiring S] (w : n.Partition → S) :
    ∑ π : Perm (Fin n), w ((partitionEquivConjClasses n).symm (ConjClasses.mk π)) •
        psumPart σ S π.partition =
      ∑ ρ : n.Partition, (((n.factorial / zPart ρ : ℕ) : S) * w ρ) • psumPart σ S ρ := by
  classical
  let g (ρ : n.Partition) := w ρ • psumPart σ S ρ
  have h := ClassFunction.sum_eq_sum_conjClasses
    (ClassFunction.ofConjClasses fun C => g ((partitionEquivConjClasses n).symm C))
  rw [← (partitionEquivConjClasses n).sum_comp] at h
  simpa only [ClassFunction.ofConjClasses_apply, ClassFunction.toConjClasses_ofConjClasses,
    Equiv.symm_apply_apply, g, psumPart_partitionEquivConjClasses_symm_mk,
    card_carrier_partitionEquivConjClasses, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using h

/-- **The integral inverse Frobenius formula**, grouped by cycle type:
`n! s_μ = ∑_ρ (n! / z_ρ) χ^μ(ρ) p_ρ`. The quotient is exact in `ℕ`
(`TauCeti.zPart_dvd_factorial`), so this holds in every characteristic and every finite alphabet. -/
theorem factorial_smul_schurPoly_eq_sum_psumPart (μ : n.Partition) :
    (n.factorial : R) • schurPoly σ R μ =
      ∑ ρ : n.Partition, (((n.factorial / zPart ρ : ℕ) : R) * (spechtCharValue μ ρ : R)) •
        psumPart σ R ρ := by
  rw [Nat.cast_smul_eq_nsmul, ← sum_spechtChar_smul_psumPart,
    ← sum_smul_psumPart_partition (fun ρ => (spechtCharValue μ ρ : R))]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [spechtCharValue_eq_spechtChar μ _
    ((partitionEquivConjClasses n).apply_symm_apply (ConjClasses.mk π)).symm,
    Int.cast_smul_eq_zsmul]

/-- When `n!` is a unit, dividing the class sizes by `n!` gives the reciprocal centralizer
orders in the coefficient semiring. -/
private theorem sum_factorial_div_zPart_smul_psumPart {S : Type*} [CommSemiring S]
    (h : IsUnit (n.factorial : S)) (w : n.Partition → S) :
    ∑ ρ : n.Partition, (((n.factorial / zPart ρ : ℕ) : S) * w ρ) • psumPart σ S ρ =
      (n.factorial : S) • ∑ ρ : n.Partition, (w ρ * Ring.inverse (zPart ρ : S)) •
        psumPart σ S ρ := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hz : IsUnit (zPart ρ : S) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (zPart_dvd_factorial ρ)) h
  rw [smul_smul, ← card_carrier_partitionEquivConjClasses ρ,
    ← card_carrier_partitionEquivConjClasses_mul_zPart ρ, Nat.cast_mul, mul_mul_mul_comm,
    Ring.mul_inverse_cancel _ hz, mul_one]

/-- **The normalized inverse Frobenius formula** in every finite alphabet when `n!` is a unit.
In a `ℚ`-algebra, `IsUnit.natCast_factorial_of_algebra` supplies the hypothesis and
`IsUnit.map_ringInverse` identifies the coefficient with the image of `χ^μ(ρ) / z_ρ` in `ℚ`. -/
theorem schurPoly_eq_sum_smul_psumPart (h : IsUnit (n.factorial : R)) (μ : n.Partition) :
    schurPoly σ R μ = ∑ ρ : n.Partition,
      ((spechtCharValue μ ρ : R) * Ring.inverse (zPart ρ : R)) • psumPart σ R ρ := by
  rw [← h.smul_left_cancel, factorial_smul_schurPoly_eq_sum_psumPart]
  exact sum_factorial_div_zPart_smul_psumPart h (fun ρ => (spechtCharValue μ ρ : R))

end Formula

/-! ### The cycle-type formula -/

section CycleType

open Equiv MvPolynomial

variable (σ)

/-- **The cycle-type formula in every alphabet**: weighting the Schur polynomials by the character
pairings of a class function `f` of `Sₙ` gives `(1 / n!) ∑_{π ∈ Sₙ} f(π) p_{ρ(π)}`. There is no
condition on the number of letters; when there are at least `n`, the left side is the Frobenius
characteristic of `f` (`TauCeti.frobeniusCharacteristic_eq_sum_psumPart`). -/
theorem sum_characterPairing_smul_schurPoly (f : ClassFunction ℂ (Perm (Fin n))) :
    ∑ μ : n.Partition,
        ClassFunction.characterPairing (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) f •
          schurPoly σ ℂ μ =
      (n.factorial : ℂ)⁻¹ •
        ∑ π : Perm (Fin n), (f : Perm (Fin n) → ℂ) π • psumPart σ ℂ π.partition := by
  -- both sides are linear in `f`, and they agree on the basis of Specht characters
  let L : ClassFunction ℂ (Perm (Fin n)) →ₗ[ℂ] MvPolynomial σ ℂ :=
    (n.factorial : ℂ)⁻¹ • (Fintype.linearCombination ℂ fun π : Perm (Fin n) =>
      psumPart σ ℂ π.partition) ∘ₗ (ClassFunction ℂ (Perm (Fin n))).subtype
  have hL : (spechtCharacterBasis n).constr ℂ (schurPoly σ ℂ) = L := by
    refine (spechtCharacterBasis n).ext fun μ => ?_
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [Module.Basis.constr_basis]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, spechtCharacterBasis_apply, L,
      LinearMap.smul_apply, Fintype.linearCombination_apply, ClassFunction.ofCharacter_apply,
      FDRep.character_ρ, character_spechtModuleℂ_intCast, Int.cast_smul_eq_zsmul,
      sum_spechtChar_smul_psumPart, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hfac,
      one_smul]
  simpa only [Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply,
    spechtCharacterBasis_repr, L, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, Fintype.linearCombination_apply] using congr($hL f)

/-- **The cycle-type formula for the Frobenius characteristic**: the Frobenius characteristic of a
class function `f` of `Sₙ` is `(1 / n!) ∑_{π ∈ Sₙ} f(π) p_{ρ(π)}`, the average of the power-sum
products over the cycle types weighted by `f`. -/
theorem frobeniusCharacteristic_eq_sum_psumPart (h : n ≤ Fintype.card σ)
    (f : ClassFunction ℂ (Perm (Fin n))) :
    ((frobeniusCharacteristic σ n h f : symmetricHomogeneousSubmodule σ ℂ n) :
      MvPolynomial σ ℂ) =
      (n.factorial : ℂ)⁻¹ •
        ∑ π : Perm (Fin n), (f : Perm (Fin n) → ℂ) π • psumPart σ ℂ π.partition := by
  rw [frobeniusCharacteristic_apply, sum_characterPairing_smul_schurPoly]

/-- **The Frobenius characteristic grouped by cycle type** (Macdonald, I.7, (7.2)):
the coefficient of `p_ρ` is the value of `f` on the class of type `ρ` divided by the
centralizer order `z_ρ`. -/
theorem frobeniusCharacteristic_eq_sum_div_zPart_smul_psumPart (h : n ≤ Fintype.card σ)
    (f : ClassFunction ℂ (Perm (Fin n))) :
    (frobeniusCharacteristic σ n h f : MvPolynomial σ ℂ) =
      ∑ ρ : n.Partition,
        (ClassFunction.toConjClasses f (partitionEquivConjClasses n ρ) / (zPart ρ : ℂ)) •
          psumPart σ ℂ ρ := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  let w (ρ : n.Partition) := ClassFunction.toConjClasses f (partitionEquivConjClasses n ρ)
  have hsum := (sum_smul_psumPart_partition (σ := σ) w).trans
    (sum_factorial_div_zPart_smul_psumPart hn.isUnit w)
  simp only [w, Equiv.apply_symm_apply, ClassFunction.toConjClasses_mk, Ring.inverse_eq_inv,
    ← div_eq_mul_inv] at hsum
  rw [frobeniusCharacteristic_eq_sum_psumPart, hsum, smul_smul, inv_mul_cancel₀ hn, one_smul]

end CycleType

/-! ### The Hall inner product -/

section HallInner

open Equiv MvPolynomial

variable {R : Type*} [CommRing R]

/-- **A power sum pairs with a Schur polynomial to a character value**: `⟨p_ρ, s_μ⟩ = χ^μ(ρ)` for
the Hall inner product, over every commutative ring.  This is Frobenius's formula
`p_ρ = ∑_λ χ^λ(ρ) s_λ` read in the Schur basis.  It is not a `simp` lemma:
`TauCeti.hallInner_schurPolyBasis_right` already reduces the left side to a Schur coordinate. -/
theorem hallInner_psumPart_schurPolyBasis (ρ : n.Partition)
    (μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ}) :
    hallInner σ R n ⟨psumPart σ R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩
      (schurPolyBasis σ R n μ) = spechtCharValue μ.val ρ := by
  rw [hallInner_schurPolyBasis_right]
  refine schurPolyBasis_repr_of_coe_eq_sum (c := fun l => (spechtCharValue l ρ : R)) ?_ μ
  simp only [Int.cast_smul_eq_zsmul]
  exact psumPart_eq_sum_spechtCharValue_smul_schurPoly R ρ

/-- **The power sums are orthogonal for the Hall inner product**: in an alphabet of at least `n`
letters, `⟨p_ρ, p_ρ'⟩ = z_ρ δ_{ρρ'}`, where `z_ρ = ∏ᵢ i^{mᵢ} mᵢ!` is the order of the centralizer
of a permutation of cycle type `ρ` (`TauCeti.zPart`).  This holds over every commutative ring: by
`TauCeti.hallInner_psumPart_schurPolyBasis` it is the column orthogonality of the character table
of `Sₙ`.  With fewer letters the formula can fail: the family of the power sums of all partitions
of `n` is then larger than the Schur basis, so it is linearly dependent over a nontrivial ring. -/
@[simp]
theorem hallInner_psumPart (h : n ≤ Fintype.card σ) (ρ ρ' : n.Partition) :
    hallInner σ R n ⟨psumPart σ R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩
        ⟨psumPart σ R ρ', psumPart_mem_symmetricHomogeneousSubmodule R ρ'⟩ =
      if ρ = ρ' then (zPart ρ : R) else 0 := by
  have hcard (μ : n.Partition) : μ.parts.card ≤ Fintype.card σ := μ.card_parts_le.trans h
  rw [hallInner_apply]
  simp only [← hallInner_schurPolyBasis_right, hallInner_psumPart_schurPolyBasis]
  rw [Fintype.sum_equiv (Equiv.subtypeUnivEquiv hcard)
    (fun μ => (spechtCharValue μ.val ρ : R) * spechtCharValue μ.val ρ')
    (fun μ => (spechtCharValue μ ρ : R) * spechtCharValue μ ρ') fun _ => rfl]
  have hc := congrArg (Int.cast : ℤ → R) (symmetricCharacterTable_column_orthogonality ρ ρ')
  push_cast [symmetricCharacterTable_apply] at hc
  exact hc

/-- **The Frobenius characteristic is an isometry**: it carries the character pairing
`⟨f, g⟩ = (1 / n!) ∑_π f(π) g(π⁻¹)` of class functions of `Sₙ` to the Hall inner product of
symmetric polynomials.  Both forms make the bases matched by the Frobenius characteristic
orthonormal: the characters of the Specht modules and the Schur polynomials. -/
@[simp]
theorem hallInner_frobeniusCharacteristic (h : n ≤ Fintype.card σ)
    (f g : ClassFunction ℂ (Perm (Fin n))) :
    hallInner σ ℂ n (frobeniusCharacteristic σ n h f) (frobeniusCharacteristic σ n h g) =
      ClassFunction.characterPairing f g := by
  have key : (hallInner σ ℂ n).compl₁₂ (frobeniusCharacteristic σ n h).toLinearMap
      (frobeniusCharacteristic σ n h).toLinearMap = ClassFunction.characterPairing := by
    refine LinearMap.BilinForm.ext_basis (spechtCharacterBasis n) fun μ ν => ?_
    have hν := spechtCharacterBasis_repr (spechtCharacterBasis n ν) μ
    rw [← spechtCharacterBasis_apply, Module.Basis.repr_self] at hν
    rw [← hν, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, frobeniusCharacteristic,
      Module.Basis.equiv_apply, Module.Basis.equiv_apply, hallInner_schurPolyBasis,
      Finsupp.single_apply]
    exact if_congr ((partitionEquivSchurIndex σ n h).injective.eq_iff) rfl rfl
  exact congr($key f g)

end HallInner

end TauCeti
