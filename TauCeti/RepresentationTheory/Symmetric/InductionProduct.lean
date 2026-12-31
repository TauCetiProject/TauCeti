/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.External.Product
public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.RepresentationTheory.CharacterTable.External.Basic
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# The induction product of class functions of symmetric groups

The block embedding `Equiv.Perm.finSumPermHom m n : Sₘ × Sₙ →* S_(m+n)` lets `Sₘ` permute the first
`m` points of `Fin (m + n)` and `Sₙ` the last `n`. For class functions `f` of `Sₘ` and `g` of `Sₙ`,
the **induction product** `f ∘ g` is the class function of `S_(m+n)` induced from the block
subgroup by the external product `(σ, τ) ↦ f(σ) g(τ)`. On characters it is the character of the
representation induced from the external tensor product.

The main theorem says that the Frobenius characteristic turns the induction product into the
product of symmetric polynomials:

`ch(f ∘ g) = ch(f) · ch(g)`,

in every alphabet of at least `m + n` letters. The proof goes through the cycle-type formula
`ch(f) = (1 / n!) ∑_π f(π) p_{ρ(π)}`. Frobenius reciprocity, applied coefficientwise to the
power-sum products, replaces the average of the induced class function over `S_(m+n)` by the
average of the inducing class function over the block subgroup. On that subgroup the power-sum
product of `σ ⊕ τ` is `p_{ρ(σ)} p_{ρ(τ)}`, because the cycle type of a block permutation is the
union of the cycle types of its blocks, and the average splits as a product.

## Main definitions

* `TauCeti.ClassFunction.inductionProduct f g`: the induction product of class functions of `Sₘ`
  and `Sₙ`, a class function of `S_(m+n)`.

## Main results

* `RingHom.map_inductionProduct`: changing coefficients commutes with the induction product.
* `TauCeti.ofCharacter_ind_finSumPermHom_externalTensor`: the character of the representation
  induced from `ρ ⊠ σ` along the block embedding is the induction product `χ_ρ ∘ χ_σ`.
* `TauCeti.frobeniusCharacteristic_indClassFunction`: for a subgroup `S` of `Sₙ`, the Frobenius
  characteristic of a class function induced from `S` is the average over `S` of the power-sum
  products, `ch(Ind_S^(Sₙ) F) = (1 / |S|) ∑_(s ∈ S) F(s) p_(ρ(s))`.
* `TauCeti.frobeniusCharacteristic_inductionProduct`: **the Frobenius characteristic is
  multiplicative**, `ch(f ∘ g) = ch(f) · ch(g)`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter I, Section 7,
  formula (7.3) and the proof of (7.4), where the characteristic map is shown to be a ring
  homomorphism for the induction product.
-/

public section

open Equiv MvPolynomial

namespace TauCeti

namespace ClassFunction

variable {k : Type*} [Semiring k] {m n : ℕ}

/-- The **induction product** of a class function `f` of `Sₘ` and a class function `g` of `Sₙ`: the
class function of `S_(m+n)` induced from the block subgroup `Sₘ × Sₙ` by the external product
`(σ, τ) ↦ f(σ) g(τ)`. -/
noncomputable def inductionProduct (f : ClassFunction k (Perm (Fin m)))
    (g : ClassFunction k (Perm (Fin n))) : ClassFunction k (Perm (Fin (m + n))) :=
  Subgroup.indClassFunction (Perm.finSumPermHom m n).range
    (comap (Perm.finSumPermEquivRange m n).symm.toMonoidHom (externalProduct f g))

/-- The induction product is induced from the external product, transported to the block
subgroup along `Equiv.Perm.finSumPermEquivRange`. -/
theorem inductionProduct_def (f : ClassFunction k (Perm (Fin m)))
    (g : ClassFunction k (Perm (Fin n))) :
    inductionProduct f g =
      Subgroup.indClassFunction (Perm.finSumPermHom m n).range
        (comap (Perm.finSumPermEquivRange m n).symm.toMonoidHom (externalProduct f g)) :=
  (rfl)

/-- Changing coefficients commutes with the induction product: the external product uses
multiplication, and induction sums over the cosets without dividing by the subgroup order. -/
@[simp]
theorem _root_.RingHom.map_inductionProduct {k' : Type*} [Semiring k'] (σ : k →+* k')
    (f : ClassFunction k (Perm (Fin m))) (g : ClassFunction k (Perm (Fin n))) :
    map σ (inductionProduct f g) = inductionProduct (map σ f) (map σ g) := by
  let e := (Perm.finSumPermEquivRange m n).symm.toMonoidHom
  have h (F : ClassFunction k (Perm (Fin m) × Perm (Fin n))) :
      (comap e (map σ F)).val = σ.toAddMonoidHom ∘ (comap e F).val := by
    funext x
    simp
  rw [inductionProduct_def, inductionProduct_def, ← map_externalProduct]
  ext π
  rw [map_apply, Subgroup.indClassFunction_apply, Subgroup.indClassFunction_apply, h]
  exact (congrFun (Subgroup.indClassFun_comp _ σ.toAddMonoidHom _) π).symm

/-- The induction product with the zero class function on the left is zero. -/
@[simp]
theorem inductionProduct_zero_left (g : ClassFunction k (Perm (Fin n))) :
    inductionProduct (0 : ClassFunction k (Perm (Fin m))) g = 0 := by
  simp only [inductionProduct_def, externalProduct_zero_left, map_zero]

/-- The induction product with the zero class function on the right is zero. -/
@[simp]
theorem inductionProduct_zero_right (f : ClassFunction k (Perm (Fin m))) :
    inductionProduct f (0 : ClassFunction k (Perm (Fin n))) = 0 := by
  simp only [inductionProduct_def, externalProduct_zero_right, map_zero]

/-- The induction product is additive in its left factor. -/
@[simp]
theorem inductionProduct_add_left (f₁ f₂ : ClassFunction k (Perm (Fin m)))
    (g : ClassFunction k (Perm (Fin n))) :
    inductionProduct (f₁ + f₂) g = inductionProduct f₁ g + inductionProduct f₂ g := by
  simp only [inductionProduct_def, externalProduct_add_left, map_add]

/-- The induction product is additive in its right factor. -/
@[simp]
theorem inductionProduct_add_right (f : ClassFunction k (Perm (Fin m)))
    (g₁ g₂ : ClassFunction k (Perm (Fin n))) :
    inductionProduct f (g₁ + g₂) = inductionProduct f g₁ + inductionProduct f g₂ := by
  simp only [inductionProduct_def, externalProduct_add_right, map_add]

/-- The induction product is linear in its left factor. -/
@[simp]
theorem inductionProduct_smul_left (c : k) (f : ClassFunction k (Perm (Fin m)))
    (g : ClassFunction k (Perm (Fin n))) :
    inductionProduct (c • f) g = c • inductionProduct f g := by
  simp only [inductionProduct_def, externalProduct_smul_left, map_smul]

/-- Over a commutative semiring, the induction product is linear in its right factor. -/
@[simp]
theorem inductionProduct_smul_right {k : Type*} [CommSemiring k] (c : k)
    (f : ClassFunction k (Perm (Fin m))) (g : ClassFunction k (Perm (Fin n))) :
    inductionProduct f (c • g) = c • inductionProduct f g := by
  simp only [inductionProduct_def, externalProduct_smul_right, map_smul]

end ClassFunction

/-! ### Characters of block-induced representations -/

section Character

variable {k V W : Type*} [CommRing k] {m n : ℕ}
  [AddCommGroup V] [Module k V] [Module.Free k V]
  [AddCommGroup W] [Module k W] [Module.Free k W]

/-- **The character of a block-induced representation is the induction product of the
characters**: for representations on free modules of any rank over a commutative ring,
inducing `ρ ⊠ σ` along `Equiv.Perm.finSumPermHom m n` gives the class function `χ_ρ ∘ χ_σ`. -/
@[simp]
theorem ofCharacter_ind_finSumPermHom_externalTensor (ρ : Representation k (Perm (Fin m)) V)
    (σ : Representation k (Perm (Fin n)) W) :
    ClassFunction.ofCharacter
        (Representation.ind (Perm.finSumPermHom m n) (ρ.externalTensor σ)) =
      ClassFunction.inductionProduct (ClassFunction.ofCharacter ρ)
        (ClassFunction.ofCharacter σ) := by
  have he : MonoidHom.ofInjective (Perm.finSumPermHom_injective m n) =
      Perm.finSumPermEquivRange m n :=
    MulEquiv.ext fun p => Subtype.ext (by
      rw [MonoidHom.ofInjective_apply, Perm.coe_finSumPermEquivRange, Perm.finSumPermHom_apply])
  rw [ofCharacter_ind_of_injective (Perm.finSumPermHom_injective m n), he,
    ClassFunction.inductionProduct_def, ClassFunction.ofCharacter_externalTensor]

end Character

/-! ### The Frobenius characteristic of an induced class function -/

variable {σ : Type*} [Fintype σ]

/-- The coefficient of a monomial in the power-sum product of the cycle type, as a class function
of `Sₙ`. -/
private noncomputable def coeffPsumPartClassFunction (n : ℕ) (d : σ →₀ ℕ) :
    ClassFunction ℂ (Perm (Fin n)) :=
  ⟨fun π => (psumPart σ ℂ π.partition).coeff d, ClassFunction.mem_iff.2 fun π c => by
    simp only [psumPart, Perm.parts_partition_conj]⟩

open scoped Classical in
/-- **The Frobenius characteristic of an induced class function** is the average over the
subgroup of the inducing class function weighted by the power-sum products of the cycle types:
for a subgroup `S` of `Sₙ` and a class function `F` of `S`,
`ch(Ind_S^(Sₙ) F) = (1 / |S|) ∑_(s ∈ S) F(s) p_(ρ(s))`. -/
theorem frobeniusCharacteristic_indClassFunction {n : ℕ} (h : n ≤ Fintype.card σ)
    (S : Subgroup (Perm (Fin n))) (F : ClassFunction ℂ S) :
    (frobeniusCharacteristic σ n h (Subgroup.indClassFunction S F) : MvPolynomial σ ℂ) =
      (Nat.card S : ℂ)⁻¹ • ∑ s : S, F.val s • psumPart σ ℂ (s : Perm (Fin n)).partition := by
  have hcard : (Nat.card (Perm (Fin n)) : ℂ) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hG : IsUnit (Nat.card (Perm (Fin n)) : ℂ) :=
    hcard ▸ (Nat.cast_ne_zero.mpr n.factorial_ne_zero).isUnit
  rw [frobeniusCharacteristic_eq_sum_psumPart]
  ext d
  -- Frobenius reciprocity against the class function `π ↦ [x^d] p_(ρ(π))`
  have hd := frobenius_reciprocity_classFunction hG F (coeffPsumPartClassFunction n d)
  simp only [coeffPsumPartClassFunction, psumPart, Perm.parts_partition_inv, hcard] at hd
  simpa only [psumPart, AddMonoidAlgebra.coeff_smul_apply, coeff_sum, smul_eq_mul, Finset.mul_sum,
    Subgroup.indClassFunction_apply] using hd

/-! ### Multiplicativity of the Frobenius characteristic -/

variable {m n : ℕ}

/-- **The Frobenius characteristic is multiplicative**: in an alphabet of at least `m + n` letters,
the Frobenius characteristic of the induction product of class functions `f` of `Sₘ` and `g` of
`Sₙ` is the product of their Frobenius characteristics, `ch(f ∘ g) = ch(f) · ch(g)`. -/
@[simp]
theorem frobeniusCharacteristic_inductionProduct (h : m + n ≤ Fintype.card σ)
    (f : ClassFunction ℂ (Perm (Fin m))) (g : ClassFunction ℂ (Perm (Fin n))) :
    (frobeniusCharacteristic σ (m + n) h (ClassFunction.inductionProduct f g) :
        MvPolynomial σ ℂ) =
      (frobeniusCharacteristic σ m ((Nat.le_add_right m n).trans h) f : MvPolynomial σ ℂ) *
        frobeniusCharacteristic σ n ((Nat.le_add_left n m).trans h) g := by
  classical
  let e := Perm.finSumPermEquivRange m n
  rw [ClassFunction.inductionProduct_def, frobeniusCharacteristic_indClassFunction,
    Perm.card_range_finSumPermHom,
    frobeniusCharacteristic_eq_sum_psumPart, frobeniusCharacteristic_eq_sum_psumPart]
  -- transport the average over the block subgroup to `Sₘ × Sₙ`, where it splits as a product
  rw [Finset.sum_equiv e.toEquiv.symm (t := Finset.univ)
    (g := fun q : Perm (Fin m) × Perm (Fin n) =>
      (f.val q.1 * g.val q.2) • psumPart σ ℂ (Perm.finSumPerm q.1 q.2).partition)
    (fun _ => by simp) fun s _ => ?_]
  · simp only [Fintype.sum_prod_type, psumPart_partition_finSumPerm, smul_mul_smul_comm,
      Finset.sum_mul_sum, Nat.cast_mul, mul_inv]
  · obtain ⟨q, rfl⟩ := e.surjective s
    simp [e]

end TauCeti
