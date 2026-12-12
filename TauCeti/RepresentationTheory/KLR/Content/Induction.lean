/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Content.Basic
public import TauCeti.RingTheory.Idempotents.TensorProduct
public import TauCeti.RingTheory.Morita.Corner.Induction

/-!
# Induction and restriction for fixed-content quiver Hecke algebras

For contents `β` of height `n` and `ν` of height `m`, the idempotent

  `e(β, ν) = ∑_{content i = β, content j = ν} e(ij)`

(`QuiverHeckeAlgebra.concatIdempotent`) is the image of `e(β) ⊗ e(ν)` under concatenation
`Rₙ ⊗ Rₘ → Rₙ₊ₘ`. It lies in the fixed-content algebra `R(β + ν)`
(`QuiverHeckeAlgebra.contentConcatIdempotent`), and concatenation restricts to a unital ring
homomorphism

  `ι : R(β) ⊗ R(ν) → e(β, ν) R(β + ν) e(β, ν)`

(`QuiverHeckeAlgebra.contentConcat`), a non-unital homomorphism `R(β) ⊗ R(ν) → R(β + ν)`.
Its injectivity, which makes it the non-unital embedding of Khovanov–Lauda, needs the basis
theorem and is not proved here. Along `ι`:

* **restriction** `Res_{β,ν} M = e(β, ν) M` is a functor from `R(β + ν)`-modules to
  `R(β) ⊗ R(ν)`-modules (`QuiverHeckeAlgebra.restrictionFunctor`);
* **induction** `Ind_{β,ν} N = R(β + ν) e(β, ν) ⊗_{R(β) ⊗ R(ν)} N` is a functor in the other
  direction (`QuiverHeckeAlgebra.inductionFunctor`);
* **Frobenius reciprocity**: induction is left adjoint to restriction,
  `Hom(Ind N, M) ≅ Hom(N, Res M)`, `f ↦ (n ↦ f(e(β, ν) ⊗ n))`
  (`QuiverHeckeAlgebra.inductionAdjunction`).

Everything holds over every commutative ring and for all parameters. The tensor product
`R(β) ⊗ R(ν)` is the ordinary tensor product of algebras over `k`. Like the concatenation maps
`Rₙ ⊗ Rₘ → Rₙ₊ₘ` and the content idempotents it is built from, this file assumes the colour set
`I` is finite; infinite colour sets are not covered here.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.KLR.QuiverHeckeAlgebra

universe u₁ u₂ w

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n m : ℕ) (β ν : I →₀ ℕ)

/-! ### The idempotent `e(β, ν)` -/

/-- The idempotent `e(β, ν)` of `Rₙ₊ₘ`: the image under concatenation of the tensor product of
the content idempotents `e(β)` of `Rₙ` and `e(ν)` of `Rₘ`. It is zero unless `β` has height `n`
and `ν` has height `m`. -/
def concatIdempotent : QuiverHeckeAlgebra P (n + m) :=
  concat P n m (contentIdempotent β ⊗ₜ[k] contentIdempotent ν)

theorem concatIdempotent_def :
    concatIdempotent P n m β ν = concat P n m (contentIdempotent β ⊗ₜ[k] contentIdempotent ν) :=
  (rfl)

/-- `e(β, ν)` is the sum of the idempotents `e(ij)` over the sequences `i` of content `β` and `j`
of content `ν`. -/
theorem concatIdempotent_eq_sum :
    concatIdempotent P n m β ν =
      ∑ i : Fin n → I with content i = β, ∑ j : Fin m → I with content j = ν,
        e (P := P) (Fin.append i j) := by
  rw [concatIdempotent_def, contentIdempotent_def, contentIdempotent_def, TensorProduct.sum_tmul,
    map_sum]
  simp only [TensorProduct.tmul_sum, map_sum, concat_e_tmul_e]

theorem isIdempotentElem_concatIdempotent : IsIdempotentElem (concatIdempotent P n m β ν) :=
  ((isIdempotentElem_contentIdempotent β).tmul (isIdempotentElem_contentIdempotent ν)).map
    (concat P n m)

/-- `e(β, ν)` lies under the content idempotent `e(β + ν)`. -/
@[simp]
theorem contentIdempotent_add_mul_concatIdempotent :
    contentIdempotent (β + ν) * concatIdempotent P n m β ν = concatIdempotent P n m β ν := by
  rw [concatIdempotent_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [content_append, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]

@[simp]
theorem concatIdempotent_mul_contentIdempotent_add :
    concatIdempotent P n m β ν * contentIdempotent (β + ν) = concatIdempotent P n m β ν := by
  rw [← (isMulCentral_contentIdempotent (β + ν)).comm,
    contentIdempotent_add_mul_concatIdempotent]

/-! ### Concatenation of fixed-content algebras -/

variable {P n m β ν}

/-- The image under concatenation of a tensor of elements of `R(β)` and `R(ν)` is absorbed by
`e(β, ν)` on the left. -/
theorem concatIdempotent_mul_concat_tmul
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner)
    (y : (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    concatIdempotent P n m β ν * concat P n m (x.val ⊗ₜ[k] y.val) =
      concat P n m (x.val ⊗ₜ[k] y.val) := by
  rw [concatIdempotent_def, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    IsIdempotentElem.mul_corner_val, IsIdempotentElem.mul_corner_val]

/-- The image under concatenation of a tensor of elements of `R(β)` and `R(ν)` is absorbed by
`e(β, ν)` on the right. -/
theorem concat_tmul_mul_concatIdempotent
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner)
    (y : (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    concat P n m (x.val ⊗ₜ[k] y.val) * concatIdempotent P n m β ν =
      concat P n m (x.val ⊗ₜ[k] y.val) := by
  rw [concatIdempotent_def, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    IsIdempotentElem.corner_val_mul, IsIdempotentElem.corner_val_mul]

/-- Concatenation of fixed-content elements, before restricting its codomain: the linear map
`x ⊗ y ↦ ι(x ⊗ y)` from `R(β) ⊗ R(ν)` to `Rₙ₊ₘ`. -/
private def concatVal :
    (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner →ₗ[k]
        QuiverHeckeAlgebra P (n + m) :=
  (concat P n m).toLinearMap ∘ₗ TensorProduct.map
    (isIdempotentElem_contentIdempotent β).cornerValLinearMap
    (isIdempotentElem_contentIdempotent ν).cornerValLinearMap

private theorem concatVal_tmul
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner)
    (y : (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    concatVal (x ⊗ₜ[k] y) = concat P n m (x.val ⊗ₜ[k] y.val) := by
  simp [concatVal]

private theorem concatIdempotent_mul_concatVal
    (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    concatIdempotent P n m β ν * concatVal t = concatVal t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [concatVal_tmul, concatIdempotent_mul_concat_tmul]
  | add s t hs ht => rw [map_add, mul_add, hs, ht]

private theorem concatVal_mul_concatIdempotent
    (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    concatVal t * concatIdempotent P n m β ν = concatVal t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [concatVal_tmul, concat_tmul_mul_concatIdempotent]
  | add s t hs ht => rw [map_add, add_mul, hs, ht]

variable (P n m β ν)

/-- The idempotent `e(β, ν)`, as an element of the fixed-content algebra `R(β + ν)`. -/
def contentConcatIdempotent :
    (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner :=
  ⟨concatIdempotent P n m β ν, (Subsemigroup.mem_corner_iff
    (isIdempotentElem_contentIdempotent (β + ν))).2
      ⟨contentIdempotent_add_mul_concatIdempotent P n m β ν,
        concatIdempotent_mul_contentIdempotent_add P n m β ν⟩⟩

@[simp]
theorem val_contentConcatIdempotent :
    (contentConcatIdempotent P n m β ν).val = concatIdempotent P n m β ν := (rfl)

theorem isIdempotentElem_contentConcatIdempotent :
    IsIdempotentElem (contentConcatIdempotent P n m β ν) :=
  Subtype.ext (isIdempotentElem_concatIdempotent P n m β ν)

variable {P n m β ν}

private theorem concatVal_mem_corner
    (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    concatVal t ∈ Subsemigroup.corner (contentIdempotent (P := P) (n := n + m) (β + ν)) :=
  (Subsemigroup.mem_corner_iff (isIdempotentElem_contentIdempotent (β + ν))).2
    ⟨by rw [← concatIdempotent_mul_concatVal t, ← mul_assoc,
        contentIdempotent_add_mul_concatIdempotent],
      by rw [← concatVal_mul_concatIdempotent t, mul_assoc,
        concatIdempotent_mul_contentIdempotent_add]⟩

private theorem concatVal_mul
    (s t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    concatVal (s * t) = concatVal s * concatVal t :=
  LinearMap.map_mul_of_map_mul_tmul (fun x₁ x₂ y₁ y₂ ↦ by
    rw [concatVal_tmul, concatVal_tmul, concatVal_tmul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, IsIdempotentElem.Corner.val_mul,
      IsIdempotentElem.Corner.val_mul]) s t

variable (P n m β ν)

/-- **Concatenation of fixed-content quiver Hecke algebras**: the unital ring homomorphism
`ι : R(β) ⊗ R(ν) → e(β, ν) R(β + ν) e(β, ν)`, `x ⊗ y ↦ concat (x ⊗ y)`. Composed with the
inclusion of the corner it is a non-unital ring homomorphism `R(β) ⊗ R(ν) → R(β + ν)` with
`ι(1 ⊗ 1) = e(β, ν)`. -/
def contentConcat :
    (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner →+*
        (isIdempotentElem_contentConcatIdempotent P n m β ν).Corner where
  toFun t := ⟨⟨concatVal t, concatVal_mem_corner t⟩,
    (Subsemigroup.mem_corner_iff (isIdempotentElem_contentConcatIdempotent P n m β ν)).2
      ⟨Subtype.ext (concatIdempotent_mul_concatVal t),
        Subtype.ext (concatVal_mul_concatIdempotent t)⟩⟩
  map_one' := Subtype.ext (Subtype.ext ((congrArg concatVal Algebra.TensorProduct.one_def).trans
    ((concatVal_tmul 1 1).trans (concatIdempotent_def P n m β ν).symm)))
  map_mul' s t := Subtype.ext (Subtype.ext (concatVal_mul s t))
  map_zero' := Subtype.ext (Subtype.ext (map_zero concatVal))
  map_add' s t := Subtype.ext (Subtype.ext (map_add concatVal s t))

/-- `ι(x ⊗ y)`, read in `Rₙ₊ₘ`, is the concatenation of `x` and `y`. -/
@[simp]
theorem val_val_contentConcat_tmul
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner)
    (y : (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    (contentConcat P n m β ν (x ⊗ₜ[k] y)).val.val = concat P n m (x.val ⊗ₜ[k] y.val) :=
  concatVal_tmul x y

/-! ### Induction, restriction and Frobenius reciprocity -/

/-- **Restriction** `Res_{β,ν} M = e(β, ν) M`, from modules over `R(β + ν)` to modules over
`R(β) ⊗ R(ν)`, which acts on `e(β, ν) M` through concatenation. -/
abbrev restrictionFunctor :
    ModuleCat.{w} (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner ⥤
      ModuleCat.{w} ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
        (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :=
  (isIdempotentElem_contentConcatIdempotent P n m β ν).cornerFunctor ⋙
    ModuleCat.restrictScalars (contentConcat P n m β ν)

/-- **Induction** `Ind_{β,ν} N = R(β + ν) e(β, ν) ⊗_{R(β) ⊗ R(ν)} N`, from modules over
`R(β) ⊗ R(ν)` to modules over `R(β + ν)`. -/
abbrev inductionFunctor :
    ModuleCat.{w} ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
        (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) ⥤
      ModuleCat.{max u₁ u₂ w}
        (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner :=
  IsIdempotentElem.Induction.functor (isIdempotentElem_contentConcatIdempotent P n m β ν)
    (contentConcat P n m β ν)

/-- **Frobenius reciprocity**: induction `Ind_{β,ν}` is left adjoint to restriction `Res_{β,ν}`.
A homomorphism `f : Ind_{β,ν} N → M` corresponds to `n ↦ f(e(β, ν) ⊗ n)`. -/
def inductionAdjunction :
    inductionFunctor.{u₁, u₂, max u₁ u₂ w} P n m β ν ⊣
      restrictionFunctor.{u₁, u₂, max u₁ u₂ w} P n m β ν :=
  -- The idempotent and `ι` are read off the expected type: elaborating `contentConcat` first
  -- would compare two instance paths to the semiring structure of `R(β) ⊗ R(ν)`.
  IsIdempotentElem.Induction.adjunction.{max u₁ u₂, max u₁ u₂, w}
    (A := (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) _ _

end TauCeti.KLR.QuiverHeckeAlgebra
