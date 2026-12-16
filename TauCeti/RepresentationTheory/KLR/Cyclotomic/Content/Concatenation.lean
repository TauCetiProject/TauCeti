/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Commuting
public import TauCeti.RingTheory.Idempotents.TensorProduct

/-!
# Fixed-content cyclotomic concatenation

The projection `e(β, ν)` selects the sequences whose initial block has content `β` and
whose final block has content `ν`. It is supported on total content `β + ν`.
The initial-block map restricts to a unital algebra map from `R^Λ(β)` to the corner
at this projection. Taking `ν` to be a simple root gives the scalar action used by
cyclotomic induction `R^Λ(β + αᵢ)e(β,i)`.

The projection can vanish, so the map is not asserted to be injective. All constructions
work over arbitrary commutative rings and for all parameter families.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n m : ℕ)
  (β ν : I →₀ ℕ)

/-- The cyclotomic block projection `e(β,ν)`, with `n` initial and `m` final strands. It is
zero if the specified contents do not have these heights. -/
def concatIdempotent : CyclotomicQuiverHeckeAlgebra P (n + m) Λ :=
  initialBlockMap P Λ n (n + m) (by omega) (mkAlgHom (contentIdempotent β)) *
    finalBlockMap P Λ n m (contentIdempotent ν)

/-- The block projection is the image of the tensor of the two content projections. -/
theorem concatIdempotent_eq_concat :
    concatIdempotent P Λ n m β ν =
      concat P Λ n m (mkAlgHom (contentIdempotent β) ⊗ₜ[k] contentIdempotent ν) :=
  (concat_tmul _ _ _ _).symm

/-- The block projection is a sum of the sequence idempotents with the prescribed two contents. -/
theorem concatIdempotent_eq_sum :
    concatIdempotent P Λ n m β ν =
      ∑ i : Fin n → I with content i = β,
        ∑ j : Fin m → I with content j = ν, mkAlgHom (e (Fin.append i j)) := by
  rw [concatIdempotent_eq_concat]
  simp only [contentIdempotent_def, map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    concat_mkAlgHom_e_tmul_e]
  rw [Finset.sum_comm]

/-- The projection is the product of the two block content projections. -/
theorem concatIdempotent_def :
    concatIdempotent P Λ n m β ν =
      initialBlockMap P Λ n (n + m) (by omega) (mkAlgHom (contentIdempotent β)) *
        finalBlockMap P Λ n m (contentIdempotent ν) :=
  (rfl)

/-- The block projection is idempotent. -/
theorem isIdempotentElem_concatIdempotent :
    IsIdempotentElem (concatIdempotent P Λ n m β ν) := by
  rw [concatIdempotent_eq_concat]
  exact ((isIdempotentElem_mkAlgHom_contentIdempotent β).tmul
    (isIdempotentElem_contentIdempotent ν)).map (concat P Λ n m)

/-- Different pairs of block contents give orthogonal projections. -/
@[simp]
theorem concatIdempotent_mul_concatIdempotent (β' ν' : I →₀ ℕ) :
    concatIdempotent P Λ n m β ν * concatIdempotent P Λ n m β' ν' =
      if β = β' ∧ ν = ν' then concatIdempotent P Λ n m β ν else 0 := by
  simp only [concatIdempotent_eq_concat, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    contentIdempotent_mul_contentIdempotent]
  split_ifs <;> simp_all

/-- A block projection vanishes when either prescribed content has the wrong height. -/
theorem concatIdempotent_eq_zero_of_degree_ne (h : β.degree ≠ n ∨ ν.degree ≠ m) :
    concatIdempotent P Λ n m β ν = 0 := by
  rw [concatIdempotent_eq_concat]
  rcases h with h | h <;> simp [contentIdempotent_eq_zero_of_degree_ne h]

/-- The concatenation projection lies in total content `β + ν`. -/
@[simp]
theorem mkAlgHom_contentIdempotent_mul_concatIdempotent :
    mkAlgHom (contentIdempotent (β + ν)) * concatIdempotent P Λ n m β ν =
      concatIdempotent P Λ n m β ν := by
  rw [concatIdempotent_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← map_mul, contentIdempotent_mul_e]
  simp only [content_append, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,
    ite_true]

/-- The projection is also fixed on the right by the total-content projection. -/
@[simp]
theorem concatIdempotent_mul_mkAlgHom_contentIdempotent :
    concatIdempotent P Λ n m β ν * mkAlgHom (contentIdempotent (β + ν)) =
      concatIdempotent P Λ n m β ν := by
  rw [← (isMulCentral_mkAlgHom_contentIdempotent (β + ν)).comm,
    mkAlgHom_contentIdempotent_mul_concatIdempotent]

/-- Placing the initial content block into the concatenation corner. This gives the unital
scalar action of `R^Λ(β)` on modules cut out by `e(β,ν)`. -/
def contentInitialBlockMap :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Corner →ₐ[k]
      (isIdempotentElem_concatIdempotent P Λ n m β ν).Corner :=
  (isIdempotentElem_mkAlgHom_contentIdempotent β).cornerAlgHomMul
    ((isIdempotentElem_contentIdempotent ν).map (finalBlockMap P Λ n m))
    (initialBlockMap P Λ n (n + m) (by omega))
    (fun x => commute_initialBlockMap_finalBlockMap P Λ n m x _)

/-- The fixed-content map is the initial-block map followed by the final content projection. -/
@[simp]
theorem val_contentInitialBlockMap_apply
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) β).Corner) :
    (contentInitialBlockMap P Λ n m β ν x).val =
      initialBlockMap P Λ n (n + m) (by omega) x.val *
        finalBlockMap P Λ n m (contentIdempotent ν) := by
  exact IsIdempotentElem.val_cornerAlgHomMul_apply _ _ _ _ x

/-- The two-block projection viewed inside the total-content cyclotomic algebra. -/
def contentConcatIdempotent :
    (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n + m) (Λ := Λ) (β + ν)).Corner :=
  (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
    (isMulCentral_mkAlgHom_contentIdempotent (β + ν)) (concatIdempotent P Λ n m β ν)

/-- The block projection inside total content is its central compression. -/
theorem contentConcatIdempotent_def :
    contentConcatIdempotent P Λ n m β ν =
      (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
        (concatIdempotent P Λ n m β ν) := (rfl)

/-- The ambient value of the total-content block projection is the two-block projection. -/
@[simp]
theorem val_contentConcatIdempotent :
    (contentConcatIdempotent P Λ n m β ν).val = concatIdempotent P Λ n m β ν := by
  simp [contentConcatIdempotent, IsIdempotentElem.val_compressAlgHom]

/-- The two-block projection is idempotent inside its total-content algebra. -/
theorem isIdempotentElem_contentConcatIdempotent :
    IsIdempotentElem (contentConcatIdempotent P Λ n m β ν) :=
  (isIdempotentElem_concatIdempotent P Λ n m β ν).map
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν)))

/-- The initial-block scalar map, with its target inside the total-content algebra.
This is the unital map into a corner defining cyclotomic induction. -/
def contentInductionMap :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Corner →ₐ[k]
      (isIdempotentElem_contentConcatIdempotent P Λ n m β ν).Corner :=
  ((isIdempotentElem_concatIdempotent P Λ n m β ν).cornerAlgHom
    (isIdempotentElem_contentConcatIdempotent P Λ n m β ν)
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν)))
    rfl).comp (contentInitialBlockMap P Λ n m β ν)

/-- Initial-block scalars inside the nested corner are obtained by total-content compression. -/
@[simp]
theorem val_contentInductionMap_apply
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) β).Corner) :
    (contentInductionMap P Λ n m β ν x).val =
      (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
        (contentInitialBlockMap P Λ n m β ν x).val :=
  IsIdempotentElem.val_cornerAlgHom_apply _ _ _ _ _

section SequenceIdempotents

variable {P Λ β ν} {n m : ℕ}

/-- The induction map sends the compressed sequence idempotent `e(j)` of content `β` to the sum
of the `e(jl)` over the sequences `l` of content `ν`, that is to `e(j) ⊗ 1` in `R^Λ(β + ν)`. -/
theorem val_contentInductionMap_compress_mkAlgHom_e {j : Fin n → I} (hj : content j = β) :
    (contentInductionMap P Λ n m β ν
        ((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
          (mkAlgHom (e (P := P) j)))).val =
      (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) (β + ν)).compress
        (∑ l : Fin m → I with content l = ν, mkAlgHom (e (P := P) (Fin.append j l))) := by
  rw [val_contentInductionMap_apply, IsIdempotentElem.compressAlgHom_apply,
    val_contentInitialBlockMap_apply, val_compress_mkAlgHom_e hj, ← concat_tmul]
  congr 1
  rw [contentIdempotent_def, TensorProduct.tmul_sum, map_sum]
  simp only [concat_mkAlgHom_e_tmul_e]

/-- The induction map along `mα_i` sends the compressed sequence idempotent `e(j)` of content
`β` to the compressed idempotent `e(j iᵐ)` of the extended sequence. -/
theorem val_contentInductionMap_single_compress_mkAlgHom_e {j : Fin n → I} (hj : content j = β)
    (i : I) (m : ℕ) :
    (contentInductionMap P Λ n (Finsupp.single i m).degree β (Finsupp.single i m)
        ((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
          (mkAlgHom (e (P := P) j)))).val =
      (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) (β + Finsupp.single i m)).compress
        (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))) := by
  rw [val_contentInductionMap_compress_mkAlgHom_e hj]
  congr 1
  generalize hN : (Finsupp.single i m).degree = N
  rw [Finsupp.degree_single] at hN
  subst hN
  simp only [content_eq_single_iff, Finset.filter_eq', Finset.mem_univ, ite_true,
    Finset.sum_singleton]

end SequenceIdempotents

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
