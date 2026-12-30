/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Content.Concatenation
public import TauCeti.RingTheory.Idempotents.Corner.Commuting

/-!
# Fixed-content cyclotomic concatenation

The projection `e(β, ν)` selects the sequences whose initial block has content `β` and
whose final block has content `ν`. It is supported on total content `β + ν`.
The initial-block map restricts to a unital algebra map from `R^Λ(β)` to the corner
at this projection. Taking `ν` to be a simple root gives the scalar action used by
cyclotomic induction `R^Λ(β + αᵢ)e(β,i)`.

The map `blockConcat` sends `z` to `ι(e(β) ⊗ z)`, and `idempotentInductionMap` gives the
initial-block action `x ↦ ι(x ⊗ E)` for any idempotent `E` of the final block. These
generalise the block projection and its initial-block action: taking `E = e(ν)` recovers
`contentConcatIdempotent` by `blockConcat_contentIdempotent` and the ordinary action by
`val_idempotentInductionMap_contentIdempotent`.

The fixed-content quotients for propositionally equal strand counts and contents are identified
by `contentCastAlgEquiv`. Cutting by `e(β, ν)` and then by `e(β + ν, μ)` is cutting by
`e(β, ν + μ)` when every sequence of content `ν + μ` starts with one of content `ν`
(`initialBlockMap_concatIdempotent_mul_concatIdempotent`).

The projection can vanish, so the map is not asserted to be injective. All constructions
work over arbitrary commutative rings and for all parameter families.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

open Sym (content content_append content_eq_single_iff)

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

/-- `e(ν)` on the final block is absorbed by `e(γ, ν)`. -/
@[simp]
theorem finalBlockMap_contentIdempotent_mul_concatIdempotent (γ : I →₀ ℕ) :
    finalBlockMap P Λ n m (contentIdempotent ν) * concatIdempotent P Λ n m γ ν =
      concatIdempotent P Λ n m γ ν := by
  rw [concatIdempotent_def, ← mul_assoc,
    ← (commute_initialBlockMap_finalBlockMap P Λ n m _ _).eq, mul_assoc,
    ((isIdempotentElem_contentIdempotent ν).map (finalBlockMap P Λ n m)).eq]

/-- The block projection `e(β,ν)` commutes with every element placed on the initial strands. -/
theorem commute_concatIdempotent_initialBlockMap (w : CyclotomicQuiverHeckeAlgebra P n Λ) :
    Commute (concatIdempotent P Λ n m β ν) (initialBlockMap P Λ n (n + m) (by omega) w) := by
  rw [concatIdempotent_def]
  exact (((isMulCentral_mkAlgHom_contentIdempotent β).comm w).map _).mul_left
    (commute_initialBlockMap_finalBlockMap P Λ n m w _).symm

/-- The block projection `e(β,ν)` absorbs the initial-block image of the content projection
`e(β)`. -/
@[simp]
theorem concatIdempotent_mul_mkAlgHom_blockMap_contentIdempotent :
    concatIdempotent P Λ n m β ν *
        mkAlgHom (blockMap P 0 n (n + m) (by omega) (contentIdempotent β)) =
      concatIdempotent P Λ n m β ν := by
  rw [← initialBlockMap_mkAlgHom (by omega),
    (commute_concatIdempotent_initialBlockMap P Λ n m β ν _).eq, concatIdempotent_def,
    ← mul_assoc, ← map_mul, (isIdempotentElem_mkAlgHom_contentIdempotent β).eq]

/-- Cut down by the total-content projection, the initial-block action of `b ∈ R^Λ(β)` is the
initial-block image of `b` times the block projection `e(β,ν)`. -/
theorem mkAlgHom_contentIdempotent_mul_val_contentInitialBlockMap
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Corner) :
    mkAlgHom (contentIdempotent (β + ν)) * (contentInitialBlockMap P Λ n m β ν b).val =
      initialBlockMap P Λ n (n + m) (by omega) b.val * concatIdempotent P Λ n m β ν := by
  rw [val_contentInitialBlockMap_apply]
  conv_lhs => rw [← IsIdempotentElem.corner_val_mul _ b]
  rw [map_mul, mul_assoc, ← concatIdempotent_def, ← mul_assoc,
    ((isMulCentral_mkAlgHom_contentIdempotent (β + ν)).comm _).eq, mul_assoc,
    mkAlgHom_contentIdempotent_mul_concatIdempotent]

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

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- The transport `castAlgEquiv` sends a content projection to the content projection of an equal
content. -/
theorem castAlgEquiv_mkAlgHom_contentIdempotent {n m : ℕ} (h : n = m) {γ γ' : I →₀ ℕ}
    (hγ : γ = γ') :
    castAlgEquiv P Λ h (mkAlgHom (contentIdempotent (P := P) (n := n) γ)) =
      mkAlgHom (contentIdempotent γ') := by
  subst h hγ
  simp

/-- The fixed-content cyclotomic quotients for equal strand counts and equal contents are
isomorphic. -/
def contentCastAlgEquiv {n m : ℕ} (h : n = m) {γ γ' : I →₀ ℕ} (hγ : γ = γ') :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) γ).Corner ≃ₐ[k]
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := m) (Λ := Λ) γ').Corner :=
  IsIdempotentElem.cornerAlgEquiv _ _ (castAlgEquiv P Λ h)
    (castAlgEquiv_mkAlgHom_contentIdempotent P Λ h hγ)

/-- On ambient values, `contentCastAlgEquiv` is the initial-block map. -/
@[simp]
theorem val_contentCastAlgEquiv_apply {n m : ℕ} (h : n = m) {γ γ' : I →₀ ℕ} (hγ : γ = γ')
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) γ).Corner) :
    (contentCastAlgEquiv P Λ h hγ x).val = initialBlockMap P Λ n m h.le x.val := by
  rw [contentCastAlgEquiv, IsIdempotentElem.val_cornerAlgEquiv_apply, castAlgEquiv_apply]

/-- The inverse of `contentCastAlgEquiv` is the transport in the other direction. -/
@[simp]
theorem contentCastAlgEquiv_symm {n m : ℕ} (h : n = m) {γ γ' : I →₀ ℕ} (hγ : γ = γ') :
    (contentCastAlgEquiv P Λ h hγ).symm = contentCastAlgEquiv P Λ h.symm hγ.symm :=
  AlgEquiv.ext fun x ↦ Subtype.ext <| by
    rw [val_contentCastAlgEquiv_apply, contentCastAlgEquiv,
      IsIdempotentElem.val_cornerAlgEquiv_symm_apply, castAlgEquiv_symm, castAlgEquiv_apply]

/-- Transport along reflexivity is the identity on the fixed-content algebra. -/
@[simp]
theorem contentCastAlgEquiv_refl (n : ℕ) (γ : I →₀ ℕ) :
    contentCastAlgEquiv P Λ (rfl : n = n) (rfl : γ = γ) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  simp

/-- Successive fixed-content transports compose along the composite equalities. -/
@[simp]
theorem contentCastAlgEquiv_trans {n m l : ℕ} (h : n = m) (h' : m = l)
    {γ γ' γ'' : I →₀ ℕ} (hγ : γ = γ') (hγ' : γ' = γ'') :
    (contentCastAlgEquiv P Λ h hγ).trans (contentCastAlgEquiv P Λ h' hγ') =
      contentCastAlgEquiv P Λ (h.trans h') (hγ.trans hγ') := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  simp

/-- The transport of fixed-content algebras commutes with compression. -/
@[simp]
theorem contentCastAlgEquiv_compressAlgHom {n m : ℕ} (h : n = m) {γ γ' : I →₀ ℕ}
    (hγ : γ = γ') (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    contentCastAlgEquiv P Λ h hγ
        ((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) γ).compressAlgHom
          k (isMulCentral_mkAlgHom_contentIdempotent γ) x) =
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := m) (Λ := Λ) γ').compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent γ') (initialBlockMap P Λ n m h.le x) := by
  rw [IsIdempotentElem.compressAlgHom_apply, IsIdempotentElem.compressAlgHom_apply,
    contentCastAlgEquiv, IsIdempotentElem.cornerAlgEquiv_compress, castAlgEquiv_apply]

section ZeroBlock

/-- With an empty final block of content zero, the block projection `e(β, 0)` is the content
projection `e(β)`. -/
@[simp]
theorem concatIdempotent_zero_right (n : ℕ) (β : I →₀ ℕ) :
    concatIdempotent P Λ n 0 β 0 = mkAlgHom (contentIdempotent β) := by
  rw [concatIdempotent_def, contentIdempotent_zero_zeroStrand, map_one, mul_one]
  exact AlgHom.congr_fun (initialBlockMap_self (P := P) (Λ := Λ) n) _

variable {P Λ} {n m : ℕ} {β ν : I →₀ ℕ}

/-- If the final block is empty, with content zero, the block projection `e(β, ν)` is the unit
of the total-content algebra `R^Λ(β + ν)`. The strand count `m` and content `ν` are only
propositionally zero, as for `ν = (Finsupp.single i 0)` on `(Finsupp.single i 0).degree`
strands. -/
theorem compressAlgHom_concatIdempotent_eq_one (hm : m = 0) (hν : ν = 0) :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n + m) (Λ := Λ)
      (β + ν)).compressAlgHom k (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
      (concatIdempotent P Λ n m β ν) = 1 := by
  subst hm hν
  have he : mkAlgHom (Λ := Λ) (contentIdempotent (P := P) (n := n) β) =
      mkAlgHom (contentIdempotent (β + 0)) := by rw [add_zero]
  rw [concatIdempotent_zero_right, he]
  exact IsIdempotentElem.compressAlgHom_self (R := k) _ _

/-- If the final block is empty, with content zero, the initial-block action of `a ∈ R^Λ(β)` on
`R^Λ(β + ν)` is the transport `contentCastAlgEquiv` of `a`. -/
theorem compressAlgHom_val_contentInitialBlockMap_eq_contentCastAlgEquiv (hm : m = 0)
    (hν : ν = 0)
    (a : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Corner) :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n + m) (Λ := Λ)
      (β + ν)).compressAlgHom k (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
      (contentInitialBlockMap P Λ n m β ν a).val =
      contentCastAlgEquiv P Λ (by omega) (by rw [hν, add_zero]) a := by
  subst hm hν
  -- Keep the target strand count explicit so rewriting matches the initial-block map.
  rw [val_contentInitialBlockMap_apply, contentIdempotent_zero_zeroStrand, map_one, mul_one,
    ← contentCastAlgEquiv_compressAlgHom P Λ (show n = n + 0 from rfl) (add_zero β).symm,
    IsIdempotentElem.compressAlgHom_val]

end ZeroBlock

/-- The image of a two-block projection under the next initial-block map is the product
of its ambient initial-block image and the final content projection. -/
theorem val_contentInitialBlockMap_contentConcatIdempotent (n₁ n₂ n₃ : ℕ)
    (β ν μ : I →₀ ℕ) :
    (contentInitialBlockMap P Λ (n₁ + n₂) n₃ (β + ν) μ
      (contentConcatIdempotent P Λ n₁ n₂ β ν)).val =
      initialBlockMap P Λ (n₁ + n₂) (n₁ + n₂ + n₃) (by omega)
        (concatIdempotent P Λ n₁ n₂ β ν) *
        finalBlockMap P Λ (n₁ + n₂) n₃ (contentIdempotent μ) := by
  rw [val_contentInitialBlockMap_apply, val_contentConcatIdempotent]

section Blocks

variable {P Λ} {n₁ n₂ n₃ M L : ℕ} (β ν μ : I →₀ ℕ) {ρ : I →₀ ℕ}
  (hνμ : ∀ j : Fin (n₂ + n₃) → I, content j = ν + μ →
    content (fun r : Fin n₂ ↦ j (Fin.castAdd n₃ r)) = ν)
include hνμ

/-- **Transitivity of block projections.** Cutting by `e(β,ν)` on the first strands and then by
`e(β + ν, μ)` is cutting by `e(β, ρ)`, `ρ = ν + μ`, provided every sequence of content `ν + μ`
starts with one of content `ν`. -/
theorem initialBlockMap_concatIdempotent_mul_concatIdempotent (hM : n₁ + n₂ = M)
    (hL : n₂ + n₃ = L) (hρ : ν + μ = ρ) :
    initialBlockMap P Λ (n₁ + n₂) (M + n₃) (by omega) (concatIdempotent P Λ n₁ n₂ β ν) *
        concatIdempotent P Λ M n₃ (β + ν) μ =
      initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ L β ρ) := by
  have h := congrArg (mkAlgHom (P := P) (Λ := Λ))
    (QuiverHeckeAlgebra.blockMap_concatIdempotent_mul_concatIdempotent
      β ν μ hνμ hM hL hρ)
  simpa only [concatIdempotent_def, QuiverHeckeAlgebra.concatIdempotent_def,
    QuiverHeckeAlgebra.concat_tmul, map_mul, initialBlockMap_mkAlgHom,
    finalBlockMap_apply] using h

/-- `e(β, ν) e(μ) e(β + ν, μ) = e(β, ρ)`, `ρ = ν + μ`, with `e(β, ν)` and `e(μ)` placed on the
initial and final blocks, provided every sequence of content `ν + μ` starts with one of
content `ν`. -/
theorem initialBlockMap_concatIdempotent_mul_finalBlockMap_mul_concatIdempotent (hM : n₁ + n₂ = M)
    (hL : n₂ + n₃ = L) (hρ : ν + μ = ρ) :
    initialBlockMap P Λ (n₁ + n₂) (M + n₃) (by omega) (concatIdempotent P Λ n₁ n₂ β ν) *
        finalBlockMap P Λ M n₃ (contentIdempotent μ) * concatIdempotent P Λ M n₃ (β + ν) μ =
      initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ L β ρ) := by
  rw [mul_assoc, finalBlockMap_contentIdempotent_mul_concatIdempotent,
    initialBlockMap_concatIdempotent_mul_concatIdempotent β ν μ hνμ hM hL hρ]

/-- The projection `e(β, ν) e(μ)` fixes `e(β, ρ)`, `ρ = ν + μ`, on the left, provided every
sequence of content `ν + μ` starts with one of content `ν`. -/
theorem initialBlockMap_concatIdempotent_mul_finalBlockMap_mul_initialBlockMap_concatIdempotent
    (hM : n₁ + n₂ = M)
    (hL : n₂ + n₃ = L) (hρ : ν + μ = ρ) :
    initialBlockMap P Λ (n₁ + n₂) (M + n₃) (by omega) (concatIdempotent P Λ n₁ n₂ β ν) *
        finalBlockMap P Λ M n₃ (contentIdempotent μ) *
        initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
          (concatIdempotent P Λ n₁ L β ρ) =
      initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ L β ρ) := by
  rw [← initialBlockMap_concatIdempotent_mul_finalBlockMap_mul_concatIdempotent
    β ν μ hνμ hM hL hρ, ← mul_assoc]
  subst hM
  -- The projection `e(β, ν) e(μ)` is the image of the idempotent `e(β, ν)` of `R^Λ(β + ν)`.
  have h := IsIdempotentElem.Corner.isIdempotentElem_val
    ((isIdempotentElem_contentConcatIdempotent P Λ n₁ n₂ β ν).map
      (contentInitialBlockMap P Λ (n₁ + n₂) n₃ (β + ν) μ))
  rw [val_contentInitialBlockMap_contentConcatIdempotent] at h
  rw [h.eq]

/-- The projection `e(β + ν, μ)` fixes `e(β, ρ)`, `ρ = ν + μ`, on the left, provided every
sequence of content `ν + μ` starts with one of content `ν`. -/
theorem concatIdempotent_mul_initialBlockMap_concatIdempotent (hM : n₁ + n₂ = M)
    (hL : n₂ + n₃ = L) (hρ : ν + μ = ρ) :
    concatIdempotent P Λ M n₃ (β + ν) μ *
        initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
          (concatIdempotent P Λ n₁ L β ρ) =
      initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ L β ρ) := by
  rw [← initialBlockMap_concatIdempotent_mul_finalBlockMap_mul_concatIdempotent
    β ν μ hνμ hM hL hρ, ← mul_assoc]
  subst hM
  rw [← val_contentInitialBlockMap_contentConcatIdempotent,
    IsIdempotentElem.mul_corner_val]

end Blocks

section Idempotent

variable (β ν) {n m : ℕ}

/-! ### Concatenation with a fixed initial content -/

/-- The non-unital algebra map `z ↦ ι(e(β) ⊗ z)` from the quiver Hecke algebra on `m` strands to
the cyclotomic algebra of total content `β + ν`: the content projection `e(β)` on the first
`n` strands, `z` on the last `m` strands, cut down by `e(β + ν)`. -/
def blockConcat :
    QuiverHeckeAlgebra P m →ₙₐ[k] (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n + m) (Λ := Λ) (β + ν)).Corner where
  toFun z := (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
      (initialBlockMap P Λ n (n + m) (by omega) (mkAlgHom (contentIdempotent β))) *
    (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν)) (finalBlockMap P Λ n m z)
  map_smul' c z := by simp [mul_smul_comm]
  map_zero' := by simp
  map_add' z w := by simp [mul_add]
  map_mul' z w := by
    -- `a = ι(e(β) ⊗ 1)` is idempotent and commutes with the final block, so
    -- `(a ι(1 ⊗ z)) (a ι(1 ⊗ w)) = a ι(1 ⊗ zw)`.
    set C := (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n + m) (Λ := Λ)
      (β + ν)).compressAlgHom k (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
    set a := C (initialBlockMap P Λ n (n + m) (by omega)
      (mkAlgHom (contentIdempotent β)))
    have hc : Commute (C (finalBlockMap P Λ n m z)) a :=
      ((commute_initialBlockMap_finalBlockMap P Λ _ _ _ _).map C).symm
    have hi : IsIdempotentElem a :=
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (Λ := Λ) β).map
        (C.comp (initialBlockMap P Λ n (n + m) (by omega)))
    rw [map_mul, map_mul, hc.mul_mul_mul_comm, hi.eq]

/-- `ι(e(β) ⊗ z)` is the compression of the cyclotomic concatenation of `e(β)` and `z`. -/
theorem blockConcat_apply (z : QuiverHeckeAlgebra P m) :
    blockConcat P Λ β ν z =
      (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
        (concat P Λ n m (mkAlgHom (contentIdempotent β) ⊗ₜ[k] z)) := by
  -- After splitting the concatenation, both sides are the defining product of `blockConcat`.
  rw [concat_tmul, map_mul]
  rfl

/-- For the content projection `e(ν)` of the final block, `ι(e(β) ⊗ e(ν))` is the block
projection `e(β, ν)` of cyclotomic induction. -/
theorem blockConcat_contentIdempotent :
    blockConcat P Λ β ν (contentIdempotent (P := P) (n := m) ν) =
      contentConcatIdempotent P Λ n m β ν := by
  rw [blockConcat_apply, contentConcatIdempotent_def, concatIdempotent_eq_concat]

/-! ### Induction through an idempotent -/

variable {E : QuiverHeckeAlgebra P m} (hE : IsIdempotentElem E)

/-- The unital action of `R^Λ(β)` on the first strands of the corner of `ι(e(β) ⊗ E)`:
`x ↦ ι(x ⊗ E)`. -/
def idempotentInductionMap :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Corner →ₐ[k]
      (hE.map (blockConcat (n := n) P Λ β ν)).Corner :=
  (isIdempotentElem_mkAlgHom_contentIdempotent β).cornerAlgHomMul
    (hE.map (((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).comp (finalBlockMap P Λ n m)))
    (((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).comp
        (initialBlockMap P Λ n (n + m) (by omega)))
    (fun x ↦ (commute_initialBlockMap_finalBlockMap P Λ _ _ x E).map
      ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))))

/-- The action of `x ∈ R^Λ(β)` is the compression of the concatenation `ι(x ⊗ E)`. -/
@[simp]
theorem val_idempotentInductionMap_apply
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Corner) :
    (idempotentInductionMap P Λ β ν hE x).val =
      (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
        (concat P Λ n m (x.val ⊗ₜ[k] E)) := by
  rw [concat_tmul, map_mul]
  exact IsIdempotentElem.val_cornerAlgHomMul_apply _ _ _ _ x

/-- For `E = e(ν)` the action is that of ordinary cyclotomic induction. -/
theorem val_idempotentInductionMap_contentIdempotent
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Corner) :
    (idempotentInductionMap P Λ β ν (isIdempotentElem_contentIdempotent (n := m) ν) x).val =
      (contentInductionMap P Λ n m β ν x).val := by
  rw [val_idempotentInductionMap_apply, val_contentInductionMap_apply,
    val_contentInitialBlockMap_apply, concat_tmul]

variable {P β ν} in
/-- Right multiplication by `ι(e(β) ⊗ z)` intertwines the actions of `R^Λ(β)` through `E` and
`E'` as soon as `E z = z E'`. -/
theorem val_idempotentInductionMap_mul_blockConcat {E' z : QuiverHeckeAlgebra P m}
    (hE' : IsIdempotentElem E') (hz : E * z = z * E')
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Corner) :
    (idempotentInductionMap P Λ β ν hE x).val * blockConcat P Λ β ν z =
      blockConcat P Λ β ν z * (idempotentInductionMap P Λ β ν hE' x).val := by
  simp only [val_idempotentInductionMap_apply, blockConcat_apply, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, IsIdempotentElem.corner_val_mul,
    IsIdempotentElem.mul_corner_val, hz]

end Idempotent

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
