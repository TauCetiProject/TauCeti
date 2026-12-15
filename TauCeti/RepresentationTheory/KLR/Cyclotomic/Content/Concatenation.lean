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
public import TauCeti.RingTheory.Idempotents.TensorProduct

/-!
# Fixed-content cyclotomic concatenation

The projection `e(β, ν)` selects the sequences whose initial block has content `β` and
whose final block has content `ν`. It is supported on total content `β + ν`.
The initial-block map restricts to a unital algebra map from `R^Λ(β)` to the corner
at this projection. Taking `ν` to be a simple root gives the scalar action used by
cyclotomic induction `R^Λ(β + αᵢ)e(β,i)`.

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
  subst hM hL hρ
  simp only [concatIdempotent_def, finalBlockMap_apply, initialBlockMap_mkAlgHom, map_mul,
    blockMap_blockMap, ← mul_assoc]
  simp only [← map_mul]
  congr 1
  refine eq_of_forall_e_mul_eq fun l ↦ ?_
  simp only [← mul_assoc, e_mul_blockMap_contentIdempotent, ite_mul, zero_mul, Nat.zero_add,
    ← ite_and]
  refine if_congr ?_ rfl rfl
  rw [← content_blocks_iff β ν μ hνμ l]
  tauto

/-- `e(β, ν) e(μ) e(β + ν, μ) = e(β, ρ)`, `ρ = ν + μ`, with `e(β, ν)` and `e(μ)` placed on the
initial and final blocks, provided every sequence of content `ν + μ` starts with one of
content `ν`. -/
theorem mul_finalBlockMap_mul_concatIdempotent (hM : n₁ + n₂ = M)
    (hL : n₂ + n₃ = L) (hρ : ν + μ = ρ) :
    initialBlockMap P Λ (n₁ + n₂) (M + n₃) (by omega) (concatIdempotent P Λ n₁ n₂ β ν) *
        finalBlockMap P Λ M n₃ (contentIdempotent μ) * concatIdempotent P Λ M n₃ (β + ν) μ =
      initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ L β ρ) := by
  rw [mul_assoc, finalBlockMap_contentIdempotent_mul_concatIdempotent,
    initialBlockMap_concatIdempotent_mul_concatIdempotent β ν μ hνμ hM hL hρ]

omit hνμ in
private theorem commute_mul_finalBlockMap_concatIdempotent (hM : n₁ + n₂ = M) :
    Commute (initialBlockMap P Λ (n₁ + n₂) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ n₂ β ν) * finalBlockMap P Λ M n₃ (contentIdempotent μ))
      (concatIdempotent P Λ M n₃ (β + ν) μ) := by
  subst hM
  rw [concatIdempotent_def (n := n₁ + n₂)]
  have hF := ((isMulCentral_mkAlgHom_contentIdempotent (P := P) (Λ := Λ) (β + ν)).comm
    (concatIdempotent P Λ n₁ n₂ β ν)).symm.map
      (initialBlockMap P Λ (n₁ + n₂) (n₁ + n₂ + n₃) (Nat.le_add_right _ _))
  have hG := commute_initialBlockMap_finalBlockMap P Λ (n₁ + n₂) n₃
  refine Commute.mul_left ?_ ?_
  · exact hF.mul_right (hG _ _)
  · exact (hG _ _).symm.mul_right (Commute.refl _)

omit hνμ in
private theorem isIdempotentElem_initialBlockMap_mul_finalBlockMap (hM : n₁ + n₂ = M) :
    IsIdempotentElem (initialBlockMap P Λ (n₁ + n₂) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ n₂ β ν) * finalBlockMap P Λ M n₃ (contentIdempotent μ)) := by
  subst hM
  exact ((isIdempotentElem_concatIdempotent P Λ n₁ n₂ β ν).map _).mul_of_commute
    (commute_initialBlockMap_finalBlockMap P Λ (n₁ + n₂) n₃ _ _)
    ((isIdempotentElem_contentIdempotent μ).map _)

/-- The projection `e(β, ν) e(μ)` fixes `e(β, ρ)`, `ρ = ν + μ`, on the left, provided every
sequence of content `ν + μ` starts with one of content `ν`. -/
theorem mul_finalBlockMap_mul_initialBlockMap_concatIdempotent (hM : n₁ + n₂ = M)
    (hL : n₂ + n₃ = L) (hρ : ν + μ = ρ) :
    initialBlockMap P Λ (n₁ + n₂) (M + n₃) (by omega) (concatIdempotent P Λ n₁ n₂ β ν) *
        finalBlockMap P Λ M n₃ (contentIdempotent μ) *
        initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
          (concatIdempotent P Λ n₁ L β ρ) =
      initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ L β ρ) := by
  rw [← mul_finalBlockMap_mul_concatIdempotent β ν μ hνμ hM hL hρ, ← mul_assoc,
    (isIdempotentElem_initialBlockMap_mul_finalBlockMap β ν μ hM).eq]

/-- The projection `e(β + ν, μ)` fixes `e(β, ρ)`, `ρ = ν + μ`, on the left, provided every
sequence of content `ν + μ` starts with one of content `ν`. -/
theorem concatIdempotent_mul_initialBlockMap_concatIdempotent (hM : n₁ + n₂ = M)
    (hL : n₂ + n₃ = L) (hρ : ν + μ = ρ) :
    concatIdempotent P Λ M n₃ (β + ν) μ *
        initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
          (concatIdempotent P Λ n₁ L β ρ) =
      initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ L β ρ) := by
  rw [← mul_finalBlockMap_mul_concatIdempotent β ν μ hνμ hM hL hρ, ← mul_assoc,
    ← (commute_mul_finalBlockMap_concatIdempotent β ν μ hM).eq, mul_assoc,
    (isIdempotentElem_concatIdempotent P Λ M n₃ (β + ν) μ).eq]

end Blocks

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
