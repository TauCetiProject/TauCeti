/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Functors

/-!
# Composites of cyclotomic restriction

Restricting a graded `R^Λ(β + ν + μ)`-module first to `R^Λ(β + ν)` (cutting by `e(β + ν, μ)`)
and then to `R^Λ(β)` (cutting by `e(β, ν)`) is the same as restricting it to `R^Λ(β)` along
`ν + μ` in one step, provided every colour sequence of content `ν + μ` begins with a sequence of
content `ν`. This holds when `ν` and `μ` are multiples of a single simple root `αᵢ`, and fails in
general: a sequence of content `αᵢ + αⱼ` may start with `j`.

The two routes land in fixed-content algebras whose strand counts, `(β + ν).degree + μ.degree`
and `β.degree + (ν + μ).degree`, and contents, `β + ν + μ` and `β + (ν + μ)`, agree only
propositionally. They are compared through `contentCastAlgEquiv`, the isomorphism placing the
strands of one cyclotomic quotient in the same positions of the other, and the induced
transport `contentCastFunctor` of graded modules, which keeps underlying vectors and gradings.

Applied to `Eᵢ`, this identifies the composite of `Eᵢ` at `β + mαᵢ` with graded restriction along
`mαᵢ`, shifted by `dᵢ(m(1 - ⟨hᵢ, Λ - β⟩) + m(m - 1))`, with graded restriction along `(m + 1)αᵢ`
and the corresponding shift. This is the inductive step identifying the `m`-fold composite
`Eᵢ^m` of Kang–Kashiwara with graded restriction along `mαᵢ` with this shift, which
`exists_iso_directSumObj_gradedDividedPowerRestriction` decomposes as `[m]ᵢ!` shifted copies of
the divided power `Eᵢ^(m)`; the induction itself is not carried out here.

Everything holds over every commutative coefficient ring and for all parameters.

## Main definitions

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentCastAlgEquiv`: fixed-content cyclotomic
  quotients with equal strand counts and contents are isomorphic.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentCastFunctor`: the transport of graded modules
  along it.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestrictionShiftIso`: graded restriction
  commutes with grading shifts.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestrictionCompIso`: transitivity of graded
  restriction.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestrictionCompIso`: `Eᵢ` followed by the
  shifted restriction along `mαᵢ` is the shifted restriction along `(m + 1)αᵢ`.

## Main results

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.initialBlockMap_concatIdempotent_mul_concatIdempotent`:
  `e(β, ν) e(β + ν, μ) = e(β, ν + μ)` when every sequence of content `ν + μ` starts with one of
  content `ν`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the functors `Eᵢ` and their shifts.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

/-- A block content idempotent, cut down by a sequence idempotent of the larger algebra, survives
exactly when the larger sequence has the given content on the block. -/
@[simp]
theorem e_mul_blockMap_contentIdempotent {a n m : ℕ} (h : a + n ≤ m) (l : Fin m → I)
    (ν : I →₀ ℕ) :
    e l * blockMap P a n m h (contentIdempotent ν) =
      if content (fun r : Fin n ↦ l ⟨a + r, by omega⟩) = ν then e l else 0 := by
  rw [contentIdempotent_def, map_sum, Finset.mul_sum]
  simp only [e_mul_blockMap_e]
  rw [Finset.sum_ite_eq]
  simp

omit [Fintype I] in
/-- The content of a block of `p + q` consecutive positions is the sum of the contents of its
first `p` and last `q` positions. -/
private theorem content_block_add {N : ℕ} (l : Fin N → I) (a p q : ℕ) (h : a + (p + q) ≤ N) :
    content (fun r : Fin (p + q) ↦ l ⟨a + r, by omega⟩) =
      content (fun r : Fin p ↦ l ⟨a + r, by omega⟩) +
        content (fun r : Fin q ↦ l ⟨a + p + r, by omega⟩) := by
  rw [← content_append]
  congr 1
  funext r
  refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) r
  · simp
  · simp [Nat.add_assoc]

omit [Fintype I] in
/-- The block conditions behind the transitivity of restriction: a sequence has contents `β`, `ν`
on its first two blocks and `β + ν`, `μ` on the first `n₁ + n₂` and last `n₃` positions exactly
when it has contents `β`, `ν + μ`, provided every sequence of content `ν + μ` starts with one of
content `ν`. -/
private theorem content_blocks_iff {n₁ n₂ n₃ : ℕ} (β ν μ : I →₀ ℕ)
    (hνμ : ∀ j : Fin (n₂ + n₃) → I, content j = ν + μ →
      content (fun r : Fin n₂ ↦ j (Fin.castAdd n₃ r)) = ν) (l : Fin (n₁ + n₂ + n₃) → I) :
    ((content (fun r : Fin n₁ ↦ l ⟨r, by omega⟩) = β ∧
        content (fun r : Fin n₂ ↦ l ⟨n₁ + r, by omega⟩) = ν) ∧
      (content (fun r : Fin (n₁ + n₂) ↦ l ⟨r, by omega⟩) = β + ν ∧
        content (fun r : Fin n₃ ↦ l ⟨n₁ + n₂ + r, by omega⟩) = μ)) ↔
      content (fun r : Fin n₁ ↦ l ⟨r, by omega⟩) = β ∧
        content (fun r : Fin (n₂ + n₃) ↦ l ⟨n₁ + r, by omega⟩) = ν + μ := by
  have h12 := content_block_add l 0 n₁ n₂ (by omega)
  have h23 := content_block_add l n₁ n₂ n₃ (by omega)
  simp only [Nat.zero_add] at h12
  rw [h12, h23]
  constructor
  · rintro ⟨⟨hβ, hν⟩, -, hμ⟩
    exact ⟨hβ, by rw [hν, hμ]⟩
  · rintro ⟨hβ, hνμ'⟩
    have hν : content (fun r : Fin n₂ ↦ l ⟨n₁ + r, by omega⟩) = ν := by
      have := hνμ _ (h23 ▸ hνμ')
      simpa using this
    refine ⟨⟨hβ, hν⟩, by rw [hβ, hν], ?_⟩
    rw [hν] at hνμ'
    exact add_left_cancel hνμ'

end QuiverHeckeAlgebra

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- The cyclotomic quotients on equal numbers of strands are isomorphic, by placing the strands
in their original positions. -/
def castAlgEquiv {n m : ℕ} (h : n = m) :
    CyclotomicQuiverHeckeAlgebra P n Λ ≃ₐ[k] CyclotomicQuiverHeckeAlgebra P m Λ :=
  AlgEquiv.ofAlgHom (initialBlockMap P Λ n m h.le) (initialBlockMap P Λ m n h.ge)
    (by rw [initialBlockMap_comp, initialBlockMap_self])
    (by rw [initialBlockMap_comp, initialBlockMap_self])

/-- The isomorphism `castAlgEquiv` is the initial-block map. -/
@[simp]
theorem castAlgEquiv_apply {n m : ℕ} (h : n = m) (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    castAlgEquiv P Λ h x = initialBlockMap P Λ n m h.le x :=
  (rfl)

/-- The inverse of `castAlgEquiv` is the transport in the other direction. -/
@[simp]
theorem castAlgEquiv_symm {n m : ℕ} (h : n = m) :
    (castAlgEquiv P Λ h).symm = castAlgEquiv P Λ h.symm :=
  (rfl)

/-- The transport sends a content projection to the content projection of an equal content. -/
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
    (contentCastAlgEquiv P Λ h hγ x).val = initialBlockMap P Λ n m h.le x.val :=
  IsIdempotentElem.val_cornerAlgEquiv_apply _ _ _ _ x

/-- The transport of fixed-content algebras commutes with compression. -/
@[simp]
theorem contentCastAlgEquiv_compressAlgHom {n m : ℕ} (h : n = m) {γ γ' : I →₀ ℕ}
    (hγ : γ = γ') (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    contentCastAlgEquiv P Λ h hγ
        ((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) γ).compressAlgHom
          k (isMulCentral_mkAlgHom_contentIdempotent γ) x) =
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := m) (Λ := Λ) γ').compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent γ') (initialBlockMap P Λ n m h.le x) := by
  rw [IsIdempotentElem.compressAlgHom_apply, IsIdempotentElem.compressAlgHom_apply]
  exact IsIdempotentElem.cornerAlgEquiv_compress _ _ _ _ x

/-- The transport of fixed-content algebras preserves and reflects degrees. -/
theorem contentCastAlgEquiv_mem_contentGradedPiece_iff {n m : ℕ} (h : n = m) {γ γ' : I →₀ ℕ}
    (hγ : γ = γ') {d : ℤ}
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) γ).Corner) :
    contentCastAlgEquiv P Λ h hγ x ∈ contentGradedPiece P Λ γ' d ↔
      x ∈ contentGradedPiece P Λ γ d := by
  subst h hγ
  rw [mem_contentGradedPiece_iff, mem_contentGradedPiece_iff, val_contentCastAlgEquiv_apply,
    initialBlockMap_self, AlgHom.id_apply]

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

omit hνμ in
/-- `e(μ)` on the final block is absorbed by `e(β + ν, μ)`. -/
private theorem finalBlockMap_mul_concatIdempotent :
    finalBlockMap P Λ M n₃ (contentIdempotent μ) * concatIdempotent P Λ M n₃ (β + ν) μ =
      concatIdempotent P Λ M n₃ (β + ν) μ := by
  rw [concatIdempotent_def, ← mul_assoc,
    ← (commute_initialBlockMap_finalBlockMap P Λ M n₃ _ _).eq, mul_assoc,
    ((isIdempotentElem_contentIdempotent μ).map (finalBlockMap P Λ M n₃)).eq]

private theorem mul_finalBlockMap_mul_concatIdempotent (hM : n₁ + n₂ = M)
    (hL : n₂ + n₃ = L) (hρ : ν + μ = ρ) :
    initialBlockMap P Λ (n₁ + n₂) (M + n₃) (by omega) (concatIdempotent P Λ n₁ n₂ β ν) *
        finalBlockMap P Λ M n₃ (contentIdempotent μ) * concatIdempotent P Λ M n₃ (β + ν) μ =
      initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ L β ρ) := by
  rw [mul_assoc, finalBlockMap_mul_concatIdempotent,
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

private theorem mul_finalBlockMap_mul_initialBlockMap_concatIdempotent (hM : n₁ + n₂ = M)
    (hL : n₂ + n₃ = L) (hρ : ν + μ = ρ) :
    initialBlockMap P Λ (n₁ + n₂) (M + n₃) (by omega) (concatIdempotent P Λ n₁ n₂ β ν) *
        finalBlockMap P Λ M n₃ (contentIdempotent μ) *
        initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
          (concatIdempotent P Λ n₁ L β ρ) =
      initialBlockMap P Λ (n₁ + L) (M + n₃) (by omega)
        (concatIdempotent P Λ n₁ L β ρ) := by
  rw [← mul_finalBlockMap_mul_concatIdempotent β ν μ hνμ hM hL hρ, ← mul_assoc,
    (isIdempotentElem_initialBlockMap_mul_finalBlockMap β ν μ hM).eq]

private theorem concatIdempotent_mul_initialBlockMap_concatIdempotent (hM : n₁ + n₂ = M)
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

universe v

open GradedModuleCat

/-- Transport of graded modules between fixed-content cyclotomic quotients with equal strand
counts and equal contents: restriction of scalars along `contentCastAlgEquiv`. -/
def contentCastFunctor {n m : ℕ} (h : n = m) {γ γ' : I →₀ ℕ} (hγ : γ = γ') :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := n) γ) ⥤
      GradedModuleCat.{v} (contentGradedPiece P Λ (n := m) γ') :=
  restrictScalars (contentCastAlgEquiv P Λ h.symm hγ.symm).toAlgHom
    fun _ _ ↦ (contentCastAlgEquiv_mem_contentGradedPiece_iff P Λ h.symm hγ.symm _).2

section ContentCast

variable {n m : ℕ} (h : n = m) {γ γ' : I →₀ ℕ} (hγ : γ = γ')
  (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := n) γ))

/-- The transported module has the same underlying vectors. -/
def contentCastObjAddEquiv : (contentCastFunctor P Λ h hγ).obj M ≃+ M :=
  -- Restriction of scalars does not change the underlying additive group.
  AddEquiv.refl _

/-- In the transported module, `a` acts as its transport `contentCastAlgEquiv a`. -/
@[simp]
theorem contentCastObjAddEquiv_smul
    (a : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := m) (Λ := Λ) γ').Corner)
    (x : (contentCastFunctor P Λ h hγ).obj M) :
    contentCastObjAddEquiv P Λ h hγ M (a • x) =
      contentCastAlgEquiv P Λ h.symm hγ.symm a • contentCastObjAddEquiv P Λ h hγ M x :=
  -- Restriction of scalars acts through the algebra map.
  (rfl)

/-- The transported module has the same grading. -/
@[simp]
theorem mem_contentCastFunctor_obj_piece_iff {p : ℤ} (x : (contentCastFunctor P Λ h hγ).obj M) :
    x ∈ ((contentCastFunctor P Λ h hγ).obj M).grading.piece p ↔
      contentCastObjAddEquiv P Λ h hγ M x ∈ M.grading.piece p :=
  -- Restriction of scalars keeps the grading.
  Iff.rfl

/-- The transport of a morphism is the same map on underlying vectors. -/
@[simp]
theorem contentCastObjAddEquiv_map {N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := n) γ)}
    (f : M ⟶ N) (x : (contentCastFunctor P Λ h hγ).obj M) :
    contentCastObjAddEquiv P Λ h hγ N (((contentCastFunctor P Λ h hγ).map f).hom x) =
      f.hom (contentCastObjAddEquiv P Λ h hγ M x) :=
  -- Restriction of scalars does not change underlying maps.
  (rfl)

/-- The transport commutes with grading shifts; the components are identities. -/
def contentCastShiftIso (s : ℤ) :
    shiftFunctor s ⋙ contentCastFunctor.{v} P Λ h hγ ≅
      contentCastFunctor.{v} P Λ h hγ ⋙ shiftFunctor s :=
  -- Restriction of scalars changes only the action, and shifting only the grading.
  NatIso.ofComponents (fun _ ↦ isoMk (LinearEquiv.refl _ _) fun _ _ ↦ Iff.rfl) fun _ ↦ rfl

/-- The components of `contentCastShiftIso` do not change underlying vectors. Not `@[simp]`: the
types in its left-hand side mention composite functors, which `simp` unfolds. -/
theorem contentCastObjAddEquiv_contentCastShiftIso_hom_app (s : ℤ)
    (x : (contentCastFunctor P Λ h hγ).obj (M.shiftObj s)) :
    contentCastObjAddEquiv P Λ h hγ M (((contentCastShiftIso P Λ h hγ s).hom.app M).hom x) =
      contentCastObjAddEquiv P Λ h hγ (M.shiftObj s) x :=
  (rfl)

end ContentCast

section Shift

variable (β ν : I →₀ ℕ) (s : ℤ)

/-- Graded restriction commutes with grading shifts. -/
def gradedRestrictionShiftIso :
    shiftFunctor s ⋙ gradedRestriction.{v} P Λ β ν ≅
      gradedRestriction.{v} P Λ β ν ⋙ shiftFunctor s :=
  NatIso.ofComponents (fun X ↦ isoMk
    { toFun x := gradedRestrictionMk P Λ β ν X
        (gradedRestrictionInclusion P Λ β ν (X.shiftObj s) x)
        (concatIdempotent_smul_gradedRestrictionInclusion P Λ β ν _ x)
      invFun y := gradedRestrictionMk P Λ β ν (X.shiftObj s)
        (gradedRestrictionInclusion P Λ β ν X y)
        (concatIdempotent_smul_gradedRestrictionInclusion P Λ β ν X y)
      map_add' _ _ := by
        apply gradedRestriction_ext
        simp
      map_smul' _ _ := by
        apply gradedRestriction_ext
        simp
      left_inv _ := by
        apply gradedRestriction_ext
        simp
      right_inv _ := by
        apply gradedRestriction_ext
        simp } fun p x ↦ by simp) fun _ ↦ by
    ext
    apply gradedRestriction_ext
    simp

/-- The components of `gradedRestrictionShiftIso` do not change underlying vectors. Not `@[simp]`:
the types in its left-hand side mention composite functors, which `simp` unfolds. -/
theorem gradedRestrictionInclusion_gradedRestrictionShiftIso_hom_app
    (X : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)))
    (x : (gradedRestriction P Λ β ν).obj (X.shiftObj s)) :
    gradedRestrictionInclusion P Λ β ν X (((gradedRestrictionShiftIso P Λ β ν s).hom.app X).hom x) =
      gradedRestrictionInclusion P Λ β ν (X.shiftObj s) x := by
  exact gradedRestrictionInclusion_gradedRestrictionMk P Λ β ν X _ _

/-- The inverse components of `gradedRestrictionShiftIso` do not change underlying vectors. Not
`@[simp]`, for the same reason. -/
theorem gradedRestrictionInclusion_gradedRestrictionShiftIso_inv_app
    (X : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)))
    (y : (gradedRestriction P Λ β ν).obj X) :
    gradedRestrictionInclusion P Λ β ν (X.shiftObj s)
        (((gradedRestrictionShiftIso P Λ β ν s).inv.app X).hom y) =
      gradedRestrictionInclusion P Λ β ν X y :=
  gradedRestrictionInclusion_gradedRestrictionMk P Λ β ν (X.shiftObj s) _ _

end Shift

section Transitivity

omit [Fintype I] [DecidableEq I] in
/-- The strand counts of the two parenthesizations of `β + ν + μ` agree. -/
theorem degree_add_add_eq {β ν μ ρ : I →₀ ℕ} (hρ : ν + μ = ρ) :
    (β + ν).degree + μ.degree = β.degree + ρ.degree := by
  simp only [← hρ, map_add, add_assoc]

omit [Fintype I] [DecidableEq I] in
/-- The contents of the two parenthesizations of `β + ν + μ` agree. -/
theorem add_add_eq_of_add_eq (β : I →₀ ℕ) {ν μ ρ : I →₀ ℕ} (hρ : ν + μ = ρ) :
    β + ν + μ = β + ρ := by
  rw [add_assoc, hρ]

variable (β ν μ : I →₀ ℕ) {ρ : I →₀ ℕ} (hρ : ν + μ = ρ)
  (hνμ : ∀ j : Fin (ν.degree + μ.degree) → I, content j = ν + μ →
    content (fun r : Fin ν.degree ↦ j (Fin.castAdd μ.degree r)) = ν)

/-- Cut down by the total-content projection, the initial-block action of `b ∈ R^Λ(β)` is the
initial-block image of `b` times the block projection `e(β,ν)`. -/
theorem mkAlgHom_contentIdempotent_mul_val_contentInitialBlockMap {n m : ℕ}
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Corner) :
    mkAlgHom (contentIdempotent (β + ν)) * (contentInitialBlockMap P Λ n m β ν b).val =
      initialBlockMap P Λ n (n + m) (by omega) b.val * concatIdempotent P Λ n m β ν := by
  rw [val_contentInitialBlockMap_apply]
  conv_lhs => rw [← IsIdempotentElem.corner_val_mul _ b]
  rw [map_mul, mul_assoc, ← concatIdempotent_def, ← mul_assoc,
    ((isMulCentral_mkAlgHom_contentIdempotent (β + ν)).comm _).eq, mul_assoc,
    mkAlgHom_contentIdempotent_mul_concatIdempotent]

variable {M : GradedModuleCat.{v} (contentGradedPiece P Λ
  (n := (β + ν).degree + μ.degree) (β + ν + μ))}

/-- The vector of `M` underlying a vector of the iterated restriction. -/
private abbrev iterIncl
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) : M :=
  gradedRestrictionInclusion P Λ (β + ν) μ M (contentCastObjAddEquiv P Λ _ _ _
    (gradedRestrictionInclusion P Λ β ν _ x))

/-- The vector of `M` underlying a vector of the restriction of the transported module. -/
private abbrev directIncl
    (z : (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (degree_add_add_eq hρ) (add_add_eq_of_add_eq β hρ)).obj M)) : M :=
  contentCastObjAddEquiv P Λ _ _ M (gradedRestrictionInclusion P Λ β ρ _ z)

variable {β ν μ} in
/-- Through the transport `contentCastFunctor`, an element `w` of `R^Λ(β + ν)` acts on the
graded restriction `e(β + ν, μ)M` as the ambient element `w ⊗ e(μ)` of `R^Λ(β + ν + μ)`. -/
private theorem gradedRestrictionInclusion_contentCast_smul
    (w : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner)
    (y : (contentCastFunctor P Λ (Finsupp.degree.map_add β ν) rfl).obj
      ((gradedRestriction P Λ (β + ν) μ).obj M)) :
    gradedRestrictionInclusion P Λ (β + ν) μ M (contentCastObjAddEquiv P Λ _ _ _ (w • y)) =
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := (β + ν).degree + μ.degree) (Λ := Λ) (β + ν + μ)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν + μ))
        (initialBlockMap P Λ (β.degree + ν.degree) ((β + ν).degree + μ.degree)
            (by rw [Finsupp.degree.map_add β ν]; omega) w.val *
          finalBlockMap P Λ (β + ν).degree μ.degree (contentIdempotent μ)) •
        gradedRestrictionInclusion P Λ (β + ν) μ M (contentCastObjAddEquiv P Λ _ _ _ y) := by
  rw [contentCastObjAddEquiv_smul, gradedRestrictionInclusion_smul,
    val_contentInitialBlockMap_apply, val_contentCastAlgEquiv_apply,
    initialBlockMap_initialBlockMap]

/-- Compression to the total content `β + ν + μ`. -/
private abbrev totalCompress :=
  (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := (β + ν).degree + μ.degree) (Λ := Λ) (β + ν + μ)).compressAlgHom k
    (isMulCentral_mkAlgHom_contentIdempotent (β + ν + μ))

/-- The ambient projection through which `e(β, ν)` acts on the iterated restriction. -/
private abbrev iterProjection : CyclotomicQuiverHeckeAlgebra P ((β + ν).degree + μ.degree) Λ :=
  initialBlockMap P Λ (β.degree + ν.degree) ((β + ν).degree + μ.degree)
    (by rw [Finsupp.degree.map_add β ν]; omega) (concatIdempotent P Λ β.degree ν.degree β ν) *
    finalBlockMap P Λ (β + ν).degree μ.degree (contentIdempotent μ)

/-- The ambient projection through which `e(β, ρ)` acts on the transported module. -/
private abbrev directProjection : CyclotomicQuiverHeckeAlgebra P ((β + ν).degree + μ.degree) Λ :=
  initialBlockMap P Λ (β.degree + ρ.degree) ((β + ν).degree + μ.degree)
    (degree_add_add_eq hρ).ge (concatIdempotent P Λ β.degree ρ.degree β ρ)

/-- Through the transport, the block projection `e(β, ν)` acts on the restriction
`e(β + ν, μ)M` as `iterProjection`. -/
private theorem iterProjection_smul
    (w : (contentCastFunctor P Λ (Finsupp.degree.map_add β ν) rfl).obj
      ((gradedRestriction P Λ (β + ν) μ).obj M)) :
    totalCompress P Λ β ν μ (iterProjection P Λ β ν μ) •
        gradedRestrictionInclusion P Λ (β + ν) μ M (contentCastObjAddEquiv P Λ _ _ _ w) =
      gradedRestrictionInclusion P Λ (β + ν) μ M (contentCastObjAddEquiv P Λ _ _ _
        ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
          (concatIdempotent P Λ β.degree ν.degree β ν) • w)) := by
  rw [gradedRestrictionInclusion_contentCast_smul, IsIdempotentElem.val_compressAlgHom,
    mkAlgHom_contentIdempotent_mul_concatIdempotent]

/-- The block projection `e(β, ρ)` acts on the transported module as `directProjection`. -/
private theorem contentCastObjAddEquiv_concatIdempotent_smul
    (w : (contentCastFunctor P Λ (degree_add_add_eq hρ) (add_add_eq_of_add_eq β hρ)).obj M) :
    contentCastObjAddEquiv P Λ (degree_add_add_eq hρ) (add_add_eq_of_add_eq β hρ) M
        ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ρ)).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent (β + ρ))
          (concatIdempotent P Λ β.degree ρ.degree β ρ) • w) =
      totalCompress P Λ β ν μ (directProjection P Λ β ν μ hρ) •
        contentCastObjAddEquiv P Λ _ _ M w := by
  rw [contentCastObjAddEquiv_smul, contentCastAlgEquiv_compressAlgHom]

/-- The iterated restriction is fixed by `iterProjection`. -/
private theorem iterProjection_smul_iterIncl
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) :
    totalCompress P Λ β ν μ (iterProjection P Λ β ν μ) • iterIncl P Λ β ν μ x =
      iterIncl P Λ β ν μ x := by
  rw [iterIncl, iterProjection_smul, concatIdempotent_smul_gradedRestrictionInclusion]

include hνμ in
/-- The iterated restriction is fixed by `directProjection`. -/
private theorem directProjection_smul_iterIncl
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) :
    totalCompress P Λ β ν μ (directProjection P Λ β ν μ hρ) • iterIncl P Λ β ν μ x =
      iterIncl P Λ β ν μ x := by
  rw [directProjection, ← mul_finalBlockMap_mul_concatIdempotent β ν μ hνμ
      (Finsupp.degree.map_add β ν).symm (hρ ▸ (Finsupp.degree.map_add ν μ).symm) hρ, map_mul,
    mul_smul, iterIncl,
    concatIdempotent_smul_gradedRestrictionInclusion]
  exact iterProjection_smul_iterIncl P Λ β ν μ x

/-- The restriction of the transported module is fixed by `directProjection`. -/
private theorem directProjection_smul_directIncl
    (z : (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (degree_add_add_eq hρ) (add_add_eq_of_add_eq β hρ)).obj M)) :
    totalCompress P Λ β ν μ (directProjection P Λ β ν μ hρ) • directIncl P Λ β ν μ hρ z =
      directIncl P Λ β ν μ hρ z := by
  rw [directIncl, ← contentCastObjAddEquiv_concatIdempotent_smul,
    concatIdempotent_smul_gradedRestrictionInclusion]

/-- On the iterated restriction, `b ∈ R^Λ(β)` acts as its initial-block image. -/
private theorem iterIncl_smul
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner)
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) :
    iterIncl P Λ β ν μ (b • x) =
      totalCompress P Λ β ν μ (initialBlockMap P Λ β.degree ((β + ν).degree + μ.degree)
        (by rw [Finsupp.degree.map_add β ν]; omega) b.val) • iterIncl P Λ β ν μ x := by
  rw [iterIncl, gradedRestrictionInclusion_smul, gradedRestrictionInclusion_contentCast_smul,
    IsIdempotentElem.val_compressAlgHom,
    mkAlgHom_contentIdempotent_mul_val_contentInitialBlockMap]
  simp only [map_mul, initialBlockMap_initialBlockMap, mul_smul]
  refine congrArg (_ • ·) ?_
  rw [← mul_smul, ← map_mul]
  exact iterProjection_smul_iterIncl P Λ β ν μ x

/-- On the restriction of the transported module, `b ∈ R^Λ(β)` acts as its initial-block
image. -/
private theorem directIncl_smul
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner)
    (z : (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (degree_add_add_eq hρ) (add_add_eq_of_add_eq β hρ)).obj M)) :
    directIncl P Λ β ν μ hρ (b • z) =
      totalCompress P Λ β ν μ (initialBlockMap P Λ β.degree ((β + ν).degree + μ.degree)
        (by rw [Finsupp.degree.map_add β ν]; omega) b.val) • directIncl P Λ β ν μ hρ z := by
  -- Multiplying by the content projection of `β + ρ` does not change compressions.
  have hcomp (y) : totalCompress P Λ β ν μ (initialBlockMap P Λ _ _ (degree_add_add_eq hρ).ge
      (mkAlgHom (contentIdempotent (β + ρ)) * y)) =
      totalCompress P Λ β ν μ (initialBlockMap P Λ _ _ (degree_add_add_eq hρ).ge y) := by
    rw [map_mul, map_mul, ← castAlgEquiv_apply P Λ (degree_add_add_eq hρ).symm,
      castAlgEquiv_mkAlgHom_contentIdempotent P Λ _ (add_add_eq_of_add_eq β hρ).symm,
      IsIdempotentElem.compressAlgHom_self, one_mul]
  rw [directIncl, gradedRestrictionInclusion_smul, contentCastObjAddEquiv_smul,
    contentCastAlgEquiv_compressAlgHom, ← hcomp,
    mkAlgHom_contentIdempotent_mul_val_contentInitialBlockMap, map_mul,
    initialBlockMap_initialBlockMap, map_mul, mul_smul]
  exact congrArg (_ • ·) (directProjection_smul_directIncl P Λ β ν μ hρ z)

variable (M) in
include hνμ in
/-- The components of `gradedRestrictionCompIso`: both restrictions are the vectors of `M` fixed
by `directProjection`. -/
private def gradedRestrictionCompObjIso :
    (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ (Finsupp.degree.map_add β ν) rfl).obj
      ((gradedRestriction P Λ (β + ν) μ).obj M)) ≅
    (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (degree_add_add_eq hρ) (add_add_eq_of_add_eq β hρ)).obj M) :=
  isoMk
    { toFun x := gradedRestrictionMk P Λ β ρ _
        ((contentCastObjAddEquiv P Λ _ _ M).symm (iterIncl P Λ β ν μ x)) <| by
          apply (contentCastObjAddEquiv P Λ _ _ M).injective
          rw [contentCastObjAddEquiv_concatIdempotent_smul P Λ β ν μ hρ, AddEquiv.apply_symm_apply,
            directProjection_smul_iterIncl P Λ β ν μ hρ hνμ]
      invFun z := gradedRestrictionMk P Λ β ν _
        ((contentCastObjAddEquiv P Λ _ _ _).symm
          (gradedRestrictionMk P Λ (β + ν) μ M (directIncl P Λ β ν μ hρ z) <| by
            rw [← directProjection_smul_directIncl P Λ β ν μ hρ z, ← mul_smul, ← map_mul,
              concatIdempotent_mul_initialBlockMap_concatIdempotent β ν μ hνμ
                (Finsupp.degree.map_add β ν).symm (hρ ▸ (Finsupp.degree.map_add ν μ).symm)
                hρ])) <| by
          apply (contentCastObjAddEquiv P Λ _ _ _).injective
          apply gradedRestrictionInclusion_injective
          rw [← iterProjection_smul, AddEquiv.apply_symm_apply,
            gradedRestrictionInclusion_gradedRestrictionMk,
            ← directProjection_smul_directIncl P Λ β ν μ hρ z, ← mul_smul, ← map_mul,
            mul_finalBlockMap_mul_initialBlockMap_concatIdempotent β ν μ hνμ
              (Finsupp.degree.map_add β ν).symm (hρ ▸ (Finsupp.degree.map_add ν μ).symm) hρ]
      map_add' x y := by
        ext
        simp [iterIncl]
      map_smul' b x := by
        ext
        apply (contentCastObjAddEquiv P Λ _ _ M).injective
        have h := directIncl_smul P Λ β ν μ hρ (M := M) b
        simp only [directIncl] at h
        rw [RingHom.id_apply, h]
        simp only [gradedRestrictionInclusion_gradedRestrictionMk, AddEquiv.apply_symm_apply]
        exact iterIncl_smul P Λ β ν μ b x
      left_inv x := by
        ext
        apply (contentCastObjAddEquiv P Λ _ _ _).injective
        ext
        simp [directIncl]
      right_inv z := by
        ext
        apply (contentCastObjAddEquiv P Λ _ _ _).injective
        simp [iterIncl] } fun p x ↦ by simp [iterIncl]

include hνμ in
/-- The components of `gradedRestrictionCompObjIso` do not change underlying vectors. -/
private theorem directIncl_gradedRestrictionCompObjIso_hom
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) :
    directIncl P Λ β ν μ hρ ((gradedRestrictionCompObjIso P Λ β ν μ hρ hνμ M).hom.hom x) =
      iterIncl P Λ β ν μ x := by
  rw [gradedRestrictionCompObjIso, isoMk_hom_hom]
  simp [directIncl]

include hνμ in
/-- The inverse components of `gradedRestrictionCompObjIso` do not change underlying vectors. -/
private theorem iterIncl_gradedRestrictionCompObjIso_inv
    (z : (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (degree_add_add_eq hρ) (add_add_eq_of_add_eq β hρ)).obj M)) :
    iterIncl P Λ β ν μ ((gradedRestrictionCompObjIso P Λ β ν μ hρ hνμ M).inv.hom z) =
      directIncl P Λ β ν μ hρ z := by
  rw [gradedRestrictionCompObjIso, isoMk_inv_hom]
  simp [iterIncl]

/-- **Transitivity of graded cyclotomic restriction.** Restricting a graded
`R^Λ(β + ν + μ)`-module to `R^Λ(β + ν)` and then to `R^Λ(β)` is restricting it to `R^Λ(β)` along
`ρ = ν + μ` directly, provided every colour sequence of content `ν + μ` starts with a sequence of
content `ν` (for instance when `ν` and `μ` are multiples of one simple root). The strand counts
and contents of the two routes agree only propositionally; `contentCastFunctor` transports
between them. The isomorphism does not change underlying vectors. -/
def gradedRestrictionCompIso :
    gradedRestriction.{v} P Λ (β + ν) μ ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β ν) rfl ⋙ gradedRestriction P Λ β ν ≅
      contentCastFunctor P Λ (degree_add_add_eq hρ) (add_add_eq_of_add_eq β hρ) ⋙
        gradedRestriction P Λ β ρ :=
  NatIso.ofComponents (fun M ↦ gradedRestrictionCompObjIso P Λ β ν μ hρ hνμ M) fun {_ Y} f ↦ by
    ext x
    apply gradedRestriction_ext
    refine (contentCastObjAddEquiv P Λ (degree_add_add_eq hρ) (add_add_eq_of_add_eq β hρ)
      Y).injective ?_
    simp [gradedRestrictionCompObjIso, iterIncl]

end Transitivity

section Color

variable (β : I →₀ ℕ) (i : I) (m : ℕ)

omit [Fintype I] [DecidableEq I] in
/-- The shift of `Eᵢ` at `β + mαᵢ` and the shift of `Eᵢ^m` at `β` add up to the shift of
`Eᵢ^{m+1}` at `β`. -/
private theorem symmetrizer_mul_add_symmetrizer_mul :
    (A.symmetrizer i : ℤ) * (1 - A.corootPairing Λ (β + Finsupp.single i m) i) +
        (A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2) =
      (A.symmetrizer i : ℤ) *
        (((m + 1 : ℕ) : ℤ) * (1 - A.corootPairing Λ β i) + 2 * (m + 1).choose 2) := by
  rw [SymmetrizableDatum.corootPairing_add_single_self, Nat.choose_succ_succ',
    Nat.choose_one_right]
  push_cast
  ring

/-- **`Eᵢ` followed by the shifted restriction along `mαᵢ`.** Applying `Eᵢ` at `β + mαᵢ` and then
graded restriction along `mαᵢ`, shifted by `dᵢ(m(1 - ⟨hᵢ, Λ - β⟩) + m(m - 1))` (the shift of
`Eᵢ^m`), is graded restriction along `(m + 1)αᵢ` with the corresponding shift of `Eᵢ^{m+1}`. This
is the inductive step identifying the `m`-fold composite `Eᵢ^m` with the shifted restriction that
`exists_iso_directSumObj_gradedDividedPowerRestriction` decomposes. The strand counts and contents
of the two sides agree only propositionally; `contentCastFunctor` transports between them. -/
def gradedColorRestrictionCompIso :
    gradedColorRestriction.{v} P Λ (β + Finsupp.single i m) i ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl ⋙
        gradedRestriction P Λ β (Finsupp.single i m) ⋙
        shiftFunctor
          ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2)) ≅
      contentCastFunctor P Λ (degree_add_add_eq (Finsupp.single_add i m 1).symm)
          (add_add_eq_of_add_eq β (Finsupp.single_add i m 1).symm) ⋙
        gradedRestriction P Λ β (Finsupp.single i (m + 1)) ⋙
        shiftFunctor ((A.symmetrizer i : ℤ) *
          (((m + 1 : ℕ) : ℤ) * (1 - A.corootPairing Λ β i) + 2 * (m + 1).choose 2)) :=
  Functor.isoWhiskerLeft (gradedRestriction P Λ (β + Finsupp.single i m) (Finsupp.single i 1))
      (Functor.isoWhiskerRight (contentCastShiftIso P Λ
        (Finsupp.degree.map_add β (Finsupp.single i m)) rfl
        ((A.symmetrizer i : ℤ) * (1 - A.corootPairing Λ (β + Finsupp.single i m) i)))
        (gradedRestriction P Λ β (Finsupp.single i m) ⋙
          shiftFunctor ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) +
            2 * m.choose 2)))) ≪≫
    Functor.isoWhiskerLeft
      (gradedRestriction P Λ (β + Finsupp.single i m) (Finsupp.single i 1) ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl)
      (Functor.isoWhiskerRight (gradedRestrictionShiftIso P Λ β (Finsupp.single i m)
        ((A.symmetrizer i : ℤ) * (1 - A.corootPairing Λ (β + Finsupp.single i m) i)))
        (shiftFunctor
          ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2)))) ≪≫
    Functor.isoWhiskerLeft
      (gradedRestriction P Λ (β + Finsupp.single i m) (Finsupp.single i 1) ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl ⋙
        gradedRestriction P Λ β (Finsupp.single i m))
      (shiftFunctorAddIso _ _ _ ≪≫
        eqToIso (congrArg shiftFunctor (symmetrizer_mul_add_symmetrizer_mul Λ β i m))) ≪≫
    Functor.isoWhiskerRight
      (gradedRestrictionCompIso P Λ β (Finsupp.single i m) (Finsupp.single i 1)
        (Finsupp.single_add i m 1).symm (content_castAdd_eq_single i m 1)) _

end Color

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
