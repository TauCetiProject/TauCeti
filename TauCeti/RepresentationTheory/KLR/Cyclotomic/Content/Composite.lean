/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Functors

/-!
# Composites of cyclotomic restriction

Restricting a graded `R^Λ(β + ν + μ)`-module first to `R^Λ(β + ν)` (cutting by `e(β + ν, μ)`)
and then to `R^Λ(β)` (cutting by `e(β, ν)`) is the same as restricting it to `R^Λ(β)` along
`ν + μ` in one step, provided every colour sequence of content `ν + μ` begins with a sequence of
content `ν`. This holds when `ν` and `μ` are multiples of a single simple root `αᵢ`, and fails in
general: a sequence of content `αᵢ + αⱼ` may start with `j`.

The two routes start from modules over fixed-content algebras whose strand counts,
`(β + ν).degree + μ.degree` and `β.degree + (ν + μ).degree`, and contents,
`β + ν + μ` and `β + (ν + μ)`, agree only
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

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestrictionCompIso`: transitivity of graded
  restriction.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestrictionCompIso`: `Eᵢ` followed by the
  shifted restriction along `mαᵢ` is the shifted restriction along `(m + 1)αᵢ`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the functors `Eᵢ` and their shifts.
-/

public section

noncomputable section

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I)

/-- The shifts `dᵢ(m(1 - ⟨hᵢ, Λ - β⟩) + 2 binom(m, 2))` are additive along `β`: the shift for
`β + mαᵢ` and `1`, plus the shift for `β` and `m`, is the shift for `β` and `m + 1`. -/
theorem symmetrizer_mul_add_symmetrizer_mul (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ) :
    (A.symmetrizer i : ℤ) * (1 - A.corootPairing Λ (β + Finsupp.single i m) i) +
        (A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2) =
      (A.symmetrizer i : ℤ) *
        (((m + 1 : ℕ) : ℤ) * (1 - A.corootPairing Λ β i) + 2 * (m + 1).choose 2) := by
  rw [corootPairing_add_single, cartan_apply_self, Nat.choose_succ_succ', Nat.choose_one_right]
  push_cast
  ring

end TauCeti.SymmetrizableDatum

open CategoryTheory

namespace TauCeti.KLR

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra GradedModuleCat

universe v

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

section Transitivity

variable (β ν μ : I →₀ ℕ) {ρ : I →₀ ℕ} (hρ : ν + μ = ρ)
  (hνμ : ∀ j : Fin (ν.degree + μ.degree) → I, content j = ν + μ →
    content (fun r : Fin ν.degree ↦ j (Fin.castAdd μ.degree r)) = ν)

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
      ((contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M)) : M :=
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
    (Finsupp.degree_add_add_eq_of_add_eq β hρ).ge (concatIdempotent P Λ β.degree ρ.degree β ρ)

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
    (w : (contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
        ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M) :
    contentCastObjAddEquiv P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
        ((add_assoc β ν μ).trans (congrArg (β + ·) hρ)) M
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
      ((contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M)) :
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
      ((contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M)) :
    directIncl P Λ β ν μ hρ (b • z) =
      totalCompress P Λ β ν μ (initialBlockMap P Λ β.degree ((β + ν).degree + μ.degree)
        (by rw [Finsupp.degree.map_add β ν]; omega) b.val) • directIncl P Λ β ν μ hρ z := by
  -- Multiplying by the content projection of `β + ρ` does not change compressions.
  have hdeg := Finsupp.degree_add_add_eq_of_add_eq β hρ
  have hcomp (y) : totalCompress P Λ β ν μ (initialBlockMap P Λ _ _ hdeg.ge
      (mkAlgHom (contentIdempotent (β + ρ)) * y)) =
      totalCompress P Λ β ν μ (initialBlockMap P Λ _ _ hdeg.ge y) := by
    rw [map_mul, map_mul, ← castAlgEquiv_apply (P := P) (Λ := Λ) hdeg.symm,
      castAlgEquiv_mkAlgHom_contentIdempotent P Λ _
        ((add_assoc β ν μ).trans (congrArg (β + ·) hρ)).symm,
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
      ((contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M) :=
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

/-- **Transitivity of graded cyclotomic restriction.** Restricting a graded
`R^Λ(β + ν + μ)`-module to `R^Λ(β + ν)` and then to `R^Λ(β)` is restricting it to `R^Λ(β)` along
`ρ = ν + μ` directly, provided every colour sequence of content `ν + μ` starts with a sequence of
content `ν` (for instance when `ν` and `μ` are multiples of one simple root). The strand counts
and contents of the two routes agree only propositionally; `contentCastFunctor` transports
between them. The isomorphism does not change underlying vectors. -/
def gradedRestrictionCompIso :
    gradedRestriction.{v} P Λ (β + ν) μ ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β ν) rfl ⋙ gradedRestriction P Λ β ν ≅
      contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ)) ⋙
        gradedRestriction P Λ β ρ :=
  NatIso.ofComponents (fun M ↦ gradedRestrictionCompObjIso P Λ β ν μ hρ hνμ M) fun {_ Y} f ↦ by
    ext x
    apply gradedRestriction_ext
    refine (contentCastObjAddEquiv P Λ _ _ Y).injective ?_
    simp only [Functor.comp_map, GradedModuleCat.hom_comp, LinearMap.comp_apply]
    refine (directIncl_gradedRestrictionCompObjIso_hom P Λ β ν μ hρ hνμ _).trans ?_
    rw [gradedRestrictionInclusion_map, contentCastObjAddEquiv_map]
    refine Eq.trans ?_
      (congrArg f.hom (directIncl_gradedRestrictionCompObjIso_hom P Λ β ν μ hρ hνμ x)).symm
    simp [iterIncl]

include hνμ in
/-- The components of `gradedRestrictionCompIso` do not change underlying vectors. Not `@[simp]`:
the types in its left-hand side mention composite functors, which `simp` unfolds. -/
theorem contentCastObjAddEquiv_gradedRestrictionCompIso_hom_app
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) :
    contentCastObjAddEquiv P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
        ((add_assoc β ν μ).trans (congrArg (β + ·) hρ)) M
        (gradedRestrictionInclusion P Λ β ρ _
          (((gradedRestrictionCompIso P Λ β ν μ hρ hνμ).hom.app M).hom x)) =
      gradedRestrictionInclusion P Λ (β + ν) μ M
        (contentCastObjAddEquiv P Λ _ _ _ (gradedRestrictionInclusion P Λ β ν _ x)) := by
  exact directIncl_gradedRestrictionCompObjIso_hom P Λ β ν μ hρ hνμ x

include hνμ in
/-- The inverse components of `gradedRestrictionCompIso` do not change underlying vectors. Not
`@[simp]`, for the same reason. -/
theorem gradedRestrictionInclusion_gradedRestrictionCompIso_inv_app
    (z : (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
        ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M)) :
    gradedRestrictionInclusion P Λ (β + ν) μ M
        (contentCastObjAddEquiv P Λ _ _ _ (gradedRestrictionInclusion P Λ β ν _
          (((gradedRestrictionCompIso P Λ β ν μ hρ hνμ).inv.app M).hom z))) =
      contentCastObjAddEquiv P Λ _ _ M (gradedRestrictionInclusion P Λ β ρ _ z) := by
  simp only [gradedRestrictionCompIso, NatIso.ofComponents_inv_app, gradedRestrictionCompObjIso,
    isoMk_inv_hom]
  simp [iterIncl]

end Transitivity

section Color

variable (β : I →₀ ℕ) (i : I) (m : ℕ)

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
      contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m 1).symm)
          ((add_assoc _ _ _).trans (congrArg (β + ·) (Finsupp.single_add i m 1).symm)) ⋙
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
        eqToIso (congrArg shiftFunctor (A.symmetrizer_mul_add_symmetrizer_mul Λ β i m))) ≪≫
    Functor.isoWhiskerRight
      (gradedRestrictionCompIso P Λ β (Finsupp.single i m) (Finsupp.single i 1)
        (Finsupp.single_add i m 1).symm (content_castAdd_eq_single i m 1)) _

/-- `gradedColorRestrictionCompIso` is assembled from the shift comparisons
`contentCastShiftIso` and `gradedRestrictionShiftIso`, the additivity of shifts, and the
transitivity isomorphism `gradedRestrictionCompIso`; their component formulas compute its
components. -/
theorem gradedColorRestrictionCompIso_def :
    gradedColorRestrictionCompIso.{v} P Λ β i m =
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
            eqToIso (congrArg shiftFunctor (A.symmetrizer_mul_add_symmetrizer_mul Λ β i m))) ≪≫
        Functor.isoWhiskerRight
          (gradedRestrictionCompIso P Λ β (Finsupp.single i m) (Finsupp.single i 1)
            (Finsupp.single_add i m 1).symm (content_castAdd_eq_single i m 1)) _ :=
  (rfl)

end Color

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
