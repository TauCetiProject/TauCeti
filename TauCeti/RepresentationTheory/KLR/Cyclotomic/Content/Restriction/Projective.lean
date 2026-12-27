/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Finite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Projective
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Functors
public import TauCeti.RingTheory.Idempotents.Corner.Projective

/-!
# Cyclotomic restriction preserves finitely generated projectives

Cyclotomic restriction sends an `R^Λ(β + ν)`-module `M` to the `R^Λ(β)`-module `e(β,ν)M`, on
which `R^Λ(β)` acts through the initial strands. This file proves that `e(β,ν)M` is finitely
generated, respectively projective, when `M` is. For the regular module this is the left-module
form of Kang–Kashiwara's Theorem 4.5: `e(β,ν)R^Λ(β + ν)` is a finitely generated projective left
`R^Λ(β)`-module. For `ν = αᵢ` it says that the functor `Eᵢ`, which is exact, preserves finitely
generated projectives, so it acts on Grothendieck groups of projectives.

Inflate `M` to a module over the strand-count algebra `R^Λₙ₊ₘ`, and restrict it to the algebra
`R^Λₙ` of the initial strands. Both steps preserve finite generation and projectivity, the second
because `R^Λₙ₊ₘ` is a finitely generated projective left `R^Λₙ`-module
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.finite_toModule_initialBlockMap` and
`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.projective_toModule_initialBlockMap`).
The idempotent `e(β,ν)` commutes with the initial strands, so `e(β,ν)M` is an `R^Λₙ`-linear
direct summand of `M`. The action of `R^Λₙ` on it factors through the central compression
`R^Λₙ → R^Λ(β)`, along which finite generation and projectivity descend.

Everything holds over every commutative coefficient ring and for all parameters, with finitely
many colours. The graded functors have the same underlying modules, so the same holds for them.

## Main results

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.finite_restriction_obj` and
  `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.projective_restriction_obj`: restriction preserves
  finite generation and projectivity.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.projective_gradedRestriction_obj` and
  `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.projective_gradedColorRestriction_obj`: the same for
  graded restriction and for the graded functor `Eᵢ`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Theorem 4.5 and Corollary 4.6.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe v

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β ν : I →₀ ℕ)

/-- The initial strands `R^Λₙ` mapped to `R^Λ(β + ν)`: placement in `R^Λₙ₊ₘ`, then the
total-content compression. -/
private abbrev initialStrandsHom :
    CyclotomicQuiverHeckeAlgebra P β.degree Λ →+*
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner :=
  ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom ℕ
    (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).toRingHom.comp
      (initialBlockMap P Λ β.degree (β.degree + ν.degree) (by omega)).toRingHom

variable (M : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
  (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner)

/-- On `e(β,ν)M` the initial strands act through their compression to content `β`. -/
private theorem restrictionInclusion_compressAlgHom_smul
    (z : CyclotomicQuiverHeckeAlgebra P β.degree Λ) (x : (restriction P Λ β ν).obj M) :
    restrictionInclusion P Λ β ν M
        ((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom ℕ
          (isMulCentral_mkAlgHom_contentIdempotent β) z • x) =
      (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
          (initialBlockMap P Λ β.degree (β.degree + ν.degree) (by omega) z) •
        restrictionInclusion P Λ β ν M x := by
  have hz : (contentInitialBlockMap P Λ β.degree ν.degree β ν
      ((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom ℕ
        (isMulCentral_mkAlgHom_contentIdempotent β) z)).val =
      initialBlockMap P Λ β.degree (β.degree + ν.degree) (by omega) z *
        concatIdempotent P Λ β.degree ν.degree β ν := by
    rw [val_contentInitialBlockMap_apply, IsIdempotentElem.val_compressAlgHom,
      ((isMulCentral_mkAlgHom_contentIdempotent β).comm z).eq, map_mul, mul_assoc,
      ← concatIdempotent_def]
  rw [restrictionInclusion_smul, hz, map_mul, mul_smul,
    concatIdempotent_smul_restrictionInclusion]

/-- As a module over the initial strands, the restriction `e(β,ν)M` is a direct summand of `M`. -/
private theorem exists_restriction_retract :
    letI := Module.compHom M (initialStrandsHom P Λ β ν)
    letI := Module.compHom ((restriction P Λ β ν).obj M)
      ((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ)
        β).compressAlgHom ℕ (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom
    ∃ (i : (restriction P Λ β ν).obj M →ₗ[CyclotomicQuiverHeckeAlgebra P β.degree Λ] M)
      (p : M →ₗ[CyclotomicQuiverHeckeAlgebra P β.degree Λ] (restriction P Λ β ν).obj M),
      p ∘ₗ i = LinearMap.id := by
  let _ := Module.compHom M (initialStrandsHom P Λ β ν)
  let _ := Module.compHom ((restriction P Λ β ν).obj M)
    ((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ)
      β).compressAlgHom ℕ (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom
  let c := (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
  let f := concatIdempotent P Λ β.degree ν.degree β ν
  let ι := initialBlockMap P Λ β.degree (β.degree + ν.degree) (by omega)
  -- The block projection is an idempotent commuting with the initial strands.
  have hf : IsIdempotentElem f := isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν
  have hcomm (z : CyclotomicQuiverHeckeAlgebra P β.degree Λ) : Commute f (ι z) := by
    simp only [f, concatIdempotent_def]
    exact (((isMulCentral_mkAlgHom_contentIdempotent β).comm z).map ι).mul_left
      (commute_initialBlockMap_finalBlockMap P Λ β.degree ν.degree z _).symm
  have hsmulM (z : CyclotomicQuiverHeckeAlgebra P β.degree Λ) (x : M) : z • x = c (ι z) • x := by
    -- The action on `M` is defined by `initialStrandsHom`.
    have h : z • x = initialStrandsHom P Λ β ν z • x := rfl
    have hc : initialStrandsHom P Λ β ν z = c (ι z) :=
      (IsIdempotentElem.compressAlgHom_apply ..).trans
        (IsIdempotentElem.compressAlgHom_apply ..).symm
    rw [h, hc]
  have hsmul (z : CyclotomicQuiverHeckeAlgebra P β.degree Λ) (x : (restriction P Λ β ν).obj M) :
      restrictionInclusion P Λ β ν M (z • x) = c (ι z) • restrictionInclusion P Λ β ν M x := by
    rw [MulAction.compHom_smul_def]
    exact restrictionInclusion_compressAlgHom_smul P Λ β ν M z x
  have hfix (x : M) : c f • c f • x = c f • x := by rw [← mul_smul, ← map_mul, hf.eq]
  refine ⟨{ restrictionInclusion P Λ β ν M with
      map_smul' := fun z x ↦ (hsmul z x).trans (hsmulM z _).symm },
    { toFun x := restrictionMk P Λ β ν M (c f • x) (hfix x)
      map_add' x y := restriction_ext P Λ β ν M (by simp)
      map_smul' z x := restriction_ext P Λ β ν M ?_ }, LinearMap.ext fun x ↦ ?_⟩
  · rw [RingHom.id_apply, hsmul, restrictionInclusion_restrictionMk,
      restrictionInclusion_restrictionMk, hsmulM, ← mul_smul, ← map_mul, (hcomm z).eq, map_mul,
      mul_smul]
  · apply restriction_ext
    exact (restrictionInclusion_restrictionMk P Λ β ν M _ _).trans
      (concatIdempotent_smul_restrictionInclusion P Λ β ν M x)

/-- Finite generation and projectivity pass from `M` to `e(β,ν)M`. Both pass from the
total-content algebra to `R^Λₙ₊ₘ`, then to the initial strands, where `e(β,ν)M` is a direct
summand of `M`, and descend along the compression to content `β`. -/
private theorem finite_and_projective_restriction_obj :
    (Module.Finite (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner M →
      Module.Finite (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree) (Λ := Λ) β).Corner ((restriction P Λ β ν).obj M)) ∧
    (Module.Projective (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner M →
      Module.Projective (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree) (Λ := Λ) β).Corner ((restriction P Λ β ν).obj M)) := by
  let hB := isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)
  let hcB := isMulCentral_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)
  let hD := isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β
  let hcD := isMulCentral_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β
  let _ := (initialBlockMap P Λ β.degree (β.degree + ν.degree) (by omega)).toRingHom.toModule
  let _ := hB.cornerCompHomModule hcB
  let _ := hD.cornerCompHomModule hcD
  let _ : Module (CyclotomicQuiverHeckeAlgebra P (β.degree + ν.degree) Λ) M :=
    Module.compHom M (hB.compressAlgHom ℕ hcB).toRingHom
  let _ := Module.compHom M (initialStrandsHom P Λ β ν)
  let _ := Module.compHom ((restriction P Λ β ν).obj M) (hD.compressAlgHom ℕ hcD).toRingHom
  have : IsScalarTower (CyclotomicQuiverHeckeAlgebra P (β.degree + ν.degree) Λ) hB.Corner M :=
    SMul.comp.isScalarTower _
  have : IsScalarTower (CyclotomicQuiverHeckeAlgebra P β.degree Λ) hD.Corner
    ((restriction P Λ β ν).obj M) := SMul.comp.isScalarTower _
  have : IsScalarTower (CyclotomicQuiverHeckeAlgebra P β.degree Λ)
      (CyclotomicQuiverHeckeAlgebra P (β.degree + ν.degree) Λ) M :=
    ⟨fun z x y ↦ by
      simp only [MulAction.compHom_smul_def, smul_eq_mul, map_mul, mul_smul]
      -- What remains is the definition of the action on `M` by `initialStrandsHom`.
      rfl⟩
  have : IsScalarTower (CyclotomicQuiverHeckeAlgebra P β.degree Λ)
      (CyclotomicQuiverHeckeAlgebra P (β.degree + ν.degree) Λ)
      (CyclotomicQuiverHeckeAlgebra P (β.degree + ν.degree) Λ) :=
    ⟨fun z x y ↦ by simp [MulAction.compHom_smul_def, mul_assoc]⟩
  obtain ⟨i, p, hpi⟩ := exists_restriction_retract P Λ β ν M
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := finite_toModule_initialBlockMap P Λ (Nat.le_add_right β.degree ν.degree)
    have : Module.Finite (CyclotomicQuiverHeckeAlgebra P (β.degree + ν.degree) Λ) hB.Corner :=
      .of_surjective (Module.compHom.toLinearMap (hB.compressAlgHom ℕ hcB).toRingHom)
        (hB.compressAlgHom_surjective ℕ hcB)
    have : Module.Finite (CyclotomicQuiverHeckeAlgebra P (β.degree + ν.degree) Λ) M :=
      .trans hB.Corner M
    have : Module.Finite (CyclotomicQuiverHeckeAlgebra P β.degree Λ) M :=
      .trans (CyclotomicQuiverHeckeAlgebra P (β.degree + ν.degree) Λ) M
    have : Module.Finite (CyclotomicQuiverHeckeAlgebra P β.degree Λ)
        ((restriction P Λ β ν).obj M) :=
      .of_surjective p (LinearMap.surjective_of_comp_eq_id i p hpi)
    exact .of_restrictScalars_finite (CyclotomicQuiverHeckeAlgebra P β.degree Λ) _ _
  · have := projective_toModule_initialBlockMap P Λ (Nat.le_add_right β.degree ν.degree)
    have : Module.Projective (CyclotomicQuiverHeckeAlgebra P (β.degree + ν.degree) Λ) M :=
      (hB.projective_corner_iff hcB M).2 ‹_›
    have : Module.Projective (CyclotomicQuiverHeckeAlgebra P β.degree Λ) M :=
      .trans _ (CyclotomicQuiverHeckeAlgebra P (β.degree + ν.degree) Λ) M
    exact (hD.projective_corner_iff hcD _).1 (.of_split i p hpi)

/-- **Cyclotomic restriction preserves finite generation**: `e(β,ν)M` is a finitely generated
`R^Λ(β)`-module when `M` is a finitely generated `R^Λ(β + ν)`-module. -/
instance finite_restriction_obj
    [Module.Finite (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner M] :
    Module.Finite (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ((restriction P Λ β ν).obj M) :=
  (finite_and_projective_restriction_obj P Λ β ν M).1 ‹_›

/-- **Cyclotomic restriction preserves projectives** (Kang–Kashiwara, Corollary 4.6): `e(β,ν)M`
is a projective `R^Λ(β)`-module when `M` is a projective `R^Λ(β + ν)`-module. For the regular
module this says that `e(β,ν)R^Λ(β + ν)` is projective as a left `R^Λ(β)`-module. -/
instance projective_restriction_obj
    [Module.Projective (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner M] :
    Module.Projective (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ((restriction P Λ β ν).obj M) :=
  (finite_and_projective_restriction_obj P Λ β ν M).2 ‹_›

section Graded

open GradedModuleCat

variable (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)))

/-- Graded cyclotomic restriction preserves finite generation. -/
instance finite_gradedRestriction_obj
    [Module.Finite (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner N] :
    Module.Finite (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ((gradedRestriction P Λ β ν).obj N) :=
  -- Forgetting the grading keeps the underlying module.
  have : Module.Finite (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner (toModuleCat.obj N) := ‹_›
  .equiv (gradedRestrictionObjLinearEquiv P Λ β ν N).symm

/-- Graded cyclotomic restriction preserves projectivity of underlying modules. -/
instance projective_gradedRestriction_obj
    [Module.Projective (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner N] :
    Module.Projective (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ((gradedRestriction P Λ β ν).obj N) :=
  -- Forgetting the grading keeps the underlying module.
  have : Module.Projective (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner (toModuleCat.obj N) := ‹_›
  .of_equiv (gradedRestrictionObjLinearEquiv P Λ β ν N).symm

variable (i : I)
  (L : GradedModuleCat.{v} (contentGradedPiece P Λ
    (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1)))

/-- The functor `Eᵢ` preserves finite generation. -/
instance finite_gradedColorRestriction_obj
    [Module.Finite (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + (Finsupp.single i 1).degree) (Λ := Λ)
        (β + Finsupp.single i 1)).Corner L] :
    Module.Finite (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ((gradedColorRestriction P Λ β i).obj L) :=
  -- The grading shift keeps the underlying module.
  inferInstanceAs (Module.Finite _ ((gradedRestriction P Λ β _).obj L))

/-- The functor `Eᵢ` preserves projectivity of underlying modules. -/
instance projective_gradedColorRestriction_obj
    [Module.Projective (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + (Finsupp.single i 1).degree) (Λ := Λ)
        (β + Finsupp.single i 1)).Corner L] :
    Module.Projective (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ((gradedColorRestriction P Λ β i).obj L) :=
  -- The grading shift keeps the underlying module.
  inferInstanceAs (Module.Projective _ ((gradedRestriction P Λ β _).obj L))

end Graded

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
