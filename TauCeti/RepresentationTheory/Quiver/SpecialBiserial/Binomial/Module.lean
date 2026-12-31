/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Category.ModuleCat.RepresentationFinite
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.ProjectiveInjective
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Reduction
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.Annihilated
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Module.Injective.Envelope.Indecomposable
import TauCeti.Algebra.Module.Injective.Socle
import TauCeti.Algebra.Module.Submodule.Essential
import TauCeti.CategoryTheory.Skeletal
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Vertex
import TauCeti.RingTheory.Idempotents.Simple.Basic
import TauCeti.RingTheory.Uniserial.Basic

/-!
# Module reduction to the string quotient of a special biserial algebra

Let `(Q, I)` be a special biserial presentation over an arbitrary field `k`, `A = kQ ⧸ I`,
`L` the binomial socle ideal, and `S = kQ ⧸ stringIdeal I ≃ₐ[k] A ⧸ L` the associated string
algebra. This file establishes the module-level reduction from `A` to `S`:

* `IsSpecialBiserialPresentation.isIndecomposableModule_projective_injective_or_le_annihilator`:
  every indecomposable left `A`-module (in any universe, without a finite-generation hypothesis)
  is either a nonuniserial projective-injective module—necessarily isomorphic to `A eᵢ` for a
  unique binomial vertex `i`—or is annihilated by `L`.
* `IsSpecialBiserialPresentation.not_binomialSocleIdeal_le_annihilator_iff`: the two classes
  are disjoint, and an indecomposable `A`-module is not annihilated by `L` precisely when it is
  isomorphic to `A eᵢ` for some binomial vertex `i`.
* Inflation along `Ideal.Quotient.factor h.le_stringIdeal : A →+* S` is fully faithful, has
  essential image the `A`-modules annihilated by `L`, and preserves and reflects finite
  generation, indecomposability, and isomorphism classes.
* `IsSpecialBiserialPresentation.skeletonFiniteIndecomposableEquiv`: the skeleton of finite
  indecomposable `A`-modules decomposes as the disjoint union of the binomial vertices and the
  skeleton of finite indecomposable `S`-modules.
* `IsSpecialBiserialPresentation.isRepresentationFinite_iff_stringQuotient`: `A` is
  representation-finite if and only if its string quotient `S` is representation-finite.

## References

* B. Wald and J. Waschbüsch, *Tame biserial algebras*, J. Algebra 95 (1985), 480–500, §§1–2.
* I. Assem, J. C. Bustamante and P. Le Meur, *Special biserial algebras with no outer
  derivations*, Colloq. Math. 125 (2011), 83–98, §1.
-/

public section

namespace TauCeti.PathAlgebra

open CategoryTheory _root_.Quiver

universe u v w z

/-- A module isomorphic to `A eᵢ` at a binomial vertex `i` is not annihilated by the binomial
socle ideal. -/
theorem HasUniqueContinuation.not_binomialSocleIdeal_le_annihilator_of_isBinomialVertex
    {k : Type w} [CommRing k] [IsCancelMulZero k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] [Module.IsTorsionFree k (pathAlgebra k Q ⧸ I)]
    (hu : HasUniqueContinuation I) {i : Q} (hb : IsBinomialVertex I i)
    {M : Type z} [AddCommGroup M] [Module (pathAlgebra k Q ⧸ I) M]
    (e : (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
      Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I] M) :
    ¬ hu.binomialSocleIdeal ≤ Module.annihilator (pathAlgebra k Q ⧸ I) M := by
  obtain ⟨j, l, a, b, p, q, hab, c, hc⟩ := isBinomialVertex_iff.mp hb
  have hpq : IsBinomialPair I p.fullPath q.fullPath :=
    isBinomialPair_iff.mpr ⟨i, j, l, a, b, p, q, hab, rfl, rfl, c, hc⟩
  intro hle
  let ei : pathAlgebra k Q ⧸ I := Ideal.Quotient.mk I (vertexIdempotent k i)
  let gᵢ : Ideal.span {ei} := ⟨ei, Ideal.mem_span_singleton_self ei⟩
  have hzero := Module.mem_annihilator.mp
    (hle (hu.mem_binomialSocleIdeal.mpr hpq.mk_mem_binomialSocle)) (e gᵢ)
  rw [← map_smul] at hzero
  have hval : Ideal.Quotient.mk I p.fullPath * ei = 0 :=
    congrArg Subtype.val (e.injective (hzero.trans (map_zero e).symm))
  rw [← map_mul, ArrowTail.fullPath, mul_assoc, ofArrow_mul_vertexIdempotent_self] at hval
  exact p.vector_val_ne_zero (by simpa [ArrowTail.vector_val] using hval)

namespace IsSpecialBiserialPresentation

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (h : IsSpecialBiserialPresentation I)

include h

section Dichotomy

/-- An indecomposable left `A`-module is nonuniserial, projective, and injective if and only if
it is isomorphic to the vertex projective `A eᵢ` at a (necessarily unique) binomial vertex `i`. -/
theorem exists_isBinomialVertex_iff (M : Type z) [AddCommGroup M] [Module (pathAlgebra k Q ⧸ I) M] :
    (IsIndecomposableModule (pathAlgebra k Q ⧸ I) M ∧
      Module.Projective (pathAlgebra k Q ⧸ I) M ∧
      Module.Injective (pathAlgebra k Q ⧸ I) M ∧
      ¬ Std.Total (α := Submodule (pathAlgebra k Q ⧸ I) M) (· ≤ ·)) ↔
      ∃ i : Q, IsBinomialVertex I i ∧
        Nonempty ((Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
          Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I] M) := by
  let A := pathAlgebra k Q ⧸ I
  have : ∀ s t : Q, Finite (s ⟶ t) := h.hasTwoBranches.finite_hom
  have : FiniteDimensional k A := h.isAdmissibleIdeal.finiteDimensional_quotient
  have : IsArtinianRing A := isArtinian_of_tower k (inferInstance : IsArtinian k A)
  let := Fintype.ofFinite Q
  constructor
  · rintro ⟨hM, hP, hInj, hnu⟩
    have := hP; have := hInj
    have he := (completeOrthogonalIdempotents_vertexIdempotent k Q).map (Ideal.Quotient.mk I)
    have hprim (i : Q) : IsPrimitiveIdempotent (Ideal.Quotient.mk I (vertexIdempotent k i)) := by
      have := h.isAdmissibleIdeal.isLocalRing_end_span_vertexIdempotent i
      exact isPrimitiveIdempotent_of_isIndecomposableModule (he.idem i)
        isIndecomposableModule_of_isLocalRing_end
    obtain ⟨i, ⟨e⟩⟩ := he.exists_nonempty_linearEquiv_span_singleton hprim M hM
    let e' : M ≃ₗ[pathAlgebra k Q ⧸ I]
        (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
          Ideal (pathAlgebra k Q ⧸ I)) := e
    refine ⟨i, HasUniqueSuccessor.isBinomialVertex_of_not_total_of_isEssential
        h.hasUniqueContinuation.successor h.isAdmissibleIdeal ?_ ?_, ⟨e'.symm⟩⟩
    · intro htot; have := htot
      exact hnu (e'.toLinearMap.submodule_le_total_of_injective e'.injective)
    · intro U hU
      have hU' : U.comap e'.toLinearMap ≠ ⊥ := fun h0 ↦ hU (by
        rw [← Submodule.comap_id U, ← e'.comp_symm, Submodule.comap_comp, h0,
          Submodule.comap_bot, LinearMap.ker_eq_bot.mpr e'.symm.injective])
      have hess := (hM.isEssential_of_ne_bot hU').comap e'.symm.toLinearMap
      rwa [← Submodule.comap_comp, e'.comp_symm, Submodule.comap_id] at hess
  · rintro ⟨i, hb, ⟨e⟩⟩
    have hei := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i) (Ideal.Quotient.mk I)
    have := hei.projective_span_singleton
    have := h.isAdmissibleIdeal.isLocalRing_end_span_vertexIdempotent i
    have hinj := h.moduleInjective_span_vertexIdempotent_of_isBinomialVertex hb
    refine ⟨isIndecomposableModule_of_isLocalRing_end.of_linearEquiv e,
      Module.Projective.of_equiv e, ((Module.Baer.of_injective hinj).of_equiv e).injective, ?_⟩
    intro htot; have := htot
    exact not_submodule_le_total_span_vertexIdempotent_of_isBinomialVertex
      h.isAdmissibleIdeal.le_arrowIdeal_sq hb
      (e.toLinearMap.submodule_le_total_of_injective e.injective)

/-- Any indecomposable module not isomorphic to a binomial vertex projective is annihilated by
the binomial socle ideal. -/
theorem binomialSocleIdeal_le_annihilator_of_not_binomial {M : Type z} [AddCommGroup M]
    [Module (pathAlgebra k Q ⧸ I) M] (hM : IsIndecomposableModule (pathAlgebra k Q ⧸ I) M)
    (hne : ∀ i : Q, IsBinomialVertex I i →
      ¬ Nonempty ((Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
        Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I] M)) :
    h.hasUniqueContinuation.binomialSocleIdeal ≤ Module.annihilator (pathAlgebra k Q ⧸ I) M := by
  rw [h.binomialSocleIdeal_eq_iSup_socle]
  refine iSup₂_le fun i hb ↦ ?_
  have := h.moduleInjective_span_vertexIdempotent_of_isBinomialVertex hb
  have := h.isAdmissibleIdeal.isLocalRing_end_span_vertexIdempotent i
  exact hM.map_socle_le_annihilator_of_not_linearEquiv isIndecomposableModule_of_isLocalRing_end
    (hne i hb)

/-- An indecomposable left `A`-module fails to be annihilated by the binomial socle ideal if
and only if it is isomorphic to the vertex projective `A eᵢ` at a binomial vertex `i`. -/
theorem not_binomialSocleIdeal_le_annihilator_iff {M : Type z} [AddCommGroup M]
    [Module (pathAlgebra k Q ⧸ I) M] (hM : IsIndecomposableModule (pathAlgebra k Q ⧸ I) M) :
    ¬ h.hasUniqueContinuation.binomialSocleIdeal ≤ Module.annihilator (pathAlgebra k Q ⧸ I) M ↔
      ∃ i : Q, IsBinomialVertex I i ∧
        Nonempty ((Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
          Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I] M) :=
  ⟨fun hna ↦ by
    by_contra hno
    exact hna (h.binomialSocleIdeal_le_annihilator_of_not_binomial hM fun i hb he ↦
      hno ⟨i, hb, he⟩),
    fun ⟨_, hb, ⟨e⟩⟩ ↦
      h.hasUniqueContinuation.not_binomialSocleIdeal_le_annihilator_of_isBinomialVertex hb e⟩

/-- Every indecomposable left `A`-module is either a binomial vertex projective or annihilated
by the binomial socle ideal. -/
theorem isIndecomposableModule_binomial_or_le_annihilator {M : Type z} [AddCommGroup M]
    [Module (pathAlgebra k Q ⧸ I) M] (hM : IsIndecomposableModule (pathAlgebra k Q ⧸ I) M) :
    (∃ i : Q, IsBinomialVertex I i ∧
      Nonempty ((Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
        Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I] M)) ∨
      h.hasUniqueContinuation.binomialSocleIdeal ≤ Module.annihilator (pathAlgebra k Q ⧸ I) M := by
  by_cases ha : h.hasUniqueContinuation.binomialSocleIdeal ≤ Module.annihilator _ M
  · exact Or.inr ha
  · exact Or.inl ((h.not_binomialSocleIdeal_le_annihilator_iff hM).mp ha)

/-- **Module dichotomy for the binomial-socle reduction.** Every indecomposable left `A`-module
is either a nonuniserial projective-injective module or is annihilated by the binomial socle
ideal. -/
theorem isIndecomposableModule_projective_injective_or_le_annihilator {M : Type z}
    [AddCommGroup M] [Module (pathAlgebra k Q ⧸ I) M]
    (hM : IsIndecomposableModule (pathAlgebra k Q ⧸ I) M) :
    (Module.Projective (pathAlgebra k Q ⧸ I) M ∧
      Module.Injective (pathAlgebra k Q ⧸ I) M ∧
      ¬ Std.Total (α := Submodule (pathAlgebra k Q ⧸ I) M) (· ≤ ·)) ∨
      h.hasUniqueContinuation.binomialSocleIdeal ≤ Module.annihilator (pathAlgebra k Q ⧸ I) M := by
  rcases h.isIndecomposableModule_binomial_or_le_annihilator hM with hbin | hann
  · exact Or.inl ((h.exists_isBinomialVertex_iff M).mpr hbin).2
  · exact Or.inr hann

end Dichotomy

section Inflation

/-- Inflation of modules from the string quotient `kQ ⧸ stringIdeal I` to `kQ ⧸ I` is full. -/
theorem full_restrictScalars_factor_stringIdeal :
    (ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).Full :=
  (Ideal.Quotient.factor h.le_stringIdeal).full_restrictScalars
    (Ideal.Quotient.factor_surjective h.le_stringIdeal)

/-- The essential image of inflation from the string quotient consists precisely of the
modules annihilated by the binomial socle ideal. -/
theorem essImage_restrictScalars_factor_stringIdeal (M : ModuleCat.{z} (pathAlgebra k Q ⧸ I)) :
    (ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).essImage M ↔
      h.hasUniqueContinuation.binomialSocleIdeal ≤ Module.annihilator (pathAlgebra k Q ⧸ I) M := by
  have heq := (Ideal.Quotient.factor h.le_stringIdeal).essImage_restrictScalars.{z}
    (Ideal.Quotient.factor_surjective h.le_stringIdeal)
  rw [show (ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).essImage M ↔
      Module.IsTorsionBySet (pathAlgebra k Q ⧸ I) M
        (RingHom.ker (Ideal.Quotient.factor h.le_stringIdeal) : Set (pathAlgebra k Q ⧸ I)) from
    iff_of_eq (congrFun heq M), h.ker_factor_stringIdeal,
    Module.isTorsionBySet_iff_subset_annihilator]
  rfl

/-- Inflation from the string quotient preserves and reflects indecomposability. -/
theorem indecomposable_restrictScalars_factor_stringIdeal_iff
    (M : ModuleCat.{z} (pathAlgebra k Q ⧸ stringIdeal I)) :
    Indecomposable
        ((ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).obj M) ↔
      Indecomposable M := by
  have : (ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).Full :=
    h.full_restrictScalars_factor_stringIdeal
  let F := ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)
  have hbij : Function.Bijective (F.map : (M ⟶ M) → (F.obj M ⟶ F.obj M)) :=
    (Functor.FullyFaithful.ofFullyFaithful F).map_bijective M M
  refine ⟨fun hFM ↦ ?_, fun hM ↦ F.indecomposable_obj_of_map_bijective hM hbij⟩
  rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id] at hFM ⊢
  refine ⟨fun h0 ↦ hFM.1 ((Limits.IsZero.iff_id_eq_zero _).mpr (by
      rw [← F.map_id, (Limits.IsZero.iff_id_eq_zero _).mp h0, F.map_zero])),
    fun e he ↦ ?_⟩
  rcases hFM.2 (F.map e) (by rw [← F.map_comp, he]) with h0 | h1
  · exact Or.inl (hbij.1 (h0.trans (F.map_zero M M).symm))
  · exact Or.inr (hbij.1 (h1.trans (F.map_id M).symm))

/-- Inflation from the string quotient preserves and reflects isomorphism classes. -/
theorem nonempty_iso_restrictScalars_factor_stringIdeal_iff
    (M N : ModuleCat.{z} (pathAlgebra k Q ⧸ stringIdeal I)) :
    Nonempty ((ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).obj M ≅
        (ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).obj N) ↔
      Nonempty (M ≅ N) := by
  have : (ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).Full :=
    h.full_restrictScalars_factor_stringIdeal
  exact (Functor.FullyFaithful.ofFullyFaithful
    (ModuleCat.restrictScalars.{z}
      (Ideal.Quotient.factor h.le_stringIdeal))).isoEquiv.symm.nonempty_congr

/-- Inflation from the string quotient preserves and reflects finite generation. -/
theorem finite_restrictScalars_factor_stringIdeal_iff
    (M : ModuleCat.{z} (pathAlgebra k Q ⧸ stringIdeal I)) :
    Module.Finite (pathAlgebra k Q ⧸ I)
        ((ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).obj M) ↔
      Module.Finite (pathAlgebra k Q ⧸ stringIdeal I) M :=
  (Ideal.Quotient.factor h.le_stringIdeal).finite_restrictScalars_iff
    (Ideal.Quotient.factor_surjective h.le_stringIdeal) M

end Inflation

section Skeleton

/-- A finite indecomposable vertex projective at a binomial vertex, packaged in the full
subcategory of finite indecomposable modules. -/
private noncomputable def binomialObject (i : {i : Q // IsBinomialVertex I i}) :
    ObjectProperty.FullSubcategory
      (fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I) ↦
        Module.Finite (pathAlgebra k Q ⧸ I) M ∧ Indecomposable M) :=
  ⟨ModuleCat.of (pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i.val)} :
        Ideal (pathAlgebra k Q ⧸ I)),
    Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _),
    (indecomposable_iff_isIndecomposableModule _).mpr
      (by
        have := h.isAdmissibleIdeal.isLocalRing_end_span_vertexIdempotent i.val
        exact isIndecomposableModule_of_isLocalRing_end)⟩

/-- Inflating a finite indecomposable module over the string quotient yields a finite
indecomposable module over the special biserial algebra. -/
private noncomputable def inflateFiniteIndecomposable
    (M : ObjectProperty.FullSubcategory
      (fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ stringIdeal I) ↦
        Module.Finite (pathAlgebra k Q ⧸ stringIdeal I) M ∧ Indecomposable M)) :
    ObjectProperty.FullSubcategory
      (fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I) ↦
        Module.Finite (pathAlgebra k Q ⧸ I) M ∧ Indecomposable M) :=
  ⟨(ModuleCat.restrictScalars.{max u v w} (Ideal.Quotient.factor h.le_stringIdeal)).obj M.obj,
    (h.finite_restrictScalars_factor_stringIdeal_iff M.obj).mpr M.property.1,
    (h.indecomposable_restrictScalars_factor_stringIdeal_iff M.obj).mpr M.property.2⟩

/-- The forward map of `skeletonFiniteIndecomposableEquiv`, combining the binomial vertex
projectives with the inflated string-quotient modules. -/
private noncomputable def skeletonFiniteIndecomposableFun :
    {i : Q // IsBinomialVertex I i} ⊕
        Skeleton (ObjectProperty.FullSubcategory
          fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ stringIdeal I) ↦
            Module.Finite (pathAlgebra k Q ⧸ stringIdeal I) M ∧ Indecomposable M) →
      Skeleton (ObjectProperty.FullSubcategory
        fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I) ↦
          Module.Finite (pathAlgebra k Q ⧸ I) M ∧ Indecomposable M) :=
  Sum.elim (fun i ↦ toSkeleton (h.binomialObject i))
    (ObjectProperty.skeletonLift _ (fun M ↦ toSkeleton (h.inflateFiniteIndecomposable M))
      fun _ _ ⟨e⟩ ↦ (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mpr
        ⟨(ModuleCat.restrictScalars.{max u v w} (Ideal.Quotient.factor h.le_stringIdeal)).mapIso e⟩)

private theorem skeletonFiniteIndecomposableFun_injective :
    Function.Injective h.skeletonFiniteIndecomposableFun := by
  intro x y hxy
  rcases x with i | x <;> rcases y with j | y
  · obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mp hxy
    exact congrArg Sum.inl (Subtype.ext
      ((IsAdmissibleIdeal.nonempty_linearEquiv_span_vertexIdempotent_iff
        h.isAdmissibleIdeal.le_arrowIdeal i.val j.val).mp ⟨e.toLinearEquiv⟩))
  · exfalso
    rw [← toSkeleton_fromSkeleton_obj y] at hxy
    simp only [skeletonFiniteIndecomposableFun, Sum.elim_inl, Sum.elim_inr,
      ObjectProperty.skeletonLift_toSkeleton] at hxy
    obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mp hxy
    have hann := (h.essImage_restrictScalars_factor_stringIdeal
      (h.inflateFiniteIndecomposable ((fromSkeleton _).obj y)).obj).mp
      ⟨((fromSkeleton _).obj y).obj, ⟨Iso.refl _⟩⟩
    exact h.hasUniqueContinuation.not_binomialSocleIdeal_le_annihilator_of_isBinomialVertex
      i.property e.toLinearEquiv hann
  · exfalso
    rw [← toSkeleton_fromSkeleton_obj x] at hxy
    simp only [skeletonFiniteIndecomposableFun, Sum.elim_inl, Sum.elim_inr,
      ObjectProperty.skeletonLift_toSkeleton] at hxy
    obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mp hxy
    have hann := (h.essImage_restrictScalars_factor_stringIdeal
      (h.inflateFiniteIndecomposable ((fromSkeleton _).obj x)).obj).mp
      ⟨((fromSkeleton _).obj x).obj, ⟨Iso.refl _⟩⟩
    exact h.hasUniqueContinuation.not_binomialSocleIdeal_le_annihilator_of_isBinomialVertex
      j.property e.symm.toLinearEquiv hann
  · rw [← toSkeleton_fromSkeleton_obj x, ← toSkeleton_fromSkeleton_obj y] at hxy ⊢
    simp only [skeletonFiniteIndecomposableFun, Sum.elim_inr,
      ObjectProperty.skeletonLift_toSkeleton] at hxy
    obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mp hxy
    obtain ⟨e'⟩ := (h.nonempty_iso_restrictScalars_factor_stringIdeal_iff _ _).mp ⟨e⟩
    exact congrArg Sum.inr
      ((ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mpr ⟨e'⟩)

private theorem skeletonFiniteIndecomposableFun_surjective :
    Function.Surjective h.skeletonFiniteIndecomposableFun := by
  intro y
  let M := (fromSkeleton _).obj y
  have := M.property.1
  have hMind : IsIndecomposableModule (pathAlgebra k Q ⧸ I) M.obj :=
    (indecomposable_iff_isIndecomposableModule M.obj).mp M.property.2
  rcases h.isIndecomposableModule_binomial_or_le_annihilator hMind with ⟨i, hb, ⟨e⟩⟩ | hann
  · refine ⟨Sum.inl ⟨i, hb⟩, ?_⟩
    rw [← toSkeleton_fromSkeleton_obj y]
    exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mpr ⟨e.toModuleIso⟩
  · obtain ⟨N, ⟨e⟩⟩ := (h.essImage_restrictScalars_factor_stringIdeal M.obj).mpr hann
    have hNfin : Module.Finite (pathAlgebra k Q ⧸ stringIdeal I) N :=
      (h.finite_restrictScalars_factor_stringIdeal_iff N).mp
        (Module.Finite.equiv e.toLinearEquiv.symm)
    have hNind : Indecomposable N :=
      (h.indecomposable_restrictScalars_factor_stringIdeal_iff N).mp (M.property.2.of_iso e.symm)
    refine ⟨Sum.inr (toSkeleton ⟨N, hNfin, hNind⟩), ?_⟩
    rw [← toSkeleton_fromSkeleton_obj y]
    simp only [skeletonFiniteIndecomposableFun, Sum.elim_inr,
      ObjectProperty.skeletonLift_toSkeleton]
    exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mpr ⟨e⟩

/-- The finite indecomposable `A`-modules partition into the binomial vertex projectives and
the inflated finite indecomposable modules over the string quotient `kQ ⧸ stringIdeal I`. -/
noncomputable def skeletonFiniteIndecomposableEquiv :
    {i : Q // IsBinomialVertex I i} ⊕
        Skeleton (ObjectProperty.FullSubcategory
          fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ stringIdeal I) ↦
            Module.Finite (pathAlgebra k Q ⧸ stringIdeal I) M ∧ Indecomposable M) ≃
      Skeleton (ObjectProperty.FullSubcategory
        fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I) ↦
          Module.Finite (pathAlgebra k Q ⧸ I) M ∧ Indecomposable M) :=
  Equiv.ofBijective h.skeletonFiniteIndecomposableFun
    ⟨h.skeletonFiniteIndecomposableFun_injective, h.skeletonFiniteIndecomposableFun_surjective⟩

/-- The left summand of `skeletonFiniteIndecomposableEquiv` sends a binomial vertex `i` to
the isomorphism class of the vertex projective `A eᵢ`. -/
@[simp]
theorem skeletonFiniteIndecomposableEquiv_inl_eq_toSkeleton_iff
    (i : {i : Q // IsBinomialVertex I i})
    (M : ObjectProperty.FullSubcategory
      fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I) ↦
        Module.Finite (pathAlgebra k Q ⧸ I) M ∧ Indecomposable M) :
    h.skeletonFiniteIndecomposableEquiv (Sum.inl i) = toSkeleton M ↔
      Nonempty ((Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i.val)} :
        Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I] M.obj) := by
  change toSkeleton (h.binomialObject i) = toSkeleton M ↔ _
  rw [ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨e.toModuleIso⟩⟩

/-- The right summand of `skeletonFiniteIndecomposableEquiv` sends the class of a string
module `M` to the isomorphism class of its inflation to `A`. -/
@[simp]
theorem skeletonFiniteIndecomposableEquiv_inr_eq_toSkeleton_iff
    (M : ObjectProperty.FullSubcategory
      fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ stringIdeal I) ↦
        Module.Finite (pathAlgebra k Q ⧸ stringIdeal I) M ∧ Indecomposable M)
    (N : ObjectProperty.FullSubcategory
      fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I) ↦
        Module.Finite (pathAlgebra k Q ⧸ I) M ∧ Indecomposable M) :
    h.skeletonFiniteIndecomposableEquiv (Sum.inr (toSkeleton M)) = toSkeleton N ↔
      Nonempty ((ModuleCat.restrictScalars.{max u v w}
        (Ideal.Quotient.factor h.le_stringIdeal)).obj M.obj ≅ N.obj) := by
  change h.skeletonFiniteIndecomposableFun (Sum.inr (toSkeleton M)) = toSkeleton N ↔ _
  simp only [skeletonFiniteIndecomposableFun, Sum.elim_inr,
    ObjectProperty.skeletonLift_toSkeleton]
  exact ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _

/-- A special biserial bound quiver algebra is representation-finite if and only if its
string quotient is representation-finite. -/
theorem isRepresentationFinite_iff_stringQuotient [Small.{z} (pathAlgebra k Q ⧸ I)] :
    IsRepresentationFinite.{z} (pathAlgebra k Q ⧸ I) ↔
      IsRepresentationFinite.{z} (pathAlgebra k Q ⧸ stringIdeal I) := by
  have : Small.{z} (pathAlgebra k Q ⧸ stringIdeal I) :=
    small_of_surjective (Ideal.Quotient.factor_surjective h.le_stringIdeal)
  rw [isRepresentationFinite_iff, isRepresentationFinite_iff,
    (skeletonFiniteIndecomposableEquivSkeletonFiniteIndecomposable.{z, max u v w}
      (pathAlgebra k Q ⧸ I)).finite_iff,
    (skeletonFiniteIndecomposableEquivSkeletonFiniteIndecomposable.{z, max u v w}
      (pathAlgebra k Q ⧸ stringIdeal I)).finite_iff,
    ← h.skeletonFiniteIndecomposableEquiv.finite_iff]
  exact ⟨fun hfin ↦ let _ := hfin
      Finite.of_injective (Sum.inr (α := {i : Q // IsBinomialVertex I i})) Sum.inr_injective,
    fun hfin ↦ let _ := hfin; inferInstance⟩

end Skeleton

end IsSpecialBiserialPresentation

end TauCeti.PathAlgebra
