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
import TauCeti.Algebra.Module.Injective.Socle
import TauCeti.CategoryTheory.Functor.Indecomposable
import TauCeti.CategoryTheory.Skeletal
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Vertex
import TauCeti.RingTheory.Idempotents.Simple.Basic
import TauCeti.RingTheory.Uniserial.Basic

/-!
# Module reduction to the string quotient of a special biserial algebra

Let `(Q, I)` be a special biserial presentation over an arbitrary field `k`, `A = kQ ⧸ I`,
`L` the binomial socle ideal, and `S = kQ ⧸ stringIdeal I ≃ₐ[k] A ⧸ L` the associated string
algebra. This file establishes the module-level reduction from `A` to `S`:

* `IsSpecialBiserialPresentation.projective_injective_or_le_annihilator_of_isIndecomposableModule`:
  every indecomposable left `A`-module (in any universe, without a finite-generation hypothesis)
  is either a nonuniserial projective-injective module or is annihilated by `L`.
* `IsSpecialBiserialPresentation.exists_isBinomialVertex_iff`: the indecomposable nonuniserial
  projective-injective `A`-modules are those isomorphic to `A eᵢ` for some binomial vertex `i`.
  The vertex `i` is unique by `nonempty_linearEquiv_span_vertexIdempotent_iff`.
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

/-- A nonzero module over a `k`-algebra contains a copy of the field `k`, so its universe does. -/
private theorem small_of_nontrivial_module (k : Type w) {A : Type u} [Field k] [Ring A]
    [Algebra k A] (M : Type z) [AddCommGroup M] [Module A M] [Nontrivial M] : Small.{z} k := by
  let := Module.compHom M (algebraMap k A)
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact small_of_injective (smul_left_injective k hx)

/-- In a universe containing no copy of the field `k`, a `k`-algebra has no indecomposable
modules. -/
private theorem isRepresentationFinite_of_not_small {k : Type w} (A : Type u) [Field k] [Ring A]
    [Algebra k A] (hk : ¬ Small.{z} k) : IsRepresentationFinite.{z} A := by
  rw [isRepresentationFinite_iff]
  have : IsEmpty (Skeleton (ObjectProperty.FullSubcategory
      fun M : ModuleCat.{z} A ↦ Module.Finite A M ∧ Indecomposable M)) := ⟨fun y ↦ hk <| by
    let M := (fromSkeleton _).obj y
    have := ((indecomposable_iff_isIndecomposableModule M.obj).mp M.property.2).nontrivial
    exact small_of_nontrivial_module k (A := A) M.obj⟩
  infer_instance

/-- A module isomorphic to `A eᵢ` at a binomial vertex `i` is not annihilated by the binomial
socle ideal. -/
theorem HasUniqueContinuation.not_binomialSocleIdeal_le_annihilator_of_isBinomialVertex
    {k : Type w} [CommRing k] [IsCancelMulZero k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] [Module.IsTorsionFree k (pathAlgebra k Q ⧸ I)]
    (hu : HasUniqueContinuation I) {i : Q} (hb : I.IsBinomialVertex i)
    {M : Type z} [AddCommGroup M] [Module (pathAlgebra k Q ⧸ I) M]
    (e : (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
      Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I] M) :
    ¬ hu.binomialSocleIdeal ≤ Module.annihilator (pathAlgebra k Q ⧸ I) M := by
  obtain ⟨j, l, a, b, p, q, hab, c, hc⟩ := Ideal.isBinomialVertex_iff.mp hb
  have hpq := ArrowTail.isBinomialPair hab hc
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
it is isomorphic to the vertex projective `A eᵢ` at some binomial vertex `i`. -/
theorem exists_isBinomialVertex_iff (M : Type z) [AddCommGroup M] [Module (pathAlgebra k Q ⧸ I) M] :
    (IsIndecomposableModule (pathAlgebra k Q ⧸ I) M ∧
      Module.Projective (pathAlgebra k Q ⧸ I) M ∧
      Module.Injective (pathAlgebra k Q ⧸ I) M ∧
      ¬ Std.Total (α := Submodule (pathAlgebra k Q ⧸ I) M) (· ≤ ·)) ↔
      ∃ i : Q, I.IsBinomialVertex i ∧
        Nonempty ((Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
          Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I] M) := by
  let A := pathAlgebra k Q ⧸ I
  have : ∀ s t : Q, Finite (s ⟶ t) := h.hasTwoBranches.finite_hom
  have : FiniteDimensional k A := h.isAdmissibleIdeal.finiteDimensional_quotient
  have : IsArtinianRing A := isArtinian_of_tower k (inferInstance : IsArtinian k A)
  let := Fintype.ofFinite Q
  constructor
  · rintro ⟨hM, hP, hInj, hnu⟩
    have := hP
    have he := (completeOrthogonalIdempotents_vertexIdempotent k Q).map (Ideal.Quotient.mk I)
    have hprim (i : Q) : IsPrimitiveIdempotent (Ideal.Quotient.mk I (vertexIdempotent k i)) := by
      have := h.isAdmissibleIdeal.isLocalRing_end_span_vertexIdempotent i
      exact isPrimitiveIdempotent_of_isIndecomposableModule (he.idem i)
        isIndecomposableModule_of_isLocalRing_end
    obtain ⟨i, ⟨e⟩⟩ := he.exists_nonempty_linearEquiv_span_singleton hprim M hM
    let e' : M ≃ₗ[pathAlgebra k Q ⧸ I]
        (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
          Ideal (pathAlgebra k Q ⧸ I)) := e
    have := hM.nontrivial
    have : Small.{z} k := small_of_nontrivial_module k (A := A) M
    have : Small.{z} A := Module.Finite.small k A
    have hinj := ((Module.Baer.of_injective hInj).of_equiv e').injective
    refine ⟨i, (h.isBinomialVertex_iff_not_total_and_injective i).mpr ⟨fun htot ↦ ?_, hinj⟩,
      ⟨e'.symm⟩⟩
    have := htot
    exact hnu (e'.toLinearMap.submodule_le_total_of_injective e'.injective)
  · rintro ⟨i, hb, ⟨e⟩⟩
    have hei := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i) (Ideal.Quotient.mk I)
    have := hei.projective_span_singleton
    have := h.isAdmissibleIdeal.isLocalRing_end_span_vertexIdempotent i
    obtain ⟨hnu, hinj⟩ := (h.isBinomialVertex_iff_not_total_and_injective i).mp hb
    refine ⟨isIndecomposableModule_of_isLocalRing_end.of_linearEquiv e,
      Module.Projective.of_equiv e, ((Module.Baer.of_injective hinj).of_equiv e).injective, ?_⟩
    intro htot; have := htot
    exact hnu (e.toLinearMap.submodule_le_total_of_injective e.injective)

/-- Any indecomposable module not isomorphic to a binomial vertex projective is annihilated by
the binomial socle ideal. -/
theorem binomialSocleIdeal_le_annihilator_of_not_binomial {M : Type z} [AddCommGroup M]
    [Module (pathAlgebra k Q ⧸ I) M] (hM : IsIndecomposableModule (pathAlgebra k Q ⧸ I) M)
    (hne : ∀ i : Q, I.IsBinomialVertex i →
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
      ∃ i : Q, I.IsBinomialVertex i ∧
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
theorem binomial_or_le_annihilator_of_isIndecomposableModule {M : Type z} [AddCommGroup M]
    [Module (pathAlgebra k Q ⧸ I) M] (hM : IsIndecomposableModule (pathAlgebra k Q ⧸ I) M) :
    (∃ i : Q, I.IsBinomialVertex i ∧
      Nonempty ((Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
        Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I] M)) ∨
      h.hasUniqueContinuation.binomialSocleIdeal ≤ Module.annihilator (pathAlgebra k Q ⧸ I) M := by
  by_cases ha : h.hasUniqueContinuation.binomialSocleIdeal ≤ Module.annihilator _ M
  · exact Or.inr ha
  · exact Or.inl ((h.not_binomialSocleIdeal_le_annihilator_iff hM).mp ha)

/-- **Module dichotomy for the binomial-socle reduction.** Every indecomposable left `A`-module
is either a nonuniserial projective-injective module or is annihilated by the binomial socle
ideal. -/
theorem projective_injective_or_le_annihilator_of_isIndecomposableModule {M : Type z}
    [AddCommGroup M] [Module (pathAlgebra k Q ⧸ I) M]
    (hM : IsIndecomposableModule (pathAlgebra k Q ⧸ I) M) :
    (Module.Projective (pathAlgebra k Q ⧸ I) M ∧
      Module.Injective (pathAlgebra k Q ⧸ I) M ∧
      ¬ Std.Total (α := Submodule (pathAlgebra k Q ⧸ I) M) (· ≤ ·)) ∨
      h.hasUniqueContinuation.binomialSocleIdeal ≤ Module.annihilator (pathAlgebra k Q ⧸ I) M := by
  rcases h.binomial_or_le_annihilator_of_isIndecomposableModule hM with hbin | hann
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
    Module.isTorsionBySet_iff_subset_annihilator, SetLike.coe_subset_coe]

/-- Inflation from the string quotient preserves and reflects indecomposability. -/
theorem indecomposable_restrictScalars_factor_stringIdeal_iff
    (M : ModuleCat.{z} (pathAlgebra k Q ⧸ stringIdeal I)) :
    Indecomposable
        ((ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).obj M) ↔
      Indecomposable M := by
  have : (ModuleCat.restrictScalars.{z} (Ideal.Quotient.factor h.le_stringIdeal)).Full :=
    h.full_restrictScalars_factor_stringIdeal
  exact (ModuleCat.restrictScalars.{z}
    (Ideal.Quotient.factor h.le_stringIdeal)).indecomposable_obj_iff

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
private noncomputable def binomialObject (i : {i : Q // I.IsBinomialVertex i}) :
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
    {i : Q // I.IsBinomialVertex i} ⊕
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
  refine Function.Injective.sumElim (fun i j hij ↦ ?_) (fun x y hxy ↦ ?_) fun i x hix ↦ ?_
  · obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mp hij
    exact Subtype.ext ((nonempty_linearEquiv_span_vertexIdempotent_iff
      h.isAdmissibleIdeal.le_arrowIdeal i.val j.val).mp ⟨e.toLinearEquiv⟩)
  · rw [← toSkeleton_fromSkeleton_obj x, ← toSkeleton_fromSkeleton_obj y] at hxy ⊢
    simp only [ObjectProperty.skeletonLift_toSkeleton] at hxy
    obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mp hxy
    obtain ⟨e'⟩ := (h.nonempty_iso_restrictScalars_factor_stringIdeal_iff _ _).mp ⟨e⟩
    exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mpr ⟨e'⟩
  · -- The binomial socle ideal annihilates inflated modules but no binomial vertex projective.
    rw [← toSkeleton_fromSkeleton_obj x] at hix
    simp only [ObjectProperty.skeletonLift_toSkeleton] at hix
    obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mp hix
    have hann := (h.essImage_restrictScalars_factor_stringIdeal
      (h.inflateFiniteIndecomposable ((fromSkeleton _).obj x)).obj).mp
      ⟨((fromSkeleton _).obj x).obj, ⟨Iso.refl _⟩⟩
    exact h.hasUniqueContinuation.not_binomialSocleIdeal_le_annihilator_of_isBinomialVertex
      i.property e.toLinearEquiv hann

private theorem skeletonFiniteIndecomposableFun_surjective :
    Function.Surjective h.skeletonFiniteIndecomposableFun := by
  intro y
  let M := (fromSkeleton _).obj y
  have := M.property.1
  have hMind : IsIndecomposableModule (pathAlgebra k Q ⧸ I) M.obj :=
    (indecomposable_iff_isIndecomposableModule M.obj).mp M.property.2
  rcases h.binomial_or_le_annihilator_of_isIndecomposableModule hMind with ⟨i, hb, ⟨e⟩⟩ | hann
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

private theorem skeletonFiniteIndecomposableFun_bijective :
    Function.Bijective h.skeletonFiniteIndecomposableFun :=
  ⟨h.skeletonFiniteIndecomposableFun_injective, h.skeletonFiniteIndecomposableFun_surjective⟩

/-- The finite indecomposable `A`-modules partition into the binomial vertex projectives and
the inflated finite indecomposable modules over the string quotient `kQ ⧸ stringIdeal I`. -/
noncomputable def skeletonFiniteIndecomposableEquiv :
    {i : Q // I.IsBinomialVertex i} ⊕
        Skeleton (ObjectProperty.FullSubcategory
          fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ stringIdeal I) ↦
            Module.Finite (pathAlgebra k Q ⧸ stringIdeal I) M ∧ Indecomposable M) ≃
      Skeleton (ObjectProperty.FullSubcategory
        fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I) ↦
          Module.Finite (pathAlgebra k Q ⧸ I) M ∧ Indecomposable M) :=
  Equiv.ofBijective _ h.skeletonFiniteIndecomposableFun_bijective

/-- The left summand of `skeletonFiniteIndecomposableEquiv` sends a binomial vertex `i` to
the isomorphism class of the vertex projective `A eᵢ`. -/
@[simp]
theorem skeletonFiniteIndecomposableEquiv_inl_eq_toSkeleton_iff
    (i : {i : Q // I.IsBinomialVertex i})
    (M : ObjectProperty.FullSubcategory
      fun M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I) ↦
        Module.Finite (pathAlgebra k Q ⧸ I) M ∧ Indecomposable M) :
    h.skeletonFiniteIndecomposableEquiv (Sum.inl i) = toSkeleton M ↔
      Nonempty ((Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i.val)} :
        Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I] M.obj) := by
  rw [skeletonFiniteIndecomposableEquiv, Equiv.ofBijective_apply, skeletonFiniteIndecomposableFun,
    Sum.elim_inl, ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨e.toModuleIso⟩⟩

/-- The right summand of `skeletonFiniteIndecomposableEquiv` sends the class of a finite
indecomposable module `M` over the string quotient to the isomorphism class of its inflation
to `A`. -/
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
  rw [skeletonFiniteIndecomposableEquiv, Equiv.ofBijective_apply, skeletonFiniteIndecomposableFun,
    Sum.elim_inr, ObjectProperty.skeletonLift_toSkeleton]
  exact ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _

/-- A special biserial bound quiver algebra is representation-finite if and only if its
string quotient is representation-finite. -/
theorem isRepresentationFinite_iff_stringQuotient :
    IsRepresentationFinite.{z} (pathAlgebra k Q ⧸ I) ↔
      IsRepresentationFinite.{z} (pathAlgebra k Q ⧸ stringIdeal I) := by
  by_cases hk : Small.{z} k
  swap
  · exact iff_of_true (isRepresentationFinite_of_not_small _ hk)
      (isRepresentationFinite_of_not_small _ hk)
  have : ∀ s t : Q, Finite (s ⟶ t) := h.hasTwoBranches.finite_hom
  have : FiniteDimensional k (pathAlgebra k Q ⧸ I) := h.isAdmissibleIdeal.finiteDimensional_quotient
  have : Small.{z} (pathAlgebra k Q ⧸ I) := Module.Finite.small k _
  have : Small.{z} (pathAlgebra k Q ⧸ stringIdeal I) :=
    small_of_surjective (Ideal.Quotient.factor_surjective h.le_stringIdeal)
  rw [isRepresentationFinite_iff, isRepresentationFinite_iff,
    (skeletonFiniteIndecomposableEquivSkeletonFiniteIndecomposable.{z, max u v w}
      (pathAlgebra k Q ⧸ I)).finite_iff,
    (skeletonFiniteIndecomposableEquivSkeletonFiniteIndecomposable.{z, max u v w}
      (pathAlgebra k Q ⧸ stringIdeal I)).finite_iff,
    ← h.skeletonFiniteIndecomposableEquiv.finite_iff]
  exact ⟨fun hfin ↦ let _ := hfin
      Finite.of_injective (Sum.inr (α := {i : Q // I.IsBinomialVertex i})) Sum.inr_injective,
    fun hfin ↦ let _ := hfin; inferInstance⟩

end Skeleton

end IsSpecialBiserialPresentation

end TauCeti.PathAlgebra
