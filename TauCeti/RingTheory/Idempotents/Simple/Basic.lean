/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
public import TauCeti.RingTheory.Idempotents.Projective
public import TauCeti.Algebra.Module.Projective.Top
import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers

/-!
# Primitive idempotents and simple heads

In a left Artinian ring `R`, an idempotent `e` is primitive exactly when the head of its left
ideal `Re` is simple. The head is the quotient `Re / J Re`, where `J` is the Jacobson radical.
Every surjection from `Re` onto a nonzero module is then a projective cover. If the target is
semisimple, it is necessarily simple. Given a complete primitive orthogonal family, these ideals
supply projective covers of every simple module. Every indecomposable projective module is
isomorphic to one of these ideals.

More generally, over any ring with a complete orthogonal family of idempotents with local
corners, the corresponding left ideals represent exactly the finitely generated indecomposable
projectives. They may repeat up to isomorphism. The proof compares their covers of the simple
modules with the labelled covers of `TauCeti.LabelledCovers`.

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Vol. 1, §I.4.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., §§23–24.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] {e : R}

/-- If the head of the left ideal of an idempotent is simple, the idempotent is primitive.
This implication does not need an Artinian hypothesis. -/
theorem isPrimitiveIdempotent_of_isSimpleModule_quotient_jacobson_smul_top
    (he : IsIdempotentElem e)
    [IsSimpleModule R ((Ideal.span {e} : Ideal R) ⧸
      Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e} : Ideal R)))] :
    IsPrimitiveIdempotent e := by
  have := he.projective_span_singleton
  have : Module.Finite R (Ideal.span {e} : Ideal R) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton e)
  have hcov := isProjectiveCover_mkQ_iff_le_jacobson.mpr
    (Ring.jacobson_smul_top_le R (Ideal.span {e} : Ideal R))
  exact isPrimitiveIdempotent_of_isIndecomposableModule he hcov.isIndecomposableModule

variable [IsArtinianRing R]

/-- The head `Re / J Re` of the left ideal of a primitive idempotent in a left Artinian ring
is simple. -/
theorem IsPrimitiveIdempotent.isSimpleModule_quotient_jacobson_smul_top
    (he : IsPrimitiveIdempotent e) :
    IsSimpleModule R ((Ideal.span {e} : Ideal R) ⧸
      Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e} : Ideal R))) := by
  have := he.isIdempotentElem.projective_span_singleton
  exact he.isIndecomposableModule.isSimpleModule_quotient_jacobson_smul_top
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)

/-- Every surjection from the left ideal of a primitive idempotent onto a nonzero module is a
projective cover. -/
theorem IsPrimitiveIdempotent.isProjectiveCover_of_surjective
    (he : IsPrimitiveIdempotent e) {S : Type*} [AddCommGroup S] [Module R S]
    [Nontrivial S] {f : (Ideal.span {e} : Ideal R) →ₗ[R] S}
    (hf : Function.Surjective f) : IsProjectiveCover f := by
  have := he.isIdempotentElem.projective_span_singleton
  have := he.isSimpleModule_quotient_jacobson_smul_top
  exact isProjectiveCover_of_isSimpleModule_quotient_jacobson_smul_top hf

/-- Every nonzero semisimple quotient of the left ideal of a primitive idempotent in a left
Artinian ring is simple. -/
theorem IsPrimitiveIdempotent.isSimpleModule_of_surjective
    (he : IsPrimitiveIdempotent e) {S : Type*} [AddCommGroup S] [Module R S]
    [IsSemisimpleModule R S] [Nontrivial S] {f : (Ideal.span {e} : Ideal R) →ₗ[R] S}
    (hf : Function.Surjective f) : IsSimpleModule R S := by
  have := he.isIdempotentElem.projective_span_singleton
  exact he.isIndecomposableModule.isSimpleModule_of_surjective S f hf

end TauCeti

namespace CompleteOrthogonalIdempotents

open TauCeti

universe u

variable {R : Type u} [Ring R] {ι : Type*} [Fintype ι] {e : ι → R}

/-- For a complete orthogonal family with local corners, the left ideals `Reᵢ` represent
exactly the finitely generated indecomposable projectives, possibly with repetitions. -/
theorem exists_nonempty_linearEquiv_span_singleton_iff (he : CompleteOrthogonalIdempotents e)
    (hloc : ∀ i, IsLocalRing (he.idem i).Corner) (P : Type*) [AddCommMonoid P] [Module R P] :
    (∃ i, Nonempty (P ≃ₗ[R] (Ideal.span {e i} : Ideal R))) ↔
      Module.Finite R P ∧ Module.Projective R P ∧ IsIndecomposableModule R P := by
  let := Module.addCommMonoidToAddCommGroup R (M := P)
  constructor
  · rintro ⟨i, ⟨a⟩⟩
    have := hloc i
    have := (he.idem i).isLocalRing_end_of_isLocalRing_corner
    have := (he.idem i).projective_span_singleton
    exact ⟨Module.Finite.equiv a.symm, Module.Projective.of_equiv a.symm,
      isIndecomposableModule_of_isLocalRing_end.of_linearEquiv a.symm⟩
  · rintro ⟨hfin, hproj, hP⟩
    have := IsSemiperfectRing.of_isLocalRing_corner he hloc
    obtain ⟨n, ⟨D⟩⟩ := LabelledCovers.exists_fin.{u, u} R
    -- Finite generation lets us compare P to the labelled covers in the universe of R.
    have := Module.Finite.small.{u} R P
    let b := Shrink.linearEquiv.{u} R P
    obtain ⟨j, ⟨g⟩, -⟩ :=
      (D.existsUnique_nonempty_iso_projective_iff (ModuleCat.of R (Shrink.{u} P))).mpr
        ⟨inferInstance, inferInstance, hP.of_linearEquiv b.symm⟩
    obtain ⟨i, f, hf⟩ := he.exists_isProjectiveCover_of_isLocalRing_corner hloc (D.L j)
    obtain ⟨a, -⟩ := (D.cover j).exists_linearEquiv hf
    exact ⟨i, ⟨b.symm.trans (g.toLinearEquiv.trans a)⟩⟩

variable [IsArtinianRing R]

/-- A complete family of primitive orthogonal idempotents supplies projective covers of
every simple module by its principal left ideals. -/
theorem exists_isProjectiveCover_of_isSimpleModule (he : CompleteOrthogonalIdempotents e)
    (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (S : Type*) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ (i : ι) (f : (Ideal.span {e i} : Ideal R) →ₗ[R] S), TauCeti.IsProjectiveCover f := by
  have := IsSimpleModule.nontrivial R S
  obtain ⟨i, f, hf⟩ := he.exists_surjective_of_isSimpleModule S
  exact ⟨i, f, (hprim i).isProjectiveCover_of_surjective hf⟩

/-- Over a left Artinian ring the ideals of a complete primitive orthogonal family exhaust
the indecomposable projectives. Finite generation follows from the simple head. -/
theorem exists_nonempty_linearEquiv_span_singleton (he : CompleteOrthogonalIdempotents e)
    (hprim : ∀ i, IsPrimitiveIdempotent (e i)) (P : Type*) [AddCommMonoid P] [Module R P]
    [Module.Projective R P] (hP : IsIndecomposableModule R P) :
    ∃ i, Nonempty (P ≃ₗ[R] (Ideal.span {e i} : Ideal R)) := by
  let := Module.addCommMonoidToAddCommGroup R (M := P)
  have := isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp hP
  have := (isProjectiveCover_mkQ_smul_top_of_isNilpotent
    (P := P) (IsSemiprimaryRing.isNilpotent (R := R))).finite
  exact (he.exists_nonempty_linearEquiv_span_singleton_iff
    (fun i ↦ (hprim i).isLocalRing_corner) P).mpr ⟨inferInstance, inferInstance, hP⟩

end CompleteOrthogonalIdempotents
