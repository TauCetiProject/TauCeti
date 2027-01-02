/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.Matrix
public import TauCeti.RingTheory.Idempotents.Corner.Inclusion
public import TauCeti.RingTheory.Morita.ModCat
import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Morita invariance of Hochschild and cyclic homology

Let `A` and `B` be algebras over a commutative ring `R`. This file proves that if `A` and `B` are
Morita equivalent, then there is a morphism of precyclic modules between their cyclic bar
constructions which induces a quasi-isomorphism of mixed cones. So Hochschild, cyclic, negative
cyclic and periodic cyclic homology agree.

The main tool concerns two homomorphisms `f` and `g` of nonunital algebras from `A` to matrix
algebras over `B`, of possibly different sizes, with `f a = u (g a) v` for rectangular matrices `u`
and `v` such that `g a (v u) g b = g (a b)`. After taking generalized traces to `B`, they induce the
same morphism in the derived category of mixed complexes. For instance, conjugation by a unit of `B`
induces the identity there. Indeed `f` and `g` are the two diagonal corners of one homomorphism from
the `2 × 2` matrices over `A`, and the two corner embeddings of `A` in these matrices agree in the
derived category, as both are inverse to the generalized trace.

If `e` is a full idempotent of `A`, that is `1 = ∑ xᵢ e yᵢ`, then `a ↦ (e yᵢ a xⱼ e)ᵢⱼ` is a
homomorphism from `A` to matrices over the corner `eAe`. By the main tool, it induces an inverse of
the inclusion of `eAe` in `A`. Every algebra Morita equivalent to `A` is such a corner of a matrix
algebra over `A`, and matrix algebras are covered by `TauCeti.precyclicBarMatrixTrace`.

For plain tensor powers over `R`, as here, no flatness of `A` and `B` over `R` is needed.

## Main results

* `TauCeti.Q_map_mixedConeMap_precyclicBarMatrixTrace_eq`: homomorphisms to matrix algebras which
  are conjugate in the above sense agree in the derived category of mixed complexes.
* `TauCeti.Q_map_mixedConeMap_precyclicBarMap_eq`: the same for homomorphisms to `B`.
* `TauCeti.Q_map_mixedConeMap_precyclicBarMatrixTrace_eq_id`: the homomorphism `a ↦ (uᵢ a vⱼ)ᵢⱼ` to
  matrices over `A`, with `∑ vᵢ uᵢ = 1`, gives the identity.
* `TauCeti.quasiIso_mixedConeMap_precyclicBarMap_cornerSubtype`: **the inclusion of the corner of a
  full idempotent** induces a quasi-isomorphism of mixed cones.
* `IsMoritaEquivalent.exists_quasiIso_mixedConeMap`: **Morita invariance** of the mixed cone.
* `IsMoritaEquivalent.nonempty_cyclic_homology_iso`,
  `IsMoritaEquivalent.nonempty_negativeCyclic_homology_iso`,
  `IsMoritaEquivalent.nonempty_periodicCyclic_homology_iso`: Morita invariance of cyclic, negative
  cyclic and periodic cyclic homology, and `IsMoritaEquivalent.nonempty_mixedCone_homology_iso` of
  Hochschild homology.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.2, 2.2.
* R. McCarthy, *Morita equivalence and cyclic homology*, C. R. Acad. Sci. Paris Sér. I Math. 307
  (1988), 211–215.
* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), §2.
-/

public section

open CategoryTheory

namespace TauCeti

universe w v u

section Conjugation

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]
  {B : Type v} [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The homomorphism from `2 × 2` matrices over `A` whose diagonal corners are `a ↦ u (g a) v` and
`g`. -/
private def linkingHom (g : A →ₙₐ[R] Matrix κ κ B) (u : Matrix ι κ B) (v : Matrix κ ι B)
    (h : ∀ a b, g a * (v * u) * g b = g (a * b)) :
    Matrix (Fin 2) (Fin 2) A →ₙₐ[R] Matrix (ι ⊕ κ) (ι ⊕ κ) B where
  toFun x := .fromBlocks (u * g (x 0 0) * v) (u * g (x 0 1)) (g (x 1 0) * v) (g (x 1 1))
  map_smul' r x := by simp [Matrix.fromBlocks_smul]
  map_zero' := by simp
  map_add' x y := by simp [Matrix.fromBlocks_add, Matrix.mul_add, Matrix.add_mul]
  map_mul' x y := by
    have h' (a b : A) : g a * (v * (u * g b)) = g a * g b := by
      rw [← map_mul, ← h]
      simp only [Matrix.mul_assoc]
    have h'' (a b : A) : g a * (v * (u * (g b * v))) = g a * (g b * v) := by
      rw [← Matrix.mul_assoc u, ← Matrix.mul_assoc v, ← Matrix.mul_assoc, h', Matrix.mul_assoc]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul,
      Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, h', h'']

variable [(MixedComplex.quasiIso (ModuleCat.{max u v} R)).HasLocalization.{w}]

/-- In the derived category of mixed complexes, all corner embeddings `a ↦ E_{rr} a` of an algebra
in a matrix algebra agree. -/
lemma Q_map_mixedConeMap_precyclicBarMap_single_eq [DecidableEq ι] (r s : ι) :
    (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).map
        (PrecyclicObject.mixedConeMap
          (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r))) =
      (MixedComplex.DerivedCategory.Q.{w} _).map (PrecyclicObject.mixedConeMap
        (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) s))) := by
  have : Nonempty ι := ⟨r⟩
  rw [← precyclicBarMatrixMixedConeIso_inv, ← precyclicBarMatrixMixedConeIso_inv]

/-- **Conjugate homomorphisms to matrix algebras have the same generalized trace.** Let `f` and `g`
be homomorphisms of nonunital algebras from a unital algebra `A` to matrix algebras over `B` of
possibly different sizes. Suppose that `f a = u (g a) v` for rectangular matrices `u` and `v` with
`g a (v u) g b = g (a b)`. Then `f` and `g`, followed by the generalized traces to `B`, are equal in
the derived category of mixed complexes. -/
theorem Q_map_mixedConeMap_precyclicBarMatrixTrace_eq (f : A →ₙₐ[R] Matrix ι ι B)
    (g : A →ₙₐ[R] Matrix κ κ B) (u : Matrix ι κ B) (v : Matrix κ ι B)
    (hf : ∀ a, f a = u * g a * v) (h : ∀ a b, g a * (v * u) * g b = g (a * b)) :
    (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).map
        (PrecyclicObject.mixedConeMap (precyclicBarMap f ≫ precyclicBarMatrixTrace R B ι)) =
      (MixedComplex.DerivedCategory.Q.{w} _).map
        (PrecyclicObject.mixedConeMap (precyclicBarMap g ≫ precyclicBarMatrixTrace R B κ)) := by
  have hf' : precyclicBarMap ((linkingHom g u v h).comp (Matrix.singleNonUnitalAlgHom R 0)) ≫
      precyclicBarMatrixTrace R B (ι ⊕ κ) = precyclicBarMap f ≫ precyclicBarMatrixTrace R B ι :=
    precyclicBarMap_comp_precyclicBarMatrixTrace_eq_of_injective _ _ Sum.inl_injective
      (fun a i j ↦ by simp [linkingHom, hf]) fun a p hp q ↦ by
        obtain p | p := p
        · exact (hp ⟨p, rfl⟩).elim
        · obtain q | q := q <;> simp [linkingHom]
  have hg' : precyclicBarMap ((linkingHom g u v h).comp (Matrix.singleNonUnitalAlgHom R 1)) ≫
      precyclicBarMatrixTrace R B (ι ⊕ κ) = precyclicBarMap g ≫ precyclicBarMatrixTrace R B κ :=
    precyclicBarMap_comp_precyclicBarMatrixTrace_eq_of_injective _ _ Sum.inr_injective
      (fun a i j ↦ by simp [linkingHom]) fun a p hp q ↦ by
        obtain p | p := p
        · obtain q | q := q <;> simp [linkingHom]
        · exact (hp ⟨p, rfl⟩).elim
  rw [← hf', ← hg', precyclicBarMap_comp, precyclicBarMap_comp]
  simp only [Category.assoc, PrecyclicObject.mixedConeMap_comp, Functor.map_comp,
    Q_map_mixedConeMap_precyclicBarMap_single_eq (0 : Fin 2) 1]

/-- Let `f` be a homomorphism of nonunital algebras from `A` to matrices over `A`, of the form
`f a = (uᵢ a vⱼ)ᵢⱼ` with `∑ vᵢ uᵢ = 1`. Then `f`, followed by the generalized trace, is the identity
in the derived category of mixed complexes. -/
theorem Q_map_mixedConeMap_precyclicBarMatrixTrace_eq_id (f : A →ₙₐ[R] Matrix ι ι A) (u v : ι → A)
    (hf : ∀ a i j, f a i j = u i * a * v j) (h : ∑ i, v i * u i = 1) :
    (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).map
        (PrecyclicObject.mixedConeMap (precyclicBarMap f ≫ precyclicBarMatrixTrace R A ι)) =
      𝟙 _ := by
  rw [Q_map_mixedConeMap_precyclicBarMatrixTrace_eq f (Matrix.singleNonUnitalAlgHom R ())
      (.of fun i _ ↦ u i) (.of fun _ j ↦ v j) (fun a ↦ by ext; simp [Matrix.mul_apply, hf])
      fun a b ↦ by
        have hvu : (.of fun _ j ↦ v j : Matrix Unit ι A) * (.of fun i _ ↦ u i : Matrix ι Unit A) =
            1 := by
          ext
          simpa [Matrix.mul_apply] using h
        rw [hvu, Matrix.mul_one, map_mul],
    precyclicBarMap_single_comp_precyclicBarMatrixTrace, PrecyclicObject.mixedConeMap_id,
    CategoryTheory.Functor.map_id]

/-- **Conjugate homomorphisms agree in the derived category of mixed complexes.** Here `f` and `g`
are homomorphisms of nonunital algebras from a unital algebra `A` to `B`, and `f a = u (g a) v` for
elements `u` and `v` of `B` with `g a (v u) g b = g (a b)`. -/
theorem Q_map_mixedConeMap_precyclicBarMap_eq (f g : A →ₙₐ[R] B) (u v : B)
    (hf : ∀ a, f a = u * g a * v) (h : ∀ a b, g a * (v * u) * g b = g (a * b)) :
    (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).map
        (PrecyclicObject.mixedConeMap (precyclicBarMap f)) =
      (MixedComplex.DerivedCategory.Q.{w} _).map
        (PrecyclicObject.mixedConeMap (precyclicBarMap g)) := by
  have key := Q_map_mixedConeMap_precyclicBarMatrixTrace_eq.{w}
    ((Matrix.singleNonUnitalAlgHom R ()).comp f) ((Matrix.singleNonUnitalAlgHom R ()).comp g)
    (.single () () u) (.single () () v) (fun a ↦ by simp [hf]) fun a b ↦ by simp [← h]
  simpa only [precyclicBarMap_comp, Category.assoc,
    precyclicBarMap_single_comp_precyclicBarMatrixTrace, Category.comp_id] using key

end Conjugation

section Corner

variable (R : Type u) [CommRing R] {A : Type v} [Ring A] [Algebra R A] {e : A}
  (he : IsIdempotentElem e)

/-- **The corner of a full idempotent has the same mixed cone.** If `e` generates `A` as a two-sided
ideal, the inclusion of the corner `eAe` in `A` induces a quasi-isomorphism of mixed cones, although
it does not preserve units in general. -/
theorem quasiIso_mixedConeMap_precyclicBarMap_cornerSubtype
    (hfull : TwoSidedIdeal.span {e} = ⊤) :
    MixedComplex.quasiIso (ModuleCat.{max u v} R)
      (PrecyclicObject.mixedConeMap (precyclicBarMap (he.cornerSubtype R))) := by
  have := MorphismProperty.HasLocalization.standard (MixedComplex.quasiIso (ModuleCat.{max u v} R))
  obtain ⟨n, x, y, h⟩ := TwoSidedIdeal.mem_span_singleton_iff_exists_sum.1
    (hfull ▸ TwoSidedIdeal.mem_top A : (1 : A) ∈ _)
  let ρ := precyclicBarMap (he.fullCornerMatrixHom R h) ≫ precyclicBarMatrixTrace R he.Corner _
  rw [← MixedComplex.DerivedCategory.isIso_Q_map_iff]
  refine ⟨(MixedComplex.DerivedCategory.Q _).map (PrecyclicObject.mixedConeMap ρ), ?_, ?_⟩
  · rw [← Functor.map_comp, ← PrecyclicObject.mixedConeMap_comp, ← precyclicBarMap_comp_assoc]
    refine Q_map_mixedConeMap_precyclicBarMatrixTrace_eq_id _ (fun i ↦ he.compress (y i))
      (fun i ↦ he.compress (x i)) (fun a i j ↦ ?_) (he.sum_compress_mul_compress h)
    rw [NonUnitalAlgHom.comp_apply, he.cornerSubtype_apply R,
      he.fullCornerMatrixHom_val_apply_apply]
  · rw [← Functor.map_comp, ← PrecyclicObject.mixedConeMap_comp, Category.assoc,
      ← precyclicBarMap_mapMatrix_comp_precyclicBarMatrixTrace, ← precyclicBarMap_comp_assoc]
    refine Q_map_mixedConeMap_precyclicBarMatrixTrace_eq_id _ (fun i ↦ e * y i) (fun i ↦ x i * e)
      (fun a i j ↦ ?_) ?_
    · rw [NonUnitalAlgHom.comp_apply, NonUnitalAlgHom.mapMatrix_apply, Matrix.map_apply,
        he.cornerSubtype_apply R, he.val_fullCornerMatrixHom_apply_apply]
    · simpa only [mul_assoc, he.mul_self_mul] using h

end Corner

end TauCeti

namespace IsMoritaEquivalent

open TauCeti

variable {R : Type u} [CommRing R] {A B : Type v} [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- **Morita invariance of the mixed cone.** If the algebras `A` and `B` are Morita equivalent,
there is a morphism from the precyclic bar construction of `A` to that of `B` which induces a
quasi-isomorphism of mixed cones. The proof takes an isomorphism of `A` with a full corner of a
matrix algebra over `B`, followed by the inclusion of the corner and the generalized trace. -/
theorem exists_quasiIso_mixedConeMap (h : IsMoritaEquivalent R A B) :
    ∃ f : precyclicBar R A ⟶ precyclicBar R B,
      MixedComplex.quasiIso (ModuleCat.{max u v} R) (PrecyclicObject.mixedConeMap f) := by
  obtain ⟨n, hn, e, he, hfull, ⟨φ⟩⟩ := (h.symm R).exists_matrix_corner
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcomp {C D : Type v} [Ring C] [Algebra R C] [Ring D] [Algebra R D] (ψ : C ≃ₐ[R] D) :
      PrecyclicObject.mixedConeMap (precyclicBarMap ψ.toNonUnitalAlgHom) ≫
        PrecyclicObject.mixedConeMap (precyclicBarMap ψ.symm.toNonUnitalAlgHom) = 𝟙 _ := by
    have hψ : (ψ.symm.toNonUnitalAlgHom).comp ψ.toNonUnitalAlgHom = NonUnitalAlgHom.id R C :=
      NonUnitalAlgHom.ext fun x ↦ by simp
    rw [← PrecyclicObject.mixedConeMap_comp, ← precyclicBarMap_comp, hψ, precyclicBarMap_id,
      PrecyclicObject.mixedConeMap_id]
  have hφ : IsIso (PrecyclicObject.mixedConeMap (precyclicBarMap φ.toNonUnitalAlgHom)) :=
    ⟨PrecyclicObject.mixedConeMap (precyclicBarMap φ.symm.toNonUnitalAlgHom), hcomp φ,
      by simpa only [AlgEquiv.symm_symm] using hcomp φ.symm⟩
  have hφ' : MixedComplex.quasiIso (ModuleCat.{max u v} R)
      (PrecyclicObject.mixedConeMap (precyclicBarMap φ.toNonUnitalAlgHom)) := by
    have := MorphismProperty.HasLocalization.standard (MixedComplex.quasiIso (ModuleCat R))
    rw [← MixedComplex.DerivedCategory.isIso_Q_map_iff]
    infer_instance
  refine ⟨precyclicBarMap φ.toNonUnitalAlgHom ≫ precyclicBarMap (he.cornerSubtype R) ≫
    precyclicBarMatrixTrace R B (Fin n), ?_⟩
  rw [PrecyclicObject.mixedConeMap_comp, PrecyclicObject.mixedConeMap_comp]
  exact (MixedComplex.quasiIso _).comp_mem _ _ hφ'
    ((MixedComplex.quasiIso _).comp_mem _ _
      (quasiIso_mixedConeMap_precyclicBarMap_cornerSubtype R he hfull)
      (quasiIso_mixedConeMap_precyclicBarMatrixTrace R B (Fin n)))

/-- **Morita invariance of Hochschild homology**, as the `b`-homology of the mixed cone. -/
theorem nonempty_mixedCone_homology_iso (h : IsMoritaEquivalent R A B) (n : ℤ) :
    Nonempty ((precyclicBar R A).mixedCone.complex.homology n ≅
      (precyclicBar R B).mixedCone.complex.homology n) := by
  obtain ⟨f, hf⟩ := h.exists_quasiIso_mixedConeMap
  have := (MixedComplex.mem_quasiIso_iff _).1 hf
  exact ⟨isoOfQuasiIsoAt (PrecyclicObject.mixedConeMap f).hom n⟩

/-- **Morita invariance of cyclic homology.** -/
theorem nonempty_cyclic_homology_iso (h : IsMoritaEquivalent R A B) (n : ℤ) :
    Nonempty ((precyclicBar R A).mixedCone.cyclic.homology n ≅
      (precyclicBar R B).mixedCone.cyclic.homology n) := by
  obtain ⟨f, hf⟩ := h.exists_quasiIso_mixedConeMap
  have := MixedComplex.quasiIso_cyclicMap hf
  exact ⟨isoOfQuasiIsoAt (MixedComplex.cyclicMap (PrecyclicObject.mixedConeMap f)) n⟩

/-- **Morita invariance of negative cyclic homology.** -/
theorem nonempty_negativeCyclic_homology_iso (h : IsMoritaEquivalent R A B) (n : ℤ) :
    Nonempty ((precyclicBar R A).mixedCone.negativeCyclic.homology n ≅
      (precyclicBar R B).mixedCone.negativeCyclic.homology n) := by
  obtain ⟨f, hf⟩ := h.exists_quasiIso_mixedConeMap
  have := MixedComplex.quasiIso_negativeCyclicMap hf
  exact ⟨isoOfQuasiIsoAt (MixedComplex.negativeCyclicMap (PrecyclicObject.mixedConeMap f)) n⟩

/-- **Morita invariance of periodic cyclic homology.** -/
theorem nonempty_periodicCyclic_homology_iso (h : IsMoritaEquivalent R A B) (n : ℤ) :
    Nonempty ((precyclicBar R A).mixedCone.periodicCyclic.homology n ≅
      (precyclicBar R B).mixedCone.periodicCyclic.homology n) := by
  obtain ⟨f, hf⟩ := h.exists_quasiIso_mixedConeMap
  have := MixedComplex.quasiIso_periodicCyclicMap hf
  exact ⟨isoOfQuasiIsoAt (MixedComplex.periodicCyclicMap (PrecyclicObject.mixedConeMap f)) n⟩

end IsMoritaEquivalent
