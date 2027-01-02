/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.RepresentationFinite
public import TauCeti.RepresentationTheory.Species.RankTwo.Period
public import TauCeti.RepresentationTheory.Species.TensorComparison
public import TauCeti.RingTheory.TriangularRing.Equivalence
import TauCeti.LinearAlgebra.Dimension.LinearMap
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.RingTheory.TriangularRing.Projective
import TauCeti.CategoryTheory.Preadditive.Indecomposable.Skeleton

/-!
# The triangular ring of a species arrow

Let `M` be an `(E, D)`-bimodule over division rings, regarded as a species arrow from `D` to `E`,
and let `T = [[D, 0], [M, E]]` be its triangular ring. If `M` is finite-dimensional over `E`, a
representation `M ⊗[D] X → Y` of the arrow by finite-dimensional spaces is the same as a finitely
generated left `T`-module. So the classification of the indecomposable representations of the arrow
by rank-two certificates is a statement about the ring `T`: it is representation-finite exactly when
the opposite arrow has a certificate, and then the length of the certificate is the number of
finitely generated indecomposable modules.

## Main definitions

* `TauCeti.Species.Arrow.TriangularRing`: the triangular ring of an arrow.
* `TauCeti.Species.Arrow.triangularRingFunctor`: the functor from representations of the arrow to
  finitely generated modules over its triangular ring, which is an equivalence.
* `TauCeti.Species.Arrow.triangularRingIndecomposableEquiv`: the resulting bijection on isomorphism
  classes of indecomposables.

## Main results

* `TauCeti.Species.Arrow.finiteLeft_of_isRepresentationFinite_triangularRing`: if the triangular
  ring is representation-finite, the bimodule is finite-dimensional over the target.
* `TauCeti.Species.Arrow.isRepresentationFinite_triangularRing_iff_exists_isRankTwoCertificate_op`:
  representation-finiteness is the existence of a rank-two certificate.
* `TauCeti.Species.Arrow.IsRankTwoCertificate.card_indecomposable_triangularRing`: the number of
  indecomposables is the length of the certificate.
* `TauCeti.Species.Arrow.card_indecomposable_triangularRing_of_subsingleton`: for the zero bimodule
  there are two indecomposables.
* `TauCeti.Species.Arrow.card_indecomposable_triangularRing_regular`: the ring of lower triangular
  `2 × 2` matrices over a division ring has three indecomposables, as in type `A₂`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), §III.2, Proposition 2.2, p. 74, for the equivalence between
  triples and modules. The criterion by certificates, due to Dowbor, Ringel and Simson, is
  `TauCeti.Species.Arrow.finite_indecomposable_iff_exists_isRankTwoCertificate_op`.
-/

public section

open CategoryTheory TauCeti.BalancedTensorProduct

universe u

namespace TauCeti.Species.Arrow

attribute [local instance 100] BalancedTensorProduct.leftModule

variable (A : Arrow.{u})

/-- The triangular ring `[[D, 0], [M, E]]` of an `(E, D)`-bimodule `M`, regarded as an arrow from
`D` to `E`. -/
abbrev TriangularRing : Type u := TauCeti.TriangularRing A.right A.left A.carrier

variable {A} (h : A.FiniteLeft)

/-- The functor from representations of the arrow by finite-dimensional spaces to finitely generated
modules over its triangular ring. It sends `f : M ⊗[D] X → Y` to the module of column vectors
`TauCeti.TriangularRing.Triple f`. -/
@[expose]
noncomputable def triangularRingFunctor :
    Comma (A.tensorFunctor h) (𝟭 _) ⥤ FGModuleCat.{u} A.TriangularRing :=
  letI := A.finiteLeft_def.mp h
  (Comma.mapLeftIso (𝟭 _) (fgTensorIso h)).functor ⋙
    TriangularRing.fgModuleFunctor A.right A.left A.carrier

instance isEquivalence_triangularRingFunctor : (triangularRingFunctor h).IsEquivalence := by
  unfold triangularRingFunctor
  infer_instance

/-- The underlying module consists of column vectors for the given structure map. -/
theorem triangularRingFunctor_obj_obj (C : Comma (A.tensorFunctor h) (𝟭 _)) :
    ((triangularRingFunctor h).obj C).obj =
      ModuleCat.of A.TriangularRing (TriangularRing.Triple C.speciesStructureMap) := (rfl)

/-- The canonical identification with the concrete module of column vectors. -/
noncomputable def triangularRingFunctorObjIso (C : Comma (A.tensorFunctor h) (𝟭 _)) :
    ((triangularRingFunctor h).obj C).obj ≅
      ModuleCat.of A.TriangularRing (TriangularRing.Triple C.speciesStructureMap) :=
  CategoryTheory.Iso.refl _

section

variable {h} {C C' : Comma (A.tensorFunctor h) (𝟭 _)} (f : C ⟶ C')
  (z : TriangularRing.Triple C.speciesStructureMap)

-- Reduce the components before simplification unfolds the categorical projections.
/-- The transported map acts by the left component on the source. -/
@[simp↓]
theorem source_triangularRingFunctor_map :
    (((triangularRingFunctorObjIso h C').hom.hom
      (((triangularRingFunctor h).map f).hom.hom
        ((triangularRingFunctorObjIso h C).inv.hom z))) :
          TriangularRing.Triple C'.speciesStructureMap).source = f.left.hom.hom z.source :=
  TriangularRing.Triple.source_map ..

/-- The transported map acts by the right component on the target. -/
@[simp↓]
theorem target_triangularRingFunctor_map :
    (((triangularRingFunctorObjIso h C').hom.hom
      (((triangularRingFunctor h).map f).hom.hom
        ((triangularRingFunctorObjIso h C).inv.hom z))) :
          TriangularRing.Triple C'.speciesStructureMap).target = f.right.hom.hom z.target :=
  TriangularRing.Triple.target_map ..

end

/-- The isomorphism classes of indecomposable representations of a left-finite arrow correspond to
those of finitely generated indecomposable modules over its triangular ring. -/
noncomputable def triangularRingIndecomposableEquiv :
    A.IndecomposableClasses h ≃ Skeleton (ObjectProperty.FullSubcategory
      fun N : ModuleCat.{u} A.TriangularRing ↦ Module.Finite A.TriangularRing N ∧
        Indecomposable N) :=
  (triangularRingFunctor h).asEquivalence.indecomposableSkeletonEquiv.trans
    (FGModuleCat.indecomposableSkeletonEquiv A.TriangularRing)

/-- The bijection of isomorphism classes is induced by `triangularRingFunctor`. -/
@[simp]
theorem triangularRingIndecomposableEquiv_toSkeleton {C : Comma (A.tensorFunctor h) (𝟭 _)}
    (hC : Indecomposable C) :
    triangularRingIndecomposableEquiv h (toSkeleton ⟨C, hC⟩) =
      toSkeleton ⟨((triangularRingFunctor h).obj C).obj,
        (ModuleCat.isFG_iff _).mp ((triangularRingFunctor h).obj C).property,
        (FGModuleCat.indecomposable_obj_iff _).mpr
          ((triangularRingFunctor h).asEquivalence.indecomposable_functor_obj hC)⟩ := by
  unfold triangularRingIndecomposableEquiv
  rw [Equiv.trans_apply, Equivalence.indecomposableSkeletonEquiv_toSkeleton]
  exact FGModuleCat.indecomposableSkeletonEquiv_toSkeleton _ _

/-- The triangular ring of a left-finite arrow is representation-finite exactly when the arrow has
finitely many isomorphism classes of indecomposable representations. -/
theorem isRepresentationFinite_triangularRing_iff :
    IsRepresentationFinite.{u} A.TriangularRing ↔ Finite (A.IndecomposableClasses h) :=
  (isRepresentationFinite_iff _).trans (triangularRingIndecomposableEquiv h).finite_iff.symm

/-- A representation with `D` at the source and `Eⁿ` at the target. When `g` is surjective,
the target is a quotient of the left `E`-module `M`. -/
private noncomputable def quotientComma {n : ℕ} (g : A.carrier →ₗ[A.left] Fin n → A.left) :
    Comma (bimodLeftFunctor A.left A.right A.carrier) (𝟭 (ModuleCat.{u} A.left)) where
  left := ModuleCat.of A.right A.right
  right := ModuleCat.of A.left (Fin n → A.left)
  hom := ModuleCat.ofHom (g ∘ₗ TriangularRing.sourceProjectiveMap A.right A.left A.carrier)

/-- If the triangular ring of an arrow is representation-finite, the bimodule is finite-dimensional
over the target ring. Otherwise `M` has an `n`-dimensional quotient `V` for every `n`, and the
modules `(D, V)` are indecomposable and pairwise non-isomorphic. -/
theorem finiteLeft_of_isRepresentationFinite_triangularRing
    (hT : IsRepresentationFinite.{u} A.TriangularRing) : A.FiniteLeft := by
  rw [isRepresentationFinite_iff] at hT
  rw [finiteLeft_def]
  by_contra hM
  choose g hg using LinearMap.exists_surjective_of_not_finite hM
  let F := TriangularRing.moduleFunctor A.right A.left A.carrier
  have hD : IsIndecomposableModule A.right A.right := IsSimpleModule.isIndecomposableModule
  have hF (n : ℕ) : Module.Finite A.TriangularRing (F.obj (quotientComma (g n))) ∧
      Indecomposable (F.obj (quotientComma (g n))) :=
    ⟨inferInstanceAs (Module.Finite A.TriangularRing (TriangularRing.Triple
        (g n ∘ₗ TriangularRing.sourceProjectiveMap A.right A.left A.carrier))),
      (indecomposable_iff_isIndecomposableModule _).mpr
        (TriangularRing.Triple.isIndecomposableModule_of_surjective hD
          ((hg n).comp (TriangularRing.sourceProjectiveMap_bijective _ _ _).surjective))⟩
  refine not_injective_infinite_finite (fun n : ℕ ↦ toSkeleton (C := ObjectProperty.FullSubcategory
    fun N : ModuleCat.{u} A.TriangularRing ↦ Module.Finite A.TriangularRing N ∧ Indecomposable N)
      ⟨_, hF n⟩) fun m n hmn ↦ ?_
  rw [ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso] at hmn
  obtain ⟨e⟩ := hmn
  have e' := ((Comma.snd _ _).mapIso (F.preimageIso e)).toLinearEquiv
  -- The second projection forgets the structure map. Its values on quotientComma
  -- are definitionally the function spaces, which exposes their finranks to simp.
  simpa using (show (Fin m → A.left) ≃ₗ[A.left] (Fin n → A.left) from e').finrank_eq

/-- **Representation-finite triangular rings of division rings**: the triangular ring of an arrow is
representation-finite exactly when the opposite arrow has a rank-two certificate, that is, its
iterated duals are finite-dimensional and periodic with dimensions forming a dimension sequence. -/
theorem isRepresentationFinite_triangularRing_iff_exists_isRankTwoCertificate_op :
    IsRepresentationFinite.{u} A.TriangularRing ↔ ∃ l, A.op.IsRankTwoCertificate l := by
  refine ⟨fun hT ↦ ?_, fun ⟨l, c⟩ ↦
    (isRepresentationFinite_triangularRing_iff c.finiteLeft_of_op).mpr c.finite_indecomposable⟩
  have h := finiteLeft_of_isRepresentationFinite_triangularRing hT
  exact (finite_indecomposable_iff_exists_isRankTwoCertificate_op h).mp
    ((isRepresentationFinite_triangularRing_iff h).mp hT)

/-- The length of a rank-two certificate is the number of isomorphism classes of finitely generated
indecomposable modules over the triangular ring. -/
theorem IsRankTwoCertificate.card_indecomposable_triangularRing {l : List ℕ}
    (c : A.op.IsRankTwoCertificate l) :
    Nat.card (Skeleton (ObjectProperty.FullSubcategory
      fun N : ModuleCat.{u} A.TriangularRing ↦ Module.Finite A.TriangularRing N ∧
        Indecomposable N)) = l.length :=
  (Nat.card_congr (triangularRingIndecomposableEquiv c.finiteLeft_of_op)).symm.trans
    c.card_indecomposable

/-- If the bimodule is zero, the triangular ring, which is `D × E`, has exactly two isomorphism
classes of finitely generated indecomposable modules. -/
theorem card_indecomposable_triangularRing_of_subsingleton [hA : Subsingleton A.carrier] :
    Nat.card (Skeleton (ObjectProperty.FullSubcategory
      fun N : ModuleCat.{u} A.TriangularRing ↦ Module.Finite A.TriangularRing N ∧
        Indecomposable N)) = 2 :=
  ((isRankTwoCertificate_zero_iff A.op).mpr hA).card_indecomposable_triangularRing

/-- **Type `A₂`**: the ring of lower triangular `2 × 2` matrices over a division ring has exactly
three isomorphism classes of finitely generated indecomposable modules. -/
theorem card_indecomposable_triangularRing_regular (D : Type u) [DivisionRing D] :
    Nat.card (Skeleton (ObjectProperty.FullSubcategory
      fun N : ModuleCat.{u} (TauCeti.TriangularRing D D D) ↦
        Module.Finite (TauCeti.TriangularRing D D D) N ∧ Indecomposable N)) = 3 :=
  ((isRankTwoCertificate_regular Dᵐᵒᵖ).of_iso (regularOpIso D)).card_indecomposable_triangularRing

end TauCeti.Species.Arrow
