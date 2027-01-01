/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.RepresentationFinite
public import TauCeti.RepresentationTheory.Species.RankTwo.Period
public import TauCeti.RingTheory.TriangularRing.Equivalence
import Mathlib.RingTheory.SimpleModule.Basic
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

/-- On finite-dimensional spaces, the two tensor functors along the arrow agree. -/
private noncomputable def tensorFunctorCompιIso :
    (ModuleCat.isFG.{u} A.right).ι ⋙ bimodLeftFunctor A.left A.right A.carrier ≅
      A.tensorFunctor h ⋙ (ModuleCat.isFG.{u} A.left).ι :=
  NatIso.ofComponents (fun X ↦ CategoryTheory.Iso.refl
    (ModuleCat.of A.left (BalancedTensorProduct ℤ A.right A.carrier X.obj))) fun {X Y} f ↦ by
    refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective (addHom_ext fun m x ↦ ?_))
    exact (bimodLeftFunctor_map_hom_tmul A.left A.right A.carrier f.hom m x).trans
      (tensorFunctor_map_tmul A h f m x).symm

/-- Regard a representation by finite-dimensional spaces as one by arbitrary spaces. -/
private noncomputable def commaInclusion :
    Comma (A.tensorFunctor h) (𝟭 _) ⥤
      Comma (bimodLeftFunctor A.left A.right A.carrier) (𝟭 (ModuleCat.{u} A.left)) :=
  Comma.map (F₁ := (ModuleCat.isFG.{u} A.right).ι) (F₂ := (ModuleCat.isFG.{u} A.left).ι)
    (F := (ModuleCat.isFG.{u} A.left).ι) (tensorFunctorCompιIso h).hom (𝟙 _)

private instance : (commaInclusion h).Full := by
  unfold commaInclusion; infer_instance

private instance : (commaInclusion h).Faithful := by
  unfold commaInclusion; infer_instance

/-- The functor from representations of the arrow by finite-dimensional spaces to finitely generated
modules over its triangular ring. It sends `f : M ⊗[D] X → Y` to the module of column vectors
`TauCeti.TriangularRing.Triple f`. -/
noncomputable def triangularRingFunctor :
    Comma (A.tensorFunctor h) (𝟭 _) ⥤ FGModuleCat.{u} A.TriangularRing :=
  (ModuleCat.isFG.{u} A.TriangularRing).lift
    (commaInclusion h ⋙ TriangularRing.moduleFunctor A.right A.left A.carrier) fun C ↦ by
      have : Module.Finite A.right ((commaInclusion h).obj C).left := C.left.property
      have : Module.Finite A.left ((commaInclusion h).obj C).right := C.right.property
      exact (ModuleCat.isFG_iff _).mpr (inferInstanceAs (Module.Finite A.TriangularRing
        (TriangularRing.Triple (TriangularRing.structureMap ((commaInclusion h).obj C)))))

variable {h} in
/-- The structure map `M ⊗[D] X → Y` of a representation of the arrow, as a linear map. -/
abbrev structureMap (C : Comma (A.tensorFunctor h) (𝟭 _)) :
    BalancedTensorProduct ℤ A.right A.carrier C.left →ₗ[A.left] C.right := C.hom.hom.hom

/-- The functor sends a representation to the module of column vectors of its structure map. -/
theorem triangularRingFunctor_obj_obj (C : Comma (A.tensorFunctor h) (𝟭 _)) :
    ((triangularRingFunctor h).obj C).obj =
      ModuleCat.of A.TriangularRing (TriangularRing.Triple (structureMap C)) := (rfl)

/-- **Representations of an arrow are modules over its triangular ring**: for a left-finite arrow,
the category of representations by finite-dimensional spaces is equivalent to the category of
finitely generated left modules over the triangular ring. -/
instance isEquivalence_triangularRingFunctor : (triangularRingFunctor h).IsEquivalence := by
  unfold triangularRingFunctor
  have : Module.Finite A.left A.carrier := A.finiteLeft_def.mp h
  refine { faithful := inferInstance, full := inferInstance, essSurj := ?_ }
  rw [ObjectProperty.essSurj_lift_iff]
  intro N hN
  have : Module.Finite A.TriangularRing N := (ModuleCat.isFG_iff _).mp hN
  have hN' := Module.Finite.equiv (TriangularRing.partEquiv A.right A.left A.carrier N).symm
  obtain ⟨_, _⟩ := (TriangularRing.Triple.finite_iff _).mp hN'
  let N' := TriangularRing.commaOfModule A.right A.left A.carrier N
  let C : Comma (A.tensorFunctor h) (𝟭 _) :=
    { left := FGModuleCat.of A.right (TriangularRing.sourcePart A.right A.left A.carrier N)
      right := FGModuleCat.of A.left (TriangularRing.targetPart A.right A.left A.carrier N)
      hom := ObjectProperty.homMk N'.hom }
  have i : (commaInclusion h).obj C ≅ N' := Comma.isoMk (.refl _) (.refl _) (by
    refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective (addHom_ext fun m x ↦ ?_))
    exact congrArg N'.hom.hom (bimodLeftFunctor_map_hom_tmul A.left A.right A.carrier _ m x))
  exact ⟨C, ⟨(TriangularRing.moduleFunctor A.right A.left A.carrier).mapIso i ≪≫
    TriangularRing.moduleFunctorObjCommaOfModuleIso N⟩⟩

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

/-- A representation with `D` at the source and an `n`-dimensional quotient of the bimodule at the
target. -/
private noncomputable def quotientComma {n : ℕ} (g : A.carrier →ₗ[A.left] Fin n → A.left) :
    Comma (bimodLeftFunctor A.left A.right A.carrier) (𝟭 (ModuleCat.{u} A.left)) where
  left := ModuleCat.of A.right A.right
  right := ModuleCat.of A.left (Fin n → A.left)
  hom := ModuleCat.ofHom (g ∘ₗ TriangularRing.sourceProjectiveMap A.right A.left A.carrier)

/-- An infinite-dimensional space has quotients of every finite dimension. -/
private theorem exists_surjective_of_not_finite {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (hV : ¬ Module.Finite K V) (n : ℕ) :
    ∃ g : V →ₗ[K] Fin n → K, Function.Surjective g := by
  let b := Module.Free.chooseBasis K V
  have : Infinite (Module.Free.ChooseBasisIndex K V) :=
    not_finite_iff_infinite.mp fun _ ↦ hV (Module.Finite.of_basis b)
  let φ : Fin n ↪ Module.Free.ChooseBasisIndex K V :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  refine ⟨LinearMap.pi fun i ↦ b.coord (φ i), fun y ↦ ⟨∑ i, y i • b (φ i), ?_⟩⟩
  ext j
  simp [Finsupp.single_apply, φ.injective.eq_iff]

/-- If the triangular ring of an arrow is representation-finite, the bimodule is finite-dimensional
over the target ring. Otherwise `M` has an `n`-dimensional quotient `V` for every `n`, and the
modules `(D, V)` are indecomposable and pairwise non-isomorphic. -/
theorem finiteLeft_of_isRepresentationFinite_triangularRing
    (hT : IsRepresentationFinite.{u} A.TriangularRing) : A.FiniteLeft := by
  rw [isRepresentationFinite_iff] at hT
  rw [finiteLeft_def]
  by_contra hM
  choose g hg using exists_surjective_of_not_finite hM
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

/-- The opposite of the regular arrow is the regular arrow of the opposite division ring. -/
private def regularOpIso (D : Type u) [DivisionRing D] : (regular Dᵐᵒᵖ).Iso (regular D).op where
  left := .refl _
  right := .refl _
  map := MulOpposite.opAddEquiv.symm
  map_left _ _ := rfl
  map_right _ _ := rfl

/-- **Type `A₂`**: the ring of lower triangular `2 × 2` matrices over a division ring has exactly
three isomorphism classes of finitely generated indecomposable modules. -/
theorem card_indecomposable_triangularRing_regular (D : Type u) [DivisionRing D] :
    Nat.card (Skeleton (ObjectProperty.FullSubcategory
      fun N : ModuleCat.{u} (TauCeti.TriangularRing D D D) ↦
        Module.Finite (TauCeti.TriangularRing D D D) N ∧ Indecomposable N)) = 3 :=
  ((isRankTwoCertificate_regular Dᵐᵒᵖ).of_iso (regularOpIso D)).card_indecomposable_triangularRing

end TauCeti.Species.Arrow
