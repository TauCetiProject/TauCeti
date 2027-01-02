/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation.Naturality
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion

/-!
# Local evaluations along the fibres of a tube

Let `Φ` be a tube around a closed subspace `δ : B → Y`: an open embedding of the total space of a
vector bundle over `B` restricting to `δ` on the zero section, with closed image `δ(B)`. Excision
identifies the classes of `(Y, Y ∖ δ(B))` with the classes of the Thom pair, and the local
evaluation of such a class along a fibre of the tube reads its restriction to that fibre. So a class
whose values along all the fibres vanish is zero, and if the bundle is oriented there is a class
whose values along the fibres are units.

## Main definitions

* `TauCeti.tubeFiberMap`: the fibre of a tube over a point of the base, read in the model space.

## Main results

* `TauCeti.eq_zero_of_forall_localEval_tubeFiberMap_eq_zero`: classes are determined by their local
  evaluations along the fibres.
* `TauCeti.exists_isUnit_localEval_tubeFiberMap`: a class with unit values along the fibres.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §11.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module Set Topology TopologicalSpace

namespace TauCeti

variable {B Y F : Type} [TopologicalSpace B] [TopologicalSpace Y] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The restriction of a map `Φ` of the total space to the fibre over `b`, read in the model fibre
through the trivialization at `b`. -/
def tubeFiberMap (Φ : C(TotalSpace F E, Y)) (b : B) : C(F, Y) :=
  tubeFrameMap Φ b ((trivializationAt F E b).continuousLinearEquivAt ℝ b
    (FiberBundle.mem_baseSet_trivializationAt' b)).symm

@[simp]
theorem tubeFiberMap_apply (Φ : C(TotalSpace F E, Y)) (b : B) (v : F) :
    tubeFiberMap Φ b v = Φ (TotalSpace.mk b (((trivializationAt F E b).continuousLinearEquivAt ℝ b
      (FiberBundle.mem_baseSet_trivializationAt' b)).symm v)) :=
  tubeFrameMap_apply _ _ _ _

variable {δ : C(B, Y)} {Φ : C(TotalSpace F E, Y)}

/-- The fibre map of a tube around `δ` takes the origin to `δ b`. -/
theorem tubeFiberMap_zero (hΦδ : ∀ b, Φ (zeroSection F E b) = δ b) (b : B) :
    tubeFiberMap Φ b 0 = δ b := by
  rw [tubeFiberMap_apply, map_zero]
  exact hΦδ b

variable [FiniteDimensional ℝ F] (hΦ : IsOpenEmbedding Φ)
  (hΦδ : ∀ b, Φ (zeroSection F E b) = δ b) (hδ : IsClosed (range δ)) {A : Set Y} (hA : range δ = A)

include hΦ hΦδ hδ hA in
/-- Excision identifies the classes of `(Y, Y ∖ A)` with those of the Thom pair, and the local
evaluation of such a class along the fibre of the tube over a point of `B` is the pairing of its
restriction to that fibre with a local orientation of the model fibre at the origin. -/
private theorem exists_equiv_localEval_tube (V : ModuleCat.{0} ℤ) (n : ℕ) :
    ∃ J : (TopPair.ofSubset (X := TopCat.of Y) Aᶜ).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n ≃ₗ[ℤ]
        (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n,
      ∀ (o : HomologicalOrientation F F n) (b : B),
        ∃ z : LocalOrientation F (0 : F) n,
          ∃ r : (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularCohomology
                (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n ≃ₗ[ℤ]
              (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
                (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n,
            ∀ c, o.localEval V c (tubeFiberMap Φ b) 0 =
              ((TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularKronecker ℤ n
                (r (TopPair.singularCohomologyMap (fiberThomPairMap F E b) n (J c)))).hom
                  z.val := by
  subst hA
  refine ⟨(tubeCohomologyIso _ ℤ _ F E hΦ hΦδ hδ n).toLinearEquiv, fun o b ↦ ?_⟩
  let e := (trivializationAt F E b).continuousLinearEquivAt ℝ b
    (FiberBundle.mem_baseSet_trivializationAt' b)
  let φ : C(F, Y) := tubeFiberMap Φ b
  have hφ : MapsTo (TopCat.ofHom φ) ({0}ᶜ : Set (TopCat.of F)) (range δ)ᶜ :=
    mapsTo_tubeFrameMap_compl_range hΦ.injective hΦδ b e.symm
  have hcomp : TopPair.ofSubsetMap (TopCat.ofHom φ) hφ =
      e.symm.complZeroPairIso.hom ≫ fiberThomPairMap F E b ≫
        tubePairMap F E Φ hΦ.injective hΦδ :=
    (complZeroPairIso_hom_comp_fiberThomPairMap_comp_tubePairMap hΦ.injective hΦδ b e.symm).symm
  let z := (IsOpenEmbedding.id.localOrientationEquiv (0 : F) n).symm (o (id 0))
  refine ⟨z, (TopPair.singularCohomologyMapIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V
      e.symm.complZeroPairIso n).toLinearEquiv,
    fun c ↦ ?_⟩
  have heval := o.localEval_eq_of_isOpenEmbedding V c φ
    IsOpenEmbedding.id (f := φ) (fun _ ↦ rfl) (w := 0) hφ
  rw [hcomp, TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_comp_apply,
    ← IsOpenEmbedding.coe_localOrientationEquiv_symm IsOpenEmbedding.id (0 : F) (o (id 0))] at heval
  have hJ : (tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V F E hΦ hΦδ hδ n).toLinearEquiv
      c =
      TopPair.singularCohomologyMap (tubePairMap F E Φ hΦ.injective hΦδ) n c := by
    rw [Iso.toLinearEquiv_apply, tubeCohomologyIso_hom]
  rw [hJ, Iso.toLinearEquiv_apply, TopPair.singularCohomologyMapIso_hom]
  exact heval

include hΦ hΦδ hδ hA in
/-- **Classes are determined by their local evaluations along the fibres of a tube.** Let `Φ` be a
tube around a closed subspace with image `A`. A class of `(Y, Y ∖ A)` whose local evaluation along
every fibre of the tube vanishes is zero. -/
theorem eq_zero_of_forall_localEval_tubeFiberMap_eq_zero {n : ℕ} (hn : finrank ℝ F = n)
    (o : HomologicalOrientation F F n) (V : ModuleCat.{0} ℤ)
    (d : (TopPair.ofSubset (X := TopCat.of Y) Aᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n)
    (hd : ∀ b, o.localEval V d (tubeFiberMap Φ b) 0 = 0) : d = 0 := by
  obtain ⟨J, hJ⟩ := exists_equiv_localEval_tube hΦ hΦδ hδ hA V n
  have hfiber (b : B) : TopPair.singularCohomologyMap (fiberThomPairMap F E b) n (J d) = 0 := by
    obtain ⟨z, r, hr⟩ := hJ o b
    refine r.map_eq_zero_iff.1 <|
      (bijective_singularKronecker_apply_of_span_eq_top_of_finrank_eq (k := ℤ)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) V (OpenPartialHomeomorph.refl F) (x := 0) (mem_univ _) hn
        ULift.moduleEquiv ((isLocalOrientation_iff_span_eq_top _ _ _).1 z.property)).injective ?_
    beta_reduce
    rw [← hr d, hd, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact J.map_eq_zero_iff.1 <| singularCohomology_thomPair_ext_of_finrank_eq hn fun b ↦ by
    rw [hfiber, map_zero]

include hΦ hΦδ hδ hA in
/-- **A class with unit values along the fibres of a tube.** Let `Φ` be a tube, with oriented
fibres, around a closed subspace with image `A`. There is a class of `(Y, Y ∖ A)` whose local
evaluation along every fibre of the tube is a unit. -/
theorem exists_isUnit_localEval_tubeFiberMap {m : ℕ}
    (ν : VectorBundleOrientation F E (Fin (m + 1))) (hn : finrank ℝ F = m + 1)
    (o : HomologicalOrientation F F (m + 1)) :
    ∃ c : (TopPair.ofSubset (X := TopCat.of Y) Aᶜ).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1),
      ∀ b, IsUnit (o.localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) c (tubeFiberMap Φ b) 0).down := by
  obtain ⟨J, hJ⟩ := exists_equiv_localEval_tube hΦ hΦδ hδ hA (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1)
  refine ⟨J.symm (ν.thomClass hn), fun b ↦ ?_⟩
  obtain ⟨z, r, hr⟩ := hJ o b
  have hspan := IsThomClass.span_singularCohomologyMap_eq_top_of_finrank_eq hn
    (ν.isThomClass_thomClass hn) b
  have hgen : Submodule.span ℤ {r (TopPair.singularCohomologyMap
      (fiberThomPairMap F E b) (m + 1) (ν.thomClass hn))} = ⊤ :=
    r.span_singleton_apply_eq_top_iff.2 hspan
  rw [hr, J.apply_symm_apply]
  exact (LocalOrientation.span_singleton_eq_top_iff_isUnit (OpenPartialHomeomorph.refl F)
    (mem_univ _) hn z _).1 hgen

end TauCeti
