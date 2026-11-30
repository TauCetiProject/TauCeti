/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Thom.Sign.Class
import TauCeti.AlgebraicTopology.Singular.Twisted.ConstantNaturality
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.VectorBundle.EulerClass
import all TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import all TauCeti.Topology.VectorBundle.Thom.Sign.LocalSystem

/-!
# The Thom class with coefficients in the orientation system under bundle isomorphisms

Let `E` and `E'` be real vector bundles over the same base `B` with the same model fibre `F` of
dimension `r`, and let `φ b : E'_b ≃ E_b` be a fibrewise isomorphism whose total-space map is
continuous. Its map of Thom pairs `Φ : (E', E'₀) ⟶ (E, E₀)` (`TauCeti.thomPairMapOfFiberwise`)
lies over the identity of `B`, and the transport of orientations by `φ` identifies the
orientation local systems `o(E) ≅ o(E')`
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). Pulled back to the total
spaces this is an isomorphism `Φ^*π^*o(E) ≅ π'^*o(E')` of the coefficient systems of the Thom
classes with coefficients in the orientation systems
(`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`). No orientation of `E` or `E'` is involved.

This file proves that the Thom class with coefficients in the orientation system
(`TauCeti.twistedThomClass`) is natural for such isomorphisms: pulling the class
`U ∈ Hʳ(E, E₀; π^*o(E), R)` back along `Φ` and reading it with coefficients in `π'^*o(E')` gives
the class `U' ∈ Hʳ(E', E'₀; π'^*o(E'), R)` of `E'`, both normalized by the same orientation `ω`
of `F` (`TauCeti.twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass`). This is the
twisted counterpart of the naturality of the Thom class of an oriented bundle
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_thomClassOfModel`),
and it holds over any commutative ring, `ℤ` included, for non-orientable bundles. For instance,
the negative normal bundles of a Morse–Bott critical submanifold for two choices of data are
identified by such a fibrewise isomorphism, and their twisted Thom classes then correspond.

The class `U` is characterized by taking the value `1` on the fibre class over every point
(`TauCeti.eq_twistedThomClass_iff`), so the statement reduces to the fibre classes: `Φ` carries the
fibre class of `E'` over `b` to that of `E`
(`TauCeti.twistedHomologyMap_thomPairMapOfFiberwise_thomPairSignFiberClass`). A fibre class is the
image of the generator of `Hᵣ(E_b, E_b ∖ {0}; R)` attached to an orientation of `E_b`, with the
coefficients over the fibre trivialized by the same orientation
(`TauCeti.thomPairSignFiberClass_eq_thomPairSignFiberMap`). The linear isomorphism `φ b` carries
the generator attached to `o` to the generator attached to `φ b o`
(`TauCeti.singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator`): read in linear
trivializations it is an automorphism of `F`, which acts on `Hᵣ(F, F ∖ {0})` by the sign of its
determinant, and that sign is the one by which the trivializations read the two orientations. The
two fibre trivializations of the coefficients correspond under the isomorphism of orientation
systems (`TauCeti.thomPairSignFiberMap_comp_twistedHomologyMap_thomPairMapOfFiberwise`).

## Main definitions and results

* `TauCeti.thomPairSignLocalSystemIsoOfFiberwise`: the isomorphism `Φ^*π^*o(E) ≅ π'^*o(E')`, with
  components `TauCeti.thomPairSignLocalSystemIsoOfFiberwise_hom_app` and
  `TauCeti.thomPairSignLocalSystemIsoOfFiberwise_inv_app`, evaluated at orientations by
  `TauCeti.liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_hom_app_apply` and
  `TauCeti.liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_inv_app_apply`.
* `TauCeti.thomPairSignFiberMap_comp_twistedHomologyMap_thomPairMapOfFiberwise`: `Φ` intertwines
  the fibre maps into the orientation-twisted homology of the Thom pairs.
* `TauCeti.twistedHomologyMap_thomPairMapOfFiberwise_thomPairSignFiberClass`: `Φ` carries fibre
  classes to fibre classes.
* `TauCeti.twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass`: `Φ` pulls the Thom class
  with coefficients in the orientation system of `E` back to that of `E'`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (Lemma 10.3, the Thom class characterized on fibres) and §12 (the
  orientation double cover).
* E. H. Spanier, *Algebraic Topology*, Chapter 5, Section 7 (the Thom class with local
  coefficients).
-/

public section

noncomputable section

open Bundle CategoryTheory Module
open TauCeti.VectorBundleOrientationCover (signLocalSystem signLocalSystemIsoOfFiberwise
  liftFiberEquiv liftFiberEquiv_apply
  signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_hom_app_apply
  signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_inv_app_apply)

universe w

namespace TauCeti

section ThomClass

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E E' : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']
  {ι : Type} [Fintype ι] (R : Type w) [CommRing R] (hι : Fintype.card ι = finrank ℝ F)
  {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))

/-- **The coefficient systems of the twisted Thom classes of isomorphic bundles.** For a fibrewise
isomorphism `φ b : E'_b ≃ E_b` with continuous total-space map, the pull-back along its map of
Thom pairs `Φ` of the orientation system `π^*o(E)` on the total space of `E` is isomorphic to the
orientation system `π'^*o(E')` on the total space of `E'`. Over a vector `v` of `E'`, both fibres
are fibres of orientation systems over `π' v`, and the isomorphism is that of
`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`, which transports
orientations along `φ`, pulled back along `π'` after identifying `Φ^*π^*` with `(π ∘ Φ)^* = π'^*`
(`TauCeti.LocalCoefficientSystem.pullbackCompIso`). -/
def thomPairSignLocalSystemIsoOfFiberwise :
    (LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).obj
        (thomPairSignLocalSystem F E R hι) ≅ thomPairSignLocalSystem F E' R hι :=
  (LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).mapIso
      (eqToIso (thomPairSignLocalSystem_def hι)) ≪≫
    ((LocalCoefficientSystem.pullbackCompIso
      (Y := TopCat.of (TotalSpace F E)) (Z := TopCat.of B)
      (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
      (⟨π F E, FiberBundle.continuous_proj F E⟩ : C(TotalSpace F E, B))).app
      (signLocalSystem F E R hι)).symm ≪≫
    -- `Φ` lies over the identity of `B`, so `π ∘ Φ = π'`.
    eqToIso (congrArg (fun f ↦ (LocalCoefficientSystem.pullback f).obj (signLocalSystem F E R hι))
      (ContinuousMap.ext fun _ ↦ rfl :
        (⟨π F E, FiberBundle.continuous_proj F E⟩ : C(TotalSpace F E, B)).comp
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom =
        (⟨π F E', FiberBundle.continuous_proj F E'⟩ : C(TotalSpace F E', B)))) ≪≫
    (LocalCoefficientSystem.pullback (X := TopCat.of (TotalSpace F E')) (Y := TopCat.of B)
      ⟨π F E', FiberBundle.continuous_proj F E'⟩).mapIso
      (signLocalSystemIsoOfFiberwise R hι hι hφ) ≪≫
    eqToIso (thomPairSignLocalSystem_def hι).symm

/-- **The components of `TauCeti.thomPairSignLocalSystemIsoOfFiberwise`.** Over a vector `w` of
`E'`, unfolding `TauCeti.thomPairSignLocalSystem` (`TauCeti.thomPairSignLocalSystem_def`) and
identifying the base point of `Φ w` with that of `w`, the component is that of
`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise` at the base point of `w`. -/
theorem thomPairSignLocalSystemIsoOfFiberwise_hom_app
    (w : FundamentalGroupoid (thomPair F E').fst) :
    (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).hom.app w =
      ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E) (R := R) hι))).app w ≫
        eqToHom (congrArg (fun b ↦ (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b))
          (congrArg TotalSpace.proj
            (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ w.as))) ≫
        (signLocalSystemIsoOfFiberwise R hι hι hφ).hom.app (FundamentalGroupoid.mk w.as.proj) ≫
        (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E') (R := R) hι).symm).app w := by
  -- The `pullbackCompIso` component is an identity. `erw`, as in
  -- `TauCeti.fiberThomPairSignLocalSystemIso_hom_app_apply`: its fibres match the neighbouring ones
  -- only after unfolding `pullback`. The remaining transports then close by `rfl`.
  change _ ≫ ((LocalCoefficientSystem.pullbackCompIso (R := R) _ _).inv.app _).app w ≫ _ = _
  erw [LocalCoefficientSystem.pullbackCompIso_inv_app_app, Category.id_comp]

/-- The inverse components of `TauCeti.thomPairSignLocalSystemIsoOfFiberwise`: over a vector `w` of
`E'`, they are those of `TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise` at the
base point of `w`, up to the same transports as in
`TauCeti.thomPairSignLocalSystemIsoOfFiberwise_hom_app`. -/
theorem thomPairSignLocalSystemIsoOfFiberwise_inv_app
    (w : FundamentalGroupoid (thomPair F E').fst) :
    (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv.app w =
      (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E') (R := R) hι)).app w ≫
        (signLocalSystemIsoOfFiberwise R hι hι hφ).inv.app (FundamentalGroupoid.mk w.as.proj) ≫
        eqToHom (congrArg (fun b ↦ (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b))
          (congrArg TotalSpace.proj
            (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ w.as)).symm) ≫
        ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E) (R := R) hι).symm)).app w := by
  -- As for `TauCeti.thomPairSignLocalSystemIsoOfFiberwise_hom_app`.
  change (_ ≫ ((LocalCoefficientSystem.pullbackCompIso (R := R) _ _).hom.app _).app w) ≫ _ = _
  erw [LocalCoefficientSystem.pullbackCompIso_hom_app_app, Category.comp_id]

/-- Evaluated at an orientation `o`, the component of
`TauCeti.thomPairSignLocalSystemIsoOfFiberwise` over a vector `w` of `E'` is evaluation at the
transported orientation `φ o`. -/
theorem liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_hom_app_apply
    (w : FundamentalGroupoid (thomPair F E').fst) (o : Orientation ℝ (E' w.as.proj) ι)
    (z : ((LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).obj
        (thomPairSignLocalSystem F E R hι)).obj w) :
    liftFiberEquiv hι ⟨w.as.proj, o⟩ rfl
        ((eqToHom (thomPairSignLocalSystem_def (F := F) (E := E') (R := R) hι)).app w
          ((thomPairSignLocalSystemIsoOfFiberwise R hι hφ).hom.app w z)) =
      liftFiberEquiv hι ⟨w.as.proj, Orientation.map ι (φ w.as.proj).toLinearEquiv o⟩
        (congrArg TotalSpace.proj
          (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ w.as)).symm
        (((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E) (R := R) hι))).app w z) := by
  rw [thomPairSignLocalSystemIsoOfFiberwise_hom_app]
  exact (liftFiberEquiv_apply hι _ _ _).trans
    ((signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_hom_app_apply hι hι hφ
      (FundamentalGroupoid.mk w.as.proj) z o).trans (liftFiberEquiv_apply hι _ _ _).symm)

/-- Evaluated at the transported orientation `φ o`, the inverse of
`TauCeti.thomPairSignLocalSystemIsoOfFiberwise` over a vector `w` of `E'` is evaluation at `o`. -/
theorem liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_inv_app_apply
    (w : FundamentalGroupoid (thomPair F E').fst) (o : Orientation ℝ (E' w.as.proj) ι)
    (y : (thomPairSignLocalSystem F E' R hι).obj w) :
    liftFiberEquiv hι ⟨w.as.proj, Orientation.map ι (φ w.as.proj).toLinearEquiv o⟩
        (congrArg TotalSpace.proj
          (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ w.as)).symm
        (((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E) (R := R) hι))).app w
          ((thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv.app w y)) =
      liftFiberEquiv hι ⟨w.as.proj, o⟩ rfl
        ((eqToHom (thomPairSignLocalSystem_def (F := F) (E := E') (R := R) hι)).app w y) := by
  rw [thomPairSignLocalSystemIsoOfFiberwise_inv_app]
  exact (liftFiberEquiv_apply hι _ _ _).trans
    ((signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_inv_app_apply hι hι hφ
      (FundamentalGroupoid.mk w.as.proj) y o).trans (liftFiberEquiv_apply hι _ _ _).symm)

omit [FiniteDimensional ℝ F] in
/-- Transport along `TauCeti.thomPairSignLocalSystem_def`, pulled back along any map, does not
change an element of a fibre. -/
private theorem pullback_map_eqToHom_app_apply {E : B → Type w}
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] {Y : TopCat.{w}}
    (f : C(Y, TopCat.of (TotalSpace F E))) (v : FundamentalGroupoid Y)
    (z : ((LocalCoefficientSystem.pullback f).obj (thomPairSignLocalSystem F E R hι)).obj v) :
    ((LocalCoefficientSystem.pullback f).map (eqToHom (thomPairSignLocalSystem_def hι))).app v z =
      z := by
  rw [LocalCoefficientSystem.pullback_map_app, eqToHom_app]
  -- The two sides of the transport are the same fibre once `thomPairSignLocalSystem` is unfolded.
  erw [eqToHom_refl]
  rfl

/-- The square of `TauCeti.thomPairSignFiberMap_comp_twistedHomologyMap_thomPairMapOfFiberwise`
with the constant coefficients of the fibre pairs left twisted: both composites are the map of
pairs `(E'_b, E'_b ∖ {0}) ⟶ (E, E₀)` of `x ↦ φ b x`, and their coefficient changes agree, since
transporting the orientations by `φ b` matches the trivializations by `o` and by `φ b o`. -/
private theorem twistedHomologyCoefficientMap_comp_twistedHomologyMap_fiberThomPairMap (b : B)
    (o : Orientation ℝ (E' b) ι) (n : ℕ) :
    (TopPair.ofSubset (X := TopCat.of (E' b)) ({0}ᶜ : Set (E' b))).twistedHomologyCoefficientMap
        (fiberThomPairSignLocalSystemIso F E' R hι b o).inv n ≫
      TopPair.twistedHomologyMap (fiberThomPairMap F E' b) (thomPairSignLocalSystem F E' R hι) n ≫
        (thomPair F E').twistedHomologyCoefficientMap
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n ≫
        TopPair.twistedHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E R hι) n =
      (TopPair.ofSubset (X := TopCat.of (E' b)) ({0}ᶜ : Set (E' b))).twistedHomologyCoefficientMap
          (LocalCoefficientSystem.pullbackConstantIso
            (TopPair.Hom.fst (φ b).complZeroPairIso.hom).hom (ModuleCat.of R R)).inv n ≫
        (TopPair.ofSubset (X := TopCat.of (E' b)) ({0}ᶜ : Set (E' b))).twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (φ b).complZeroPairIso.hom).hom).map
            (fiberThomPairSignLocalSystemIso F E R hι b
              (Orientation.map ι (φ b).toLinearEquiv o)).inv) n ≫
        TopPair.twistedHomologyMap (φ b).complZeroPairIso.hom
          ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (fiberThomPairMap F E b)).hom).obj
            (thomPairSignLocalSystem F E R hι)) n ≫
        TopPair.twistedHomologyMap (fiberThomPairMap F E b)
          (thomPairSignLocalSystem F E R hι) n := by
  have h₁ := TopPair.twistedHomologyMap_naturality (fiberThomPairMap F E' b)
    (thomPairSignLocalSystem F E' R hι) (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n
  have h₂ := TopPair.twistedHomologyMap_comp_of_comp_eq (fiberThomPairMap F E' b)
    (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) (thomPairSignLocalSystem F E R hι)
    (fiberThomPairMap_comp_thomPairMapOfFiberwise hφ b) n
  have h₃ := TopPair.twistedHomologyMap_comp_of_comp_eq (φ b).complZeroPairIso.hom
    (fiberThomPairMap F E b) (thomPairSignLocalSystem F E R hι) rfl n
  rw [reassoc_of% h₁, h₂, h₃]
  simp only [← TopPair.twistedHomologyCoefficientMap_comp_assoc]
  congr 2
  -- Compare the two coefficient changes on every fibre, after evaluating at `φ b o`.
  ext v
  apply (liftFiberEquiv (R := R) hι (x := b)
    ⟨b, Orientation.map ι (φ b).toLinearEquiv o⟩ rfl).injective
  -- In both branches, `erw` evaluates the composite on `v`: the components of the composite are
  -- maps between fibres over `(thomPair F E').fst` and over `TopCat.of (TotalSpace F E')`, which
  -- agree only after unfolding `TauCeti.thomPair` and `TopPair.ofSubset`; for the same reason
  -- `TauCeti.liftFiberEquiv_fiberThomPairSignLocalSystemIso_inv_app_apply` is rewritten by `erw`.
  refine (?_ : _ = (1 : R)).trans (?_ : (1 : R) = _)
  · rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
    erw [TopPair.fstPullbackCompIso_inv_app, Category.id_comp, ModuleCat.comp_apply,
      ModuleCat.comp_apply, ModuleCat.comp_apply]
    have key := liftFiberEquiv_fiberThomPairSignLocalSystemIso_inv_app_apply (E := E') hι b o v
      (1 : R)
    erw [pullback_map_eqToHom_app_apply] at key
    -- What remains is the evaluation of `TauCeti.thomPairSignLocalSystemIsoOfFiberwise`.
    exact (liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_inv_app_apply R hι hφ
      (FundamentalGroupoid.mk (TotalSpace.mk b v.as)) o _).trans key
  · rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
    erw [TopPair.fstPullbackCompIso_inv_app, Category.id_comp, ModuleCat.comp_apply,
      ModuleCat.comp_apply, ModuleCat.comp_apply,
      LocalCoefficientSystem.pullbackConstantIso_inv_app, ModuleCat.id_apply]
    have key := liftFiberEquiv_fiberThomPairSignLocalSystemIso_inv_app_apply (E := E) hι b
      (Orientation.map ι (φ b).toLinearEquiv o)
      ((FundamentalGroupoid.map (TopPair.Hom.fst (φ b).complZeroPairIso.hom).hom).obj v) (1 : R)
    erw [pullback_map_eqToHom_app_apply] at key
    exact key.symm

/-- **The map of Thom pairs of a fibrewise isomorphism on the fibre maps.** For an orientation `o`
of `E'_b`, including the fibre pair of `E'` over `b` with the coefficients trivialized by `o`
(`TauCeti.thomPairSignFiberMap`) and then applying `Φ`, with coefficients read through
`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`, is applying `φ b` to the fibre pair and then
including the fibre pair of `E` over `b` with the coefficients trivialized by `φ b o`. -/
theorem thomPairSignFiberMap_comp_twistedHomologyMap_thomPairMapOfFiberwise (b : B)
    (o : Orientation ℝ (E' b) ι) (n : ℕ) :
    thomPairSignFiberMap F E' R hι b o n ≫
        (thomPair F E').twistedHomologyCoefficientMap
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n ≫
        TopPair.twistedHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E R hι) n =
      TopPair.singularHomologyMap (φ b).complZeroPairIso.hom (ModuleCat.of R R) n ≫
        thomPairSignFiberMap F E R hι b (Orientation.map ι (φ b).toLinearEquiv o) n := by
  set A := (φ b).complZeroPairIso.hom
  -- The constant-coefficient comparison is natural along the fibre isomorphism `A`.
  have hc : TopPair.singularHomologyMap A (ModuleCat.of R R) n ≫
      ((TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).twistedHomologyConstantIso
        (ModuleCat.of R R) n).inv =
      ((TopPair.ofSubset (X := TopCat.of (E' b)) ({0}ᶜ : Set (E' b))).twistedHomologyConstantIso
        (ModuleCat.of R R) n).inv ≫
        (TopPair.ofSubset (X := TopCat.of (E' b)) ({0}ᶜ : Set (E' b))).twistedHomologyCoefficientMap
          (LocalCoefficientSystem.pullbackConstantIso (TopPair.Hom.fst A).hom
            (ModuleCat.of R R)).inv n ≫
        TopPair.twistedHomologyMap A ((LocalCoefficientSystem.constantFunctor _).obj
          (ModuleCat.of R R)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc,
      TopPair.twistedHomologyConstantIso_hom_pair_naturality,
      ← TopPair.twistedHomologyCoefficientMap_comp_assoc, Iso.inv_hom_id,
      TopPair.twistedHomologyCoefficientMap_id, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [thomPairSignFiberMap_def, thomPairSignFiberMap_def, reassoc_of% hc]
  simp only [Category.assoc]
  rw [cancel_epi, TopPair.twistedHomologyMap_naturality_assoc]
  exact twistedHomologyCoefficientMap_comp_twistedHomologyMap_fiberThomPairMap R hι hφ b o n

/-- **Fibrewise isomorphisms carry fibre classes to fibre classes.** The map of Thom pairs `Φ` of
a fibrewise isomorphism, with the coefficients read through
`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`, carries the fibre class of `E'` over `b` in
`Hᵣ(E', E'₀; π'^*o(E'))` to the fibre class of `E` over `b` in `Hᵣ(E, E₀; π^*o(E))`, both
normalized by the same orientation `ω` of the model fibre. -/
theorem twistedHomologyMap_thomPairMapOfFiberwise_thomPairSignFiberClass (ω : Orientation ℝ F ι)
    (b : B) :
    TopPair.twistedHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (thomPairSignLocalSystem F E R hι) (finrank ℝ F)
        ((thomPair F E').twistedHomologyCoefficientMap
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv (finrank ℝ F)
          (thomPairSignFiberClass F E' R hι ω b)) =
      thomPairSignFiberClass F E R hι ω b := by
  let o : Orientation ℝ (E' b) ι := ((trivializationAt F E' b).mapOrientation ι
    (FiberBundle.mem_baseSet_trivializationAt' b)).symm ω
  rw [thomPairSignFiberClass_eq_thomPairSignFiberMap hι ω b o,
    thomPairSignFiberClass_eq_thomPairSignFiberMap hι ω b
      (Orientation.map ι (φ b).toLinearEquiv o),
    ← singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator ω hι (φ b) o,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom
    (thomPairSignFiberMap_comp_twistedHomologyMap_thomPairMapOfFiberwise R hι hφ b o _) _

/-- **Naturality of the Thom class with coefficients in the orientation system.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism of real vector bundles over `B` with model fibre `F`,
whose total-space map is continuous, and let `ω` be an orientation of `F`. Pulling the Thom class
`U ∈ Hʳ(E, E₀; π^*o(E), R)` of `E` back along the map of Thom pairs of `φ` and reading it with
coefficients in `π'^*o(E')` through `TauCeti.thomPairSignLocalSystemIsoOfFiberwise` gives the Thom
class `U' ∈ Hʳ(E', E'₀; π'^*o(E'), R)` of `E'`. Neither bundle needs to be orientable, and `R` is
any commutative ring. -/
theorem twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass (ω : Orientation ℝ F ι) :
    (thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv (finrank ℝ F)
        (TopPair.twistedCohomologyMap R (ModuleCat.of R R)
          (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E R hι) (finrank ℝ F) (twistedThomClass F E R hι ω)) =
      twistedThomClass F E' R hι ω := by
  refine (eq_twistedThomClass_iff hι ω).2 fun b ↦ ?_
  -- `erw`: the coefficient systems of the Thom pairs are those of their total spaces only up to
  -- unfolding `TauCeti.thomPair`.
  erw [TopPair.twistedKronecker_twistedCohomologyCoefficientMap,
    TopPair.twistedKronecker_twistedCohomologyMap]
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [twistedHomologyMap_thomPairMapOfFiberwise_thomPairSignFiberClass]
  exact twistedKronecker_twistedThomClass_thomPairSignFiberClass hι ω b

end ThomClass

end TauCeti
