/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.DiscreteComparison
import TauCeti.Algebra.Homology.Ext.TopModuleResolution
import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Trivial
import TauCeti.RepresentationTheory.Smooth.Induction.Exact
import TauCeti.RepresentationTheory.Smooth.Projective
import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Derived invariants of smooth representations are continuous cohomology

Let `U` be a compact open subgroup of `G` and `V` a smooth representation of `G` over a commutative
ring `A`. This file identifies the derived `U`-invariants `Extⁿ(A[G ⧸ U], V)`, computed in the
category of smooth representations of `G`, with the continuous cohomology `Hⁿ(U, V)` of `U` with
coefficients in the discrete module `V`. The identification is `A`-linear and natural in `V`.

## Main definitions

* `TauCeti.SmoothRep.extTrivialEquivContinuousCohomology`: for a compact group `G`, the
  isomorphism `Extⁿ(A, V) ≃ₗ[A] Hⁿ(G, V)`.
* `TauCeti.SmoothRep.extOfMulActionQuotientEquivContinuousCohomology`: for a compact open subgroup
  `U` of `G`, the isomorphism `Extⁿ(A[G ⧸ U], V) ≃ₗ[A] Hⁿ(U, V)`.

## Main results

* `TauCeti.SmoothRep.extTrivialEquivContinuousCohomology_comp_mk₀` and
  `TauCeti.SmoothRep.extOfMulActionQuotientEquivContinuousCohomology_comp_mk₀`: the two
  isomorphisms are natural in `V`.
* `TauCeti.SmoothRep.coe_zeroIso_hom_extTrivialEquivContinuousCohomology_mk₀` and
  `TauCeti.SmoothRep.coe_zeroIso_hom_extOfMulActionQuotientEquivContinuousCohomology_mk₀`: in degree
  zero, where `H⁰` is the module of invariant vectors, the two isomorphisms send a morphism to its
  value at `1 : A` and at the coset `U`.

## Implementation notes

The homogeneous resolution of `V`, whose terms are iterated spaces `C(G, W)` of continuous maps,
is a resolution by smooth representations. A term `C(G, W)` is smoothly induced from the trivial
subgroup, so it is acyclic for the trivial representation. The invariants of the resolution are
Mathlib's homogeneous cochains.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §2
  (the standard resolution) and (1.3.7) (acyclicity of induced modules).
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Representation

universe w w' u v

namespace TauCeti.SmoothRep

section Acyclic

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] [CompactSpace G]

private theorem subsingleton_ext_trivial_indFunctor_bot [HasExt.{w} (SmoothRep.{max u v} A G)]
    (Y : SmoothRep.{max u v} A (⊥ : Subgroup G)) (n : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{v} A)))
      ((indFunctor.{u, v, u} A (⊥ : Subgroup G)).obj Y) (n + 1)) := by
  let := HasExt.standard (SmoothRep.{max u v} A (⊥ : Subgroup G))
  have hP : Projective ((resFunctor.{max u v} A
      (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
        (of (trivial A G (ULift.{v} A)))) :=
    projective_trivial (A := A) (G := (⊥ : Subgroup G)) hasUnitProOrder_of_subsingleton
  have : CompactSpace (G ⧸ (⊥ : Subgroup G)) := inferInstance
  have := Functor.preservesFiniteLimits_of_preservesHomology
    (indFunctor.{u, v, u} A (⊥ : Subgroup G))
  have := Functor.preservesFiniteColimits_of_preservesHomology
    (indFunctor.{u, v, u} A (⊥ : Subgroup G))
  have hS : Subsingleton (Ext ((resFunctor.{max u v} A
      (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
        (of (trivial A G (ULift.{v} A)))) Y (n + 1)) :=
    subsingleton_of_forall_eq 0 fun e ↦ e.eq_zero_of_projective
  exact (resIndAdjunction.{u, v, u} A (⊥ : Subgroup G)).extEquiv.symm.toEquiv.subsingleton

variable [TopologicalSpace A] [DiscreteTopology A]

/-- The smooth representation underlying a smooth discrete topological representation. -/
private abbrev under (X : SmoothDiscreteTopRep.{u, v, max u v} A G) : SmoothRep.{max u v} A G :=
  (equivSmoothDiscreteTopRep A G).inverse.obj X

/-- The `G`-map from `C(G, X)` to the smooth induction of `X` from the trivial subgroup that
corresponds to evaluation at `1`. -/
private noncomputable def coindToInd (X : SmoothDiscreteTopRep.{u, v, max u v} A G) :
    under ⟨X.obj.coind₁, X.property.coind₁⟩ ⟶ (indFunctor.{u, v, u} A (⊥ : Subgroup G)).obj
      ((resFunctor.{max u v} A
        (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
          (under X)) :=
  (resIndAdjunction.{u, v, u} A (⊥ : Subgroup G)).homEquiv _ _ <|
    ObjectProperty.homMk <| Rep.ofHom
      ⟨{ toFun := fun F : C(G, X.obj.V) ↦ F 1
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl }, fun g ↦ by
        rw [Subsingleton.elim g 1, map_one, map_one]
        rfl⟩

private theorem coindToInd_apply (X : SmoothDiscreteTopRep.{u, v, max u v} A G)
    (F : C(G, X.obj.V)) (g : G) :
    ((coindToInd X).hom.hom F).val.val g = X.obj.ρ g (F (g⁻¹ * 1)) := by
  rw [coindToInd, resIndAdjunction_homEquiv_apply]
  exact resIndHomEquiv_apply_hom_hom_apply_val_val _ _ _

omit [CompactSpace G] in
private theorem ρ_ρ_inv (X : SmoothDiscreteTopRep.{u, v, max u v} A G) (g : G) (x : X.obj.V) :
    X.obj.ρ g (X.obj.ρ g⁻¹ x) = x :=
  (under X).obj.ρ.self_inv_apply g x

private theorem injective_coindToInd (X : SmoothDiscreteTopRep.{u, v, max u v} A G) :
    Function.Injective (coindToInd X).hom.hom := by
  intro F F' h
  refine ContinuousMap.ext (f := F) (g := F') fun x ↦ ?_
  have h' := congrArg (fun f ↦ f.val.val x⁻¹) h
  simp only [coindToInd_apply X F, coindToInd_apply X F', inv_inv, mul_one] at h'
  simpa only [ρ_ρ_inv] using congrArg (X.obj.ρ x) h'

private theorem surjective_coindToInd (X : SmoothDiscreteTopRep.{u, v, max u v} A G) :
    Function.Surjective (coindToInd X).hom.hom := by
  intro f
  let F₀ : G → X.obj.V := fun x ↦ X.obj.ρ x (f.val.val x⁻¹)
  have hF₀ : Continuous F₀ := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    refine Filter.EventuallyEq.continuousAt (y := F₀ x) ?_
    -- near `x` both `f y⁻¹` and the action on `F₀ x` are constant
    have h₁ : IsOpen {g : G | X.obj.ρ g (F₀ x) = F₀ x} := X.property.stabilizer_isOpen _
    have h₂ := IsSmooth.isOpen_stabilizer (ρ := ((indFunctor.{u, v, u} A (⊥ : Subgroup G)).obj
      ((resFunctor.{max u v} A
        (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
          (under X))).obj.ρ) f
    have hc : Continuous fun y : G ↦ y * x⁻¹ := continuous_mul_const _
    filter_upwards [(h₁.preimage hc).mem_nhds (by simp),
      (h₂.preimage hc.inv).mem_nhds (by simp)] with y hy₁ hy₂
    have e : f.val.val y⁻¹ = f.val.val x⁻¹ := by
      have h := (indFunctor_obj_ρ_apply_val_val _ (y * x⁻¹)⁻¹ f x⁻¹).symm.trans
        (congrArg (fun f' ↦ f'.val.val x⁻¹) hy₂)
      rwa [mul_inv_rev, inv_inv, inv_mul_cancel_left] at h
    have hy₁' : X.obj.ρ (y * x⁻¹) (X.obj.ρ x (f.val.val x⁻¹)) = F₀ x := hy₁
    have hmul : X.obj.ρ (y * x⁻¹ * x) (f.val.val x⁻¹) = _ :=
      congrArg (fun T ↦ T (f.val.val x⁻¹)) (map_mul (under X).obj.ρ (y * x⁻¹) x)
    rw [inv_mul_cancel_right] at hmul
    -- unfold the local definition `F₀` at `y`, where no rewriting lemma exists
    change X.obj.ρ y (f.val.val y⁻¹) = F₀ x
    rw [e]
    exact hmul.trans hy₁'
  refine ⟨(⟨F₀, hF₀⟩ : C(G, X.obj.V)), indFunctor_obj_ext fun g ↦ ?_⟩
  rw [coindToInd_apply]
  -- unfold the local definition `F₀` in the value of the continuous map
  change X.obj.ρ g (X.obj.ρ (g⁻¹ * 1) (f.val.val (g⁻¹ * 1)⁻¹)) = _
  rw [mul_one, inv_inv]
  exact ρ_ρ_inv X g _

private theorem subsingleton_ext_trivial_coind₁ [HasExt.{w} (SmoothRep.{max u v} A G)]
    (X : SmoothDiscreteTopRep.{u, v, max u v} A G) (n : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{v} A)))
      (under ⟨X.obj.coind₁, X.property.coind₁⟩) (n + 1)) := by
  have : Mono (coindToInd X) := (mono_iff_injective _).2 (injective_coindToInd X)
  have : Epi (coindToInd X) := (epi_iff_surjective _).2 (surjective_coindToInd X)
  have : IsIso (coindToInd X) := isIso_of_mono_of_epi _
  have := subsingleton_ext_trivial_indFunctor_bot.{w} ((resFunctor.{max u v} A
    (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj (under X)) n
  exact (extAddEquivOfIso (Iso.refl _) (asIso (coindToInd X)) (n + 1)).toEquiv.subsingleton

end Acyclic

section Resolution

variable {A : Type u} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
  {G : Type v} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [CompactSpace G]

/-- `V` with the discrete topology. -/
private abbrev disc (V : SmoothRep.{max u v} A G) : SmoothDiscreteTopRep.{u, v, max u v} A G :=
  (equivSmoothDiscreteTopRep A G).functor.obj V

/-- The terms of the homogeneous resolution of `V`; the term in degree `0` is `V`. -/
private noncomputable abbrev resX (V : SmoothRep.{max u v} A G) (n : ℕ) :
    SmoothDiscreteTopRep.{u, v, max u v} A G :=
  ⟨TopRep.resolutionX (disc V).obj n, (disc V).property.resolutionX n⟩

/-- The differentials of the homogeneous resolution of `V`. -/
private noncomputable abbrev resd (V : SmoothRep.{max u v} A G) (n : ℕ) :
    resX V n ⟶ resX V (n + 1) := ObjectProperty.homMk (TopRep.d (disc V).obj n)

/-- The homogeneous resolution of `V` in smooth representations. -/
private noncomputable def res (V : SmoothRep.{max u v} A G) :
    CochainComplex (SmoothRep.{max u v} A G) ℕ :=
  CochainComplex.of (fun n ↦ (equivSmoothDiscreteTopRep A G).inverse.obj (resX V (n + 1)))
    (fun n ↦ (equivSmoothDiscreteTopRep A G).inverse.map (resd V (n + 1))) fun n ↦ by
      rw [← Functor.map_comp]
      have : resd V (n + 1) ≫ resd V (n + 1 + 1) = 0 :=
        ObjectProperty.hom_ext _ (TopRep.d_comp_d _ _)
      rw [this, Functor.map_zero]

/-- The term of `res V` in degree `n` is `C(G, -)` applied `n + 1` times to `V`. The proof is `rfl`,
because `CochainComplex.of` takes its terms from the given family. The elements of `(res V).X n` are
thus the elements of `TopRep.resolutionX (disc V).obj (n + 1)`, because the inverse of
`equivSmoothDiscreteTopRep` only forgets the topology. -/
private theorem res_X (V : SmoothRep.{max u v} A G) (n : ℕ) :
    (res V).X n = under (resX V (n + 1)) := rfl

/-- The differential of `res V` is `TopRep.d` on elements, under the identification `res_X`. -/
private theorem res_d_apply (V : SmoothRep.{max u v} A G) (n : ℕ)
    (x : (TopRep.resolutionX (disc V).obj (n + 1)).V) :
    ((res V).d n (n + 1)).hom.hom x = (TopRep.d (disc V).obj (n + 1)).hom x := by
  have h : (res V).d n (n + 1) =
      (equivSmoothDiscreteTopRep A G).inverse.map (resd V (n + 1)) :=
    CochainComplex.of_d (fun n ↦ (equivSmoothDiscreteTopRep A G).inverse.obj (resX V (n + 1)))
      (fun n ↦ (equivSmoothDiscreteTopRep A G).inverse.map (resd V (n + 1))) n
  exact congrArg (fun f : (res V).X n ⟶ (res V).X (n + 1) ↦ f.hom.hom x) h

/-- The augmentation `V ⟶ C(G, V)` of the homogeneous resolution. -/
private noncomputable def resι (V : SmoothRep.{max u v} A G) : V ⟶ (res V).X 0 :=
  (equivSmoothDiscreteTopRep A G).unitIso.hom.app V ≫
    (equivSmoothDiscreteTopRep A G).inverse.map (resd V 0)

/-- The augmentation is `TopRep.d` in degree `0` on elements. This holds by `rfl`: the unit of
`equivSmoothDiscreteTopRep` is the identity on elements, and its inverse keeps the underlying map
of a morphism. -/
private theorem resι_apply (V : SmoothRep.{max u v} A G) (x : V.obj) :
    (resι V).hom.hom x = (TopRep.d (disc V).obj 0).hom x := rfl

omit [CompactSpace G] in
private theorem contract (V : SmoothRep.{max u v} A G) (m : ℕ)
    (F : (TopRep.resolutionX (disc V).obj (m + 1)).V)
    (hF : (TopRep.d (disc V).obj (m + 1)).hom F = 0) :
    ∃ y, (TopRep.d (disc V).obj m).hom y = F := by
  have h : ((TopRep.d (disc V).obj (m + 1)).hom F :
      C(G, (TopRep.resolutionX (disc V).obj (m + 1)).V)) 1 = 0 := by
    rw [hF]
    rfl
  exact ⟨(F : C(G, (TopRep.resolutionX (disc V).obj m).V)) 1,
    (sub_eq_zero.1 ((TopRep.hom_d_succ_apply_apply (disc V).obj m F 1).symm.trans h)).symm⟩

private instance mono_resι (V : SmoothRep.{max u v} A G) : Mono (resι V) :=
  (mono_iff_injective _).2 fun x y h ↦
    congrArg (fun F : C(G, (disc V).obj.V) ↦ F 1)
      ((resι_apply V x).symm.trans (h.trans (resι_apply V y)))

private theorem resι_d (V : SmoothRep.{max u v} A G) : resι V ≫ (res V).d 0 1 = 0 := by
  ext x
  have h : (TopRep.d (disc V).obj 1).hom ((TopRep.d (disc V).obj 0).hom x) = 0 :=
    congrArg (fun f ↦ f.hom x) (TopRep.d_comp_d (disc V).obj 0)
  exact (res_d_apply V 0 ((resι V).hom.hom x)).trans h

private theorem res_exact_zero (V : SmoothRep.{max u v} A G) :
    (ShortComplex.mk (resι V) ((res V).d 0 1) (resι_d V)).Exact := by
  rw [exact_iff_function_exact]
  refine fun x ↦ ⟨fun h ↦ contract V 0 x ((res_d_apply V 0 x).symm.trans h), ?_⟩
  rintro ⟨y, rfl⟩
  exact congrArg (fun f ↦ f.hom.hom y) (resι_d V)

private theorem res_exactAt (V : SmoothRep.{max u v} A G) (j : ℕ) : (res V).ExactAt (j + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 1 + 1) (by simp) (by simp),
    exact_iff_function_exact]
  refine fun x ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := contract V (j + 1) x ((res_d_apply V (j + 1) x).symm.trans h)
    exact ⟨y, (res_d_apply V j y).trans hy⟩
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f ↦ f.hom.hom y) ((res V).d_comp_d j (j + 1) (j + 1 + 1))

/-- The homogeneous cochains of degree `n` are the invariants of the term of `res V` in degree `n`.
The equivalence is the identity: `TopRep.homogeneousCochains` applies the invariants functor to each
term `TopRep.resolutionX (disc V).obj (n + 1)`, and by `res_X` this term has the elements and the
action of `(res V).X n`. All later steps go between the two complexes by this equivalence. -/
private noncomputable def cochainsEquivInvariants (V : SmoothRep.{max u v} A G) (n : ℕ) :
    (TopRep.homogeneousCochains (disc V).obj).X n ≃ₗ[A] ((res V).X n).obj.ρ.invariants :=
  LinearEquiv.refl A ((res V).X n).obj.ρ.invariants

/-- A homogeneous cochain as a morphism from the trivial representation to the resolution. -/
private noncomputable def cochainHom (V : SmoothRep.{max u v} A G) (n : ℕ) :
    (TopRep.homogeneousCochains (disc V).obj).X n ≃ₗ[A]
      (of (trivial A G (ULift.{v} A)) ⟶ (res V).X n) :=
  (cochainsEquivInvariants V n).trans (invariantsEquivTrivialHom ((res V).X n))

private theorem cochainHom_comp_d (V : SmoothRep.{max u v} A G) (n : ℕ)
    (x : (TopRep.homogeneousCochains (disc V).obj).X n) :
    cochainHom V n x ≫ (res V).d n (n + 1) =
      cochainHom V (n + 1) (((TopRep.homogeneousCochains (disc V).obj).d n (n + 1)).hom x) :=
  invariantsEquivTrivialHom_comp _ _ _
    ((res_d_apply V n _).trans (TopRep.homogeneousCochains.d_apply (disc V).obj n x).symm)

/-- The map of homogeneous resolutions induced by a morphism of representations. -/
private noncomputable def resMap {V W : SmoothRep.{max u v} A G} (f : V ⟶ W) : res V ⟶ res W :=
  CochainComplex.ofHom
    (fun n ↦ (equivSmoothDiscreteTopRep A G).inverse.map (X := resX V (n + 1))
      (Y := resX W (n + 1)) (ObjectProperty.homMk (ContinuousCohomology.resolutionMap
        ((equivSmoothDiscreteTopRep A G).functor.map f).hom (n + 1))))
    fun n ↦ by
      ext x
      let φ := ((equivSmoothDiscreteTopRep A G).functor.map f).hom
      have h₁ := res_d_apply W n ((ContinuousCohomology.resolutionMap φ (n + 1)).hom x)
      have h₂ := congrArg (fun h ↦ h.hom x) (ContinuousCohomology.resolutionMap_comp_d φ (n + 1))
      have h₃ := congrArg (ContinuousCohomology.resolutionMap φ (n + 1 + 1)).hom
        (res_d_apply V n x)
      exact (h₁.trans (h₂.trans h₃.symm)).symm

/-- On elements, `resMap f` is `ContinuousCohomology.resolutionMap`, under the identification
`res_X`. This holds by `rfl`, because `CochainComplex.ofHom` takes its components from the given
family. -/
private theorem resMap_f_apply {V W : SmoothRep.{max u v} A G} (f : V ⟶ W) (n : ℕ)
    (x : (TopRep.resolutionX (disc V).obj (n + 1)).V) :
    ((resMap f).f n).hom.hom x = (ContinuousCohomology.resolutionMap
      ((equivSmoothDiscreteTopRep A G).functor.map f).hom (n + 1)).hom x := rfl

private theorem cochainHom_comp_resMap {V W : SmoothRep.{max u v} A G} (f : V ⟶ W) (n : ℕ)
    (x : (TopRep.homogeneousCochains (disc V).obj).X n) :
    cochainHom V n x ≫ (resMap f).f n =
      cochainHom W n ((((ContinuousCohomology.homogeneousCochainsFunctor A G).map
        ((equivSmoothDiscreteTopRep A G).functor.map f).hom).f n).hom x) :=
  -- a map of homogeneous cochains is the restriction of `resolutionMap` to the invariants, by the
  -- definition of `ContinuousCohomology.homogeneousCochainsFunctor`
  invariantsEquivTrivialHom_comp _ _ _ (resMap_f_apply f n x.val)

private theorem resι_comp_resMap {V W : SmoothRep.{max u v} A G} (f : V ⟶ W) :
    resι V ≫ (resMap f).f 0 = f ≫ resι W := by
  ext x
  exact congrArg (fun h ↦ h.hom x) (ContinuousCohomology.resolutionMap_comp_d
    ((equivSmoothDiscreteTopRep A G).functor.map f).hom 0).symm

variable [HasExt.{w} (SmoothRep.{max u v} A G)] (V : SmoothRep.{max u v} A G) (n : ℕ)

/-- The terms of the resolution are acyclic for the trivial representation. -/
private theorem subsingleton_ext_res (j k : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{v} A))) ((res V).X j) (k + 1)) :=
  -- by `res_X`, the term in degree `j` is `C(G, -)` of the term `resX V j`
  subsingleton_ext_trivial_coind₁.{w} (resX V j) k

/-- **Continuous cohomology is `Ext` from the trivial representation.** For a compact
nonarchimedean group `G` and a smooth representation `V` of `G` over `A`, the group `Extⁿ(A, V)` in
smooth representations is the continuous cohomology `Hⁿ(G, V)` of the discrete module `V`. The copy
`ULift A` of `A` places the trivial representation in the universe of `V`. -/
noncomputable def extTrivialEquivContinuousCohomology :
    Ext.{w} (of (trivial A G (ULift.{v} A))) V n ≃ₗ[A]
      continuousCohomology n ((equivSmoothDiscreteTopRep A G).functor.obj V).obj :=
  CochainComplex.extLinearEquivHomologyOfResolution (resι V) (resι_d V) (res_exact_zero V)
    (res_exactAt V) (subsingleton_ext_res V) (TopRep.homogeneousCochains (disc V).obj)
    (cochainHom V) (cochainHom_comp_d V) n

variable {V} {W : SmoothRep.{max u v} A G}

/-- The isomorphism `Extⁿ(A, V) ≃ Hⁿ(G, V)` is natural in `V`. -/
theorem extTrivialEquivContinuousCohomology_comp_mk₀ (f : V ⟶ W)
    (x : Ext.{w} (of (trivial A G (ULift.{v} A))) V n) :
    extTrivialEquivContinuousCohomology W n (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((continuousCohomologyFunctor A G n).map
        ((equivSmoothDiscreteTopRep A G).functor.map f).hom).hom
          (extTrivialEquivContinuousCohomology V n x) :=
  CochainComplex.extLinearEquivHomologyOfResolution_comp_mk₀ (resι V) (resι_d V)
    (res_exact_zero V) (res_exactAt V) (subsingleton_ext_res V)
    (TopRep.homogeneousCochains (disc V).obj) (cochainHom V) (cochainHom_comp_d V)
    (resι W) (resι_d W) (res_exact_zero W) (res_exactAt W) (resι_comp_resMap f)
    (subsingleton_ext_res W) (TopRep.homogeneousCochains (disc W).obj) (cochainHom W)
    (cochainHom_comp_d W) ((ContinuousCohomology.homogeneousCochainsFunctor A G).map
      ((equivSmoothDiscreteTopRep A G).functor.map f).hom) (cochainHom_comp_resMap f) n x

/-- **The isomorphism `Extⁿ(A, V) ≃ Hⁿ(G, V)` in degree zero**: under `H⁰(G, V) ≅ V^G`, the class of
a morphism `f : A ⟶ V` goes to the invariant vector `f 1`. -/
theorem coe_zeroIso_hom_extTrivialEquivContinuousCohomology_mk₀
    (f : of (trivial A G (ULift.{v} A)) ⟶ V) :
    ((ContinuousCohomology.zeroIso ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).hom
      (extTrivialEquivContinuousCohomology.{w} V 0 (Ext.mk₀ f))).val =
        f.hom.hom (⟨1⟩ : ULift.{v} A) := by
  have hf : (f ≫ resι V) ≫ (res V).d 0 (0 + 1) = 0 := by
    rw [Category.assoc, resι_d, comp_zero]
  let x := (cochainHom V 0).symm (f ≫ resι V)
  have hx : cochainHom V 0 x = f ≫ resι V := LinearEquiv.apply_symm_apply _ _
  have hd : ((TopRep.homogeneousCochains (disc V).obj).d 0 (0 + 1)).hom x = 0 :=
    (map_eq_zero_iff (cochainHom V (0 + 1)) (cochainHom V (0 + 1)).injective).1
      ((cochainHom_comp_d V 0 x).symm.trans (by rw [hx, hf]))
  have hz := HomologicalComplex.iCycles_cyclesMkOfEq (TopRep.homogeneousCochains (disc V).obj)
    x (0 + 1) (by simp) hd
  have hv : x.val = (resι V).hom.hom (f.hom.hom (⟨1⟩ : ULift.{v} A)) :=
    coe_invariantsEquivTrivialHom_symm_apply ((res V).X 0) (f ≫ resι V)
  have hE := CochainComplex.extLinearEquivHomologyOfResolution_extMk (resι V) (resι_d V)
    (res_exact_zero V) (res_exactAt V) (subsingleton_ext_res.{w} V)
    (TopRep.homogeneousCochains (disc V).obj) (cochainHom V) (cochainHom_comp_d V) (f ≫ resι V) hf
    _ ((congrArg (cochainHom V 0) hz).trans hx)
  rw [CochainComplex.extMk_comp_ι] at hE
  refine (congrArg (fun y ↦ ((ContinuousCohomology.zeroIso (disc V).obj).hom y).val) hE).trans ?_
  refine (TauCeti.ContinuousCohomology.coe_zeroIso_hom_π (disc V).obj _).trans ?_
  -- the cocycle of `f` is the constant function with value `f 1`, and `zeroIso` evaluates it at `1`
  exact (congrArg (fun y : (TopRep.homogeneousCochains (disc V).obj).X 0 ↦
    (y.val : C(G, (disc V).obj.V)) 1) hz).trans
      (congrArg (fun F : C(G, (disc V).obj.V) ↦ F 1) hv)

end Resolution

section Frobenius

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] (U : OpenSubgroup G) [CompactSpace U]

/-- Restriction of smooth representations of `G` to the open subgroup `U`. -/
private abbrev resOpen : SmoothRep.{max u v} A G ⥤ SmoothRep.{max u v} A (U : Subgroup G) :=
  resFunctor.{max u v} A
    (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ : (U : Subgroup G) →ₜ* G)

private theorem preservesFiniteLimits_cIndFunctor :
    PreservesFiniteLimits (cIndFunctor.{u, v, max u v} A (U : Subgroup G)) :=
  have : LocallyCompactSpace G := (isCompact_iff_compactSpace.2 ‹CompactSpace U›)
    |>.locallyCompactSpace_of_mem_nhds_of_group (U.isOpen.mem_nhds U.one_mem)
  Functor.preservesFiniteLimits_of_preservesHomology _

private theorem preservesFiniteColimits_cIndFunctor :
    PreservesFiniteColimits (cIndFunctor.{u, v, max u v} A (U : Subgroup G)) :=
  have : LocallyCompactSpace G := (isCompact_iff_compactSpace.2 ‹CompactSpace U›)
    |>.locallyCompactSpace_of_mem_nhds_of_group (U.isOpen.mem_nhds U.one_mem)
  Functor.preservesFiniteColimits_of_preservesHomology _

attribute [local instance] preservesFiniteLimits_cIndFunctor preservesFiniteColimits_cIndFunctor

variable [HasExt.{w} (SmoothRep.{max u v} A G)] (V : SmoothRep.{max u v} A G) (n : ℕ)

/-- Frobenius reciprocity on `Ext`: `Extⁿ(A[G ⧸ U], V)` over `G` is `Extⁿ(A, V)` over `U`. -/
private noncomputable def extOfMulActionQuotientEquiv
    [HasExt.{w'} (SmoothRep.{max u v} A (U : Subgroup G))] :
    Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n ≃ₗ[A]
      Ext.{w'} (of (trivial A (U : Subgroup G) (ULift.{v} A))) ((resOpen U).obj V) n :=
  (extLinearEquivOfIso A (cIndTrivialIso A U).symm (Iso.refl V) n).trans
    ((cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extLinearEquiv A)

private theorem extOfMulActionQuotientEquiv_apply
    [HasExt.{w'} (SmoothRep.{max u v} A (U : Subgroup G))]
    (x : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    extOfMulActionQuotientEquiv.{w, w'} U V n x =
      (cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extEquiv
        ((Ext.mk₀ (cIndTrivialIso A U).hom).comp x (zero_add n)) := by
  have h : extLinearEquivOfIso A (cIndTrivialIso A U).symm (Iso.refl V) n x =
      (Ext.mk₀ (cIndTrivialIso A U).hom).comp x (zero_add n) := by
    rw [extLinearEquivOfIso_apply, Iso.refl_hom, Ext.comp_mk₀_id, Iso.symm_inv]
  exact congrArg (cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extEquiv h

/-- Frobenius reciprocity on `Ext` in degree zero. -/
private theorem extOfMulActionQuotientEquiv_mk₀
    [HasExt.{w'} (SmoothRep.{max u v} A (U : Subgroup G))]
    (f : of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) :
    extOfMulActionQuotientEquiv.{w, w'} U V 0 (Ext.mk₀ f) =
      Ext.mk₀ (cIndUnit U.isOpen _ ≫ (resOpen U).map ((cIndTrivialIso A U).hom ≫ f)) := by
  rw [extOfMulActionQuotientEquiv_apply, Ext.mk₀_comp_mk₀, Adjunction.extEquiv_mk₀,
    cIndResAdjunction_homEquiv_apply]

private theorem extOfMulActionQuotientEquiv_comp_mk₀
    [HasExt.{w'} (SmoothRep.{max u v} A (U : Subgroup G))] {W : SmoothRep.{max u v} A G}
    (f : V ⟶ W) (x : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    extOfMulActionQuotientEquiv.{w, w'} U W n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (extOfMulActionQuotientEquiv.{w, w'} U V n x).comp (Ext.mk₀ ((resOpen U).map f))
        (add_zero n) := by
  rw [extOfMulActionQuotientEquiv_apply, extOfMulActionQuotientEquiv_apply,
    ← Ext.comp_assoc_of_third_deg_zero, Adjunction.extEquiv_naturality_right₀]

end Frobenius

section OpenSubgroup

variable {A : Type u} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
  {G : Type v} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  (U : OpenSubgroup G) [CompactSpace U]
  [HasExt.{w} (SmoothRep.{max u v} A G)] (V : SmoothRep.{max u v} A G) (n : ℕ)

/-- **Derived invariants are continuous cohomology.** For a compact open subgroup `U` of a
nonarchimedean group `G` and a smooth representation `V` of `G` over `A`, the group
`Extⁿ(A[G ⧸ U], V)` in smooth representations of `G` is the continuous cohomology `Hⁿ(U, V)` of `U`
with coefficients in the discrete module `V`. -/
noncomputable def extOfMulActionQuotientEquivContinuousCohomology :
    Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n ≃ₗ[A]
      continuousCohomology n ((equivSmoothDiscreteTopRep A (U : Subgroup G)).functor.obj
        ((resFunctor.{max u v} A (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ :
          (U : Subgroup G) →ₜ* G)).obj V)).obj :=
  letI := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
  haveI : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
  (extOfMulActionQuotientEquiv U V n).trans (extTrivialEquivContinuousCohomology _ n)

/-- The isomorphism `Extⁿ(A[G ⧸ U], V) ≃ Hⁿ(U, V)` is natural in `V`. -/
theorem extOfMulActionQuotientEquivContinuousCohomology_comp_mk₀ {V W : SmoothRep.{max u v} A G}
    (f : V ⟶ W) (x : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    extOfMulActionQuotientEquivContinuousCohomology U W n (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((continuousCohomologyFunctor A (U : Subgroup G) n).map
        ((equivSmoothDiscreteTopRep A (U : Subgroup G)).functor.map
          ((resFunctor.{max u v} A (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ :
            (U : Subgroup G) →ₜ* G)).map f)).hom).hom
          (extOfMulActionQuotientEquivContinuousCohomology U V n x) := by
  let := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
  have : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
  exact (congrArg (extTrivialEquivContinuousCohomology _ n)
    (extOfMulActionQuotientEquiv_comp_mk₀ U V n f x)).trans
      (extTrivialEquivContinuousCohomology_comp_mk₀ n _ _)

variable {V} in
/-- **The isomorphism `Extⁿ(A[G ⧸ U], V) ≃ Hⁿ(U, V)` in degree zero**: under `H⁰(U, V) ≅ V^U`, the
class of a morphism `f : A[G ⧸ U] ⟶ V` goes to the value of `f` at the coset `U`. -/
theorem coe_zeroIso_hom_extOfMulActionQuotientEquivContinuousCohomology_mk₀
    (f : of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) :
    ((ContinuousCohomology.zeroIso ((equivSmoothDiscreteTopRep A (U : Subgroup G)).functor.obj
      ((resFunctor.{max u v} A (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ :
        (U : Subgroup G) →ₜ* G)).obj V)).obj).hom
          (extOfMulActionQuotientEquivContinuousCohomology.{w} U V 0 (Ext.mk₀ f))).val =
      f.hom.hom (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) := by
  let := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
  have : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
  refine (congrArg (fun y ↦ ((ContinuousCohomology.zeroIso _).hom
    (extTrivialEquivContinuousCohomology _ 0 y)).val)
      (extOfMulActionQuotientEquiv_mk₀ U V f)).trans ?_
  refine (coe_zeroIso_hom_extTrivialEquivContinuousCohomology_mk₀ _).trans ?_
  -- the composite sends `1` to `f` of the image of the identity-coset vector of `c-Ind_U^G A`
  exact congrArg f.hom.hom ((congrArg (cIndTrivialIso A U).hom.hom.hom
    (cIndUnit_hom_hom_apply U.isOpen (of (trivial A (U : Subgroup G) (ULift.{v} A))) ⟨1⟩)).trans
      (cIndTrivialIso_hom_compactInductionUnit A U ⟨1⟩))

end OpenSubgroup

end TauCeti.SmoothRep
