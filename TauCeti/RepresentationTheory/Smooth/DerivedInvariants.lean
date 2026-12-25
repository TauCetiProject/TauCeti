/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.DiscreteComparison
import TauCeti.Algebra.Homology.Ext.AcyclicResolution
import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Trivial
import TauCeti.RepresentationTheory.Smooth.Induction.Exact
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

section Trivial

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

/-- Morphisms from the trivial representation on `A` to `W` are the invariant vectors of `W`. -/
private noncomputable def invariantsEquivTrivialHom (W : SmoothRep.{max u v} A G) :
    W.obj.ρ.invariants ≃ₗ[A] (of (trivial A G (ULift.{v} A)) ⟶ W) where
  toFun w := ObjectProperty.homMk <| Rep.ofHom
    ⟨(LinearMap.toSpanSingleton A W.obj w.val) ∘ₗ ULift.moduleEquiv.toLinearMap, fun g ↦ by
      ext a
      simpa using congrArg (a.down • ·) (w.property g).symm⟩
  invFun f := ⟨f.hom.hom ⟨1⟩, fun g ↦
    (Rep.hom_comm_apply f.hom g (⟨1⟩ : ULift.{v} A)).symm.trans (by simp)⟩
  map_add' x y := by
    ext a
    exact smul_add a.down x.val y.val
  map_smul' r x := by
    ext a
    exact smul_comm a.down r x.val
  left_inv x := Subtype.ext (one_smul A x.val)
  right_inv f := by
    ext a
    refine (map_smul f.hom.hom a.down (⟨1⟩ : ULift.{v} A)).symm.trans ?_
    exact congrArg f.hom.hom (ULift.down_injective (mul_one a.down))

private theorem invariantsEquivTrivialHom_comp {W W' : SmoothRep.{max u v} A G}
    (w : W.obj.ρ.invariants) (f : W ⟶ W') (w' : W'.obj.ρ.invariants)
    (h : f.hom.hom w.val = w'.val) :
    invariantsEquivTrivialHom W w ≫ f = invariantsEquivTrivialHom W' w' := by
  ext a
  exact (map_smul f.hom.hom a.down w.val).trans (congrArg (a.down • ·) h)

private theorem projective_trivial_of_subsingleton [SeparatelyContinuousMul G] [Subsingleton G] :
    Projective (of (trivial A G (ULift.{v} A)) : SmoothRep.{max u v} A G) where
  factors {E X} f e he := by
    obtain ⟨m, hm⟩ := (epi_iff_surjective e).1 he (f.hom.hom ⟨1⟩)
    have hm' : m ∈ E.obj.ρ.invariants := fun g ↦ by
      rw [Subsingleton.elim g 1, map_one]
      rfl
    refine ⟨invariantsEquivTrivialHom E ⟨m, hm'⟩, ?_⟩
    rw [invariantsEquivTrivialHom_comp _ e ((invariantsEquivTrivialHom X).symm f) hm,
      LinearEquiv.apply_symm_apply]

end Trivial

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
    projective_trivial_of_subsingleton (A := A) (G := (⊥ : Subgroup G))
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

private theorem subsingleton_ext_of_iso {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    {X Y Y' : C} (e : Y ≅ Y') (n : ℕ) (h : Subsingleton (Ext.{w} X Y' n)) :
    Subsingleton (Ext.{w} X Y n) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    have hx : x.comp (Ext.mk₀ e.hom) (add_zero n) = 0 := Subsingleton.elim _ _
    calc
      x = (x.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv) (add_zero n) := by
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
      _ = 0 := by rw [hx, Ext.zero_comp]

private theorem subsingleton_ext_trivial_coind₁ [HasExt.{w} (SmoothRep.{max u v} A G)]
    (X : SmoothDiscreteTopRep.{u, v, max u v} A G) (n : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{v} A)))
      (under ⟨X.obj.coind₁, X.property.coind₁⟩) (n + 1)) := by
  have : Mono (coindToInd X) := (mono_iff_injective _).2 (injective_coindToInd X)
  have : Epi (coindToInd X) := (epi_iff_surjective _).2 (surjective_coindToInd X)
  have : IsIso (coindToInd X) := isIso_of_mono_of_epi _
  exact subsingleton_ext_of_iso (asIso (coindToInd X)) (n + 1)
    (subsingleton_ext_trivial_indFunctor_bot.{w} _ n)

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

/-- An invariant element of the resolution as a morphism from the trivial representation. -/
private noncomputable def cochainHom (V : SmoothRep.{max u v} A G) (n : ℕ) :
    (TopRep.homogeneousCochains (disc V).obj).X n ≃ₗ[A]
      (of (trivial A G (ULift.{v} A)) ⟶ (res V).X n) :=
  invariantsEquivTrivialHom ((res V).X n)

private theorem cochainHom_comp_d (V : SmoothRep.{max u v} A G) (n : ℕ)
    (x : (TopRep.homogeneousCochains (disc V).obj).X n) :
    cochainHom V n x ≫ (res V).d n (n + 1) =
      cochainHom V (n + 1) (((TopRep.homogeneousCochains (disc V).obj).d n (n + 1)).hom x) :=
  invariantsEquivTrivialHom_comp _ _ _
    ((res_d_apply V n _).trans (TopRep.homogeneousCochains.d_apply (disc V).obj n x).symm)

private theorem cochainHom_iCycles_comp_d (V : SmoothRep.{max u v} A G) (n : ℕ)
    (z : (TopRep.homogeneousCochains (disc V).obj).cycles n) :
    cochainHom V n ((TopRep.homogeneousCochains (disc V).obj).iCycles n z) ≫
      (res V).d n (n + 1) = 0 := by
  rw [cochainHom_comp_d, HomologicalComplex.d_iCycles_apply, map_zero]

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

private theorem resι_comp_resMap {V W : SmoothRep.{max u v} A G} (f : V ⟶ W) :
    resι V ≫ (resMap f).f 0 = f ≫ resι W := by
  ext x
  exact congrArg (fun h ↦ h.hom x) (ContinuousCohomology.resolutionMap_comp_d
    ((equivSmoothDiscreteTopRep A G).functor.map f).hom 0).symm

variable [HasExt.{w} (SmoothRep.{max u v} A G)] (V : SmoothRep.{max u v} A G) (n : ℕ)

/-- The class in `Extⁿ(A, V)` of a homogeneous cocycle. -/
private noncomputable def cyclesToExt :
    (TopRep.homogeneousCochains (disc V).obj).cycles n →ₗ[A]
      Ext.{w} (of (trivial A G (ULift.{v} A))) V n where
  toFun z := (res V).extMk (resι V) (resι_d V) (res_exact_zero V) (res_exactAt V)
    (cochainHom V n ((TopRep.homogeneousCochains (disc V).obj).iCycles n z))
    (cochainHom_iCycles_comp_d V n z)
  map_add' _ _ := by
    simp only [map_add]
    exact (res V).extMk_add _ _ _ _ _ _ _ _
  map_smul' _ x := by
    simp only [map_smul, RingHom.id_apply]
    rw [← Ext.mk₀_id_comp ((res V).extMk _ _ _ _ _ (cochainHom_iCycles_comp_d V n x)),
      ← Ext.smul_comp, ← Ext.mk₀_smul, CochainComplex.mk₀_comp_extMk]
    congr 1
    simp

private theorem cyclesToExt_eq (z : (TopRep.homogeneousCochains (disc V).obj).cycles n)
    (f : of (trivial A G (ULift.{v} A)) ⟶ (res V).X n) (hf : f ≫ (res V).d n (n + 1) = 0)
    (h : cochainHom V n ((TopRep.homogeneousCochains (disc V).obj).iCycles n z) = f) :
    cyclesToExt.{w} V n z =
      (res V).extMk (resι V) (resι_d V) (res_exact_zero V) (res_exactAt V) f hf := by
  subst h
  rfl

/-- The terms of the resolution are acyclic for the trivial representation. -/
private theorem subsingleton_ext_res (j k : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{v} A))) ((res V).X j) (k + 1)) :=
  subsingleton_ext_trivial_coind₁.{w} (resX V j) k

private theorem cyclesToExt_eq_zero_iff
    (z : (TopRep.homogeneousCochains (disc V).obj).cycles n) :
    cyclesToExt.{w} V n z = 0 ↔ (TopRep.homogeneousCochains (disc V).obj).homologyπ n z = 0 := by
  cases n with
  | zero =>
    refine ((res V).extMk_zero_eq_zero_iff _ _ _ _ _ _).trans ?_
    refine (map_eq_zero_iff (cochainHom V 0) (cochainHom V 0).injective).trans ?_
    refine (map_eq_zero_iff ((TopRep.homogeneousCochains (disc V).obj).iCycles 0).hom
      (HomologicalComplex.iCycles_injective _ 0)).trans ?_
    exact (map_eq_zero_iff ((TopRep.homogeneousCochains (disc V).obj).homologyπ 0).hom
      (HomologicalComplex.homologyπ_injective_of_d_eq_zero _ (m := 0) (by simp)
        (HomologicalComplex.shape _ _ _ (by simp)))).symm
  | succ n =>
    refine ((res V).extMk_succ_eq_zero_iff _ _ _ _ (subsingleton_ext_res V) _ _).trans (Iff.trans ?_
      (HomologicalComplex.homologyπ_eq_zero_iff _ _ (CochainComplex.prev_nat_succ n)).symm)
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨x, rfl⟩ := (cochainHom V n).surjective g
      exact ⟨x, HomologicalComplex.iCycles_injective _ _
        ((HomologicalComplex.iCycles_toCycles_apply _ _ _).trans
          ((cochainHom V (n + 1)).injective ((cochainHom_comp_d V n x).symm.trans hg)))⟩
    · rintro ⟨x, rfl⟩
      exact ⟨cochainHom V n x, (cochainHom_comp_d V n x).trans
        (congrArg (cochainHom V (n + 1))
          (HomologicalComplex.iCycles_toCycles_apply _ _ _).symm)⟩

private theorem cyclesToExt_surjective :
    Function.Surjective (cyclesToExt.{w} V n) := by
  intro e
  obtain ⟨f, hf, rfl⟩ := (res V).extMk_surjective (resι V) (resι_d V) (res_exact_zero V)
    (res_exactAt V) (subsingleton_ext_res V) e
  obtain ⟨x, rfl⟩ := (cochainHom V n).surjective f
  have hx : ((TopRep.homogeneousCochains (disc V).obj).d n (n + 1)).hom x = 0 :=
    (map_eq_zero_iff (cochainHom V (n + 1)) (cochainHom V (n + 1)).injective).1
      ((cochainHom_comp_d V n x).symm.trans hf)
  exact ⟨HomologicalComplex.cyclesMkOfEq _ x (n + 1) (by simp) hx, cyclesToExt_eq V n _ _ hf
    (congrArg (cochainHom V n) (HomologicalComplex.iCycles_cyclesMkOfEq _ x _ _ hx))⟩

/-- **Continuous cohomology is `Ext` from the trivial representation.** For a compact
nonarchimedean group `G` and a smooth representation `V` of `G` over `A`, the group `Extⁿ(A, V)` in
smooth representations is the continuous cohomology `Hⁿ(G, V)` of the discrete module `V`. The copy
`ULift A` of `A` places the trivial representation in the universe of `V`. -/
noncomputable def extTrivialEquivContinuousCohomology :
    Ext.{w} (of (trivial A G (ULift.{v} A))) V n ≃ₗ[A]
      continuousCohomology n ((equivSmoothDiscreteTopRep A G).functor.obj V).obj :=
  (LinearEquiv.ofBijective
    ((TopRep.homogeneousCochains (disc V).obj).descHomologyₗ (cyclesToExt.{w} V n)
      fun z ↦ (cyclesToExt_eq_zero_iff V n z).2)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ by
      obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective _ n x
      exact (cyclesToExt_eq_zero_iff V n z).1
        ((HomologicalComplex.descHomologyₗ_π _ _ _ z).symm.trans hx),
    fun e ↦ by
      obtain ⟨z, rfl⟩ := cyclesToExt_surjective V n e
      exact ⟨_, HomologicalComplex.descHomologyₗ_π _ _ _ z⟩⟩).symm

private theorem extTrivialEquivContinuousCohomology_cyclesToExt
    (z : (TopRep.homogeneousCochains (disc V).obj).cycles n) :
    extTrivialEquivContinuousCohomology.{w} V n (cyclesToExt.{w} V n z) =
      (TopRep.homogeneousCochains (disc V).obj).homologyπ n z := by
  apply (extTrivialEquivContinuousCohomology.{w} V n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (HomologicalComplex.descHomologyₗ_π _ _ _ z).symm

variable {V} {W : SmoothRep.{max u v} A G} (f : V ⟶ W)

private theorem cyclesToExt_comp_mk₀ (z : (TopRep.homogeneousCochains (disc V).obj).cycles n) :
    (cyclesToExt.{w} V n z).comp (Ext.mk₀ f) (add_zero n) =
      cyclesToExt.{w} W n (HomologicalComplex.cyclesMap
        ((ContinuousCohomology.homogeneousCochainsFunctor A G).map
          ((equivSmoothDiscreteTopRep A G).functor.map f).hom) n z) := by
  let φ := (ContinuousCohomology.homogeneousCochainsFunctor A G).map
    ((equivSmoothDiscreteTopRep A G).functor.map f).hom
  let c : ((res V).X n).obj.ρ.invariants :=
    (TopRep.homogeneousCochains (disc V).obj).iCycles n z
  let c' : ((res W).X n).obj.ρ.invariants :=
    (TopRep.homogeneousCochains (disc W).obj).iCycles n (HomologicalComplex.cyclesMap φ n z)
  have hc : (φ.f n).hom c = c' :=
    (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) z).symm
  have hv : ((resMap f).f n).hom.hom c.val = c'.val :=
    congrArg (fun y : ((res W).X n).obj.ρ.invariants ↦ y.val) hc
  have h : cochainHom V n c ≫ (resMap f).f n = cochainHom W n c' :=
    invariantsEquivTrivialHom_comp c ((resMap f).f n) c' hv
  exact ((res V).extMk_comp_mk₀ _ _ _ _ (resι W) (resι_d W) (res_exact_zero W) (res_exactAt W)
    (resι_comp_resMap f) _ (cochainHom_iCycles_comp_d V n z)).trans
      (cyclesToExt_eq W n _ _ _ h.symm).symm

/-- The isomorphism `Extⁿ(A, V) ≃ Hⁿ(G, V)` is natural in `V`. -/
theorem extTrivialEquivContinuousCohomology_comp_mk₀
    (x : Ext.{w} (of (trivial A G (ULift.{v} A))) V n) :
    extTrivialEquivContinuousCohomology W n (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((continuousCohomologyFunctor A G n).map
        ((equivSmoothDiscreteTopRep A G).functor.map f).hom).hom
          (extTrivialEquivContinuousCohomology V n x) := by
  obtain ⟨z, rfl⟩ := cyclesToExt_surjective V n x
  rw [cyclesToExt_comp_mk₀, extTrivialEquivContinuousCohomology_cyclesToExt,
    extTrivialEquivContinuousCohomology_cyclesToExt]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    ((ContinuousCohomology.homogeneousCochainsFunctor A G).map
      ((equivSmoothDiscreteTopRep A G).functor.map f).hom) n) z).symm

end Resolution

section Frobenius

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] (U : OpenSubgroup G) [CompactSpace U]

/-- Precomposition with an isomorphism on `Ext`. -/
private noncomputable def precompIso {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {X X' : C}
    (e : X ≅ X') (Y : C) (n : ℕ) : Ext.{w} X' Y n ≃+ Ext.{w} X Y n where
  toFun x := (Ext.mk₀ e.hom).comp x (zero_add n)
  invFun x := (Ext.mk₀ e.inv).comp x (zero_add n)
  left_inv x := (Ext.mk₀_comp_mk₀_assoc _ _ _).trans (by rw [e.inv_hom_id, Ext.mk₀_id_comp])
  right_inv x := (Ext.mk₀_comp_mk₀_assoc _ _ _).trans (by rw [e.hom_inv_id, Ext.mk₀_id_comp])
  map_add' _ _ := Ext.comp_add _ _ _ _

open scoped Pointwise in
private theorem weaklyLocallyCompactSpace_of_openSubgroup (U : OpenSubgroup G)
    [CompactSpace U] : WeaklyLocallyCompactSpace G :=
  ⟨fun x ↦ ⟨x • (U : Set G), (isCompact_iff_compactSpace.2 ‹CompactSpace U›).smul x,
    (U.isOpen.smul x).mem_nhds ⟨1, U.one_mem, by simp⟩⟩⟩

/-- Restriction of smooth representations of `G` to the open subgroup `U`. -/
private abbrev resOpen : SmoothRep.{max u v} A G ⥤ SmoothRep.{max u v} A (U : Subgroup G) :=
  resFunctor.{max u v} A
    (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ : (U : Subgroup G) →ₜ* G)

private theorem preservesFiniteLimits_cIndFunctor :
    PreservesFiniteLimits (cIndFunctor.{u, v, max u v} A (U : Subgroup G)) :=
  have := weaklyLocallyCompactSpace_of_openSubgroup U
  Functor.preservesFiniteLimits_of_preservesHomology _

private theorem preservesFiniteColimits_cIndFunctor :
    PreservesFiniteColimits (cIndFunctor.{u, v, max u v} A (U : Subgroup G)) :=
  have := weaklyLocallyCompactSpace_of_openSubgroup U
  Functor.preservesFiniteColimits_of_preservesHomology _

attribute [local instance] preservesFiniteLimits_cIndFunctor preservesFiniteColimits_cIndFunctor

variable [HasExt.{w} (SmoothRep.{max u v} A G)] (V : SmoothRep.{max u v} A G) (n : ℕ)

/-- Frobenius reciprocity on `Ext`: `Extⁿ(A[G ⧸ U], V)` over `G` is `Extⁿ(A, V)` over `U`. -/
private noncomputable def extOfMulActionQuotientEquiv
    [HasExt.{w'} (SmoothRep.{max u v} A (U : Subgroup G))] :
    Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n ≃ₗ[A]
      Ext.{w'} (of (trivial A (U : Subgroup G) (ULift.{v} A))) ((resOpen U).obj V) n :=
  { (precompIso (cIndTrivialIso A U) V n).trans
      (cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extEquiv with
    map_smul' := fun r x ↦ by
      -- unfold the composite equivalence to state the goal through `Adjunction.extEquiv`
      change (cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extEquiv
          ((Ext.mk₀ (cIndTrivialIso A U).hom).comp (r • x) (zero_add n)) =
        r • (cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extEquiv
          ((Ext.mk₀ (cIndTrivialIso A U).hom).comp x (zero_add n))
      rw [Ext.comp_smul, Adjunction.extEquiv_apply, Adjunction.extEquiv_apply,
        Functor.mapExactFunctor_smul, Ext.comp_smul] }

private theorem extOfMulActionQuotientEquiv_comp_mk₀
    [HasExt.{w'} (SmoothRep.{max u v} A (U : Subgroup G))] {W : SmoothRep.{max u v} A G}
    (f : V ⟶ W) (x : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    extOfMulActionQuotientEquiv.{w, w'} U W n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (extOfMulActionQuotientEquiv.{w, w'} U V n x).comp (Ext.mk₀ ((resOpen U).map f))
        (add_zero n) := by
  -- unfold the composite equivalence to state the goal through `Adjunction.extEquiv`
  change (cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extEquiv
      ((Ext.mk₀ (cIndTrivialIso A U).hom).comp (x.comp (Ext.mk₀ f) (add_zero n)) (zero_add n)) =
    ((cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extEquiv
      ((Ext.mk₀ (cIndTrivialIso A U).hom).comp x (zero_add n))).comp _ _
  rw [← Ext.comp_assoc_of_third_deg_zero, Adjunction.extEquiv_naturality_right₀]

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

end OpenSubgroup

end TauCeti.SmoothRep
