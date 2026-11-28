/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.LocallyTrivial
public import TauCeti.Topology.VectorBundle.UnitSection
public import TauCeti.Topology.VectorBundle.Section
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Continuous sections of a real line bundle as odd functions

On the unit sphere bundle of a real line bundle, taking the coefficient in the unit vector
gives the odd function `v ↦ ⟪s(π v), v⟫` associated to a continuous section `s`. Conversely, for
an odd continuous function `g`, the vector `g(v) • v` is independent of the choice of the unit
vector over each point and descends through the covering projection. The two constructions
give the linear equivalence `TauCeti.VectorBundle.continuousSectionsOddSphereFunctionsLinearEquiv`.
-/

public section

open Bundle Module Topology

noncomputable section

namespace TauCeti.VectorBundle

universe u

variable {B : Type u} [TopologicalSpace B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type u) [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Continuous real-valued functions on the unit sphere bundle that are odd under fibre negation. -/
def oddSphereFunctions : Submodule ℝ C(sphereBundle F E, ℝ) where
  carrier := {g | ∀ v, g (sphereBundleNeg F E v) = -g v}
  zero_mem' := by simp
  add_mem' hg hh := fun v ↦ by
    simpa only [ContinuousMap.add_apply, neg_add] using congrArg₂ (· + ·) (hg v) (hh v)
  smul_mem' c _ hg := fun v ↦ by
    simpa only [ContinuousMap.smul_apply, smul_neg] using congrArg (c • ·) (hg v)

/-- Membership in the submodule means changing sign under fibre negation. -/
@[simp]
theorem mem_oddSphereFunctions (g : C(sphereBundle F E, ℝ)) :
    g ∈ oddSphereFunctions F E ↔ ∀ v, g (sphereBundleNeg F E v) = -g v := by
  rfl

variable [ContinuousFiberNorm F E]

/-- Take the inner product of a continuous section with the unit vector at each point
of the sphere bundle. -/
def sectionToOddSphereFunction (s : continuousSectionsSubmodule ℝ F E) :
    oddSphereFunctions F E :=
  ⟨⟨fun v ↦ inner ℝ (s.val v.val.proj) v.val.snd,
    Continuous.inner_bundle_of_continuousFiberNorm (𝕜 := ℝ)
      (b := fun v : sphereBundle F E ↦ v.val.proj)
      (v := fun v ↦ s.val v.val.proj) (w := fun v ↦ v.val.snd)
      (((mem_continuousSectionsSubmodule ℝ F E s.val).1 s.property).comp
        ((FiberBundle.continuous_proj F E).comp continuous_subtypeVal))
      continuous_subtypeVal⟩,
    fun v ↦ by
      have h := congrArg (fun p : TotalSpace F E ↦ inner ℝ (s.val p.proj) p.snd)
        (coe_sphereBundleNeg_apply F E v)
      exact h.trans (inner_neg_right _ _)⟩

/-- The odd function associated to a continuous section is its coefficient in the unit vector. -/
@[simp]
theorem sectionToOddSphereFunction_apply (s : continuousSectionsSubmodule ℝ F E)
    (v : sphereBundle F E) :
    (sectionToOddSphereFunction F E s).val v = inner ℝ (s.val v.val.proj) v.val.snd := by
  rfl

private theorem isQuotientMap_sphereBundleProj (hF : finrank ℝ F = 1) :
    IsQuotientMap (sphereBundleProj F E) := by
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  have hnorm := ContinuousFiberNorm.continuous_norm (F := F) (E := E)
  exact (isCoveringMap_sphereBundleProj F E hnorm hF).isQuotientMap
    (sphereBundleProj_surjective F E)

private def scaledUnit (g : oddSphereFunctions F E) : C(sphereBundle F E, TotalSpace F E) :=
  ⟨fun v ↦ TotalSpace.mk' F v.val.proj (g.val v • v.val.snd),
    (continuous_smul ℝ F E).comp (g.val.continuous.prodMk continuous_subtypeVal)⟩

omit [ContinuousFiberNorm F E] in
private theorem scaledUnit_factorsThrough (hF : finrank ℝ F = 1) (g : oddSphereFunctions F E) :
    Function.FactorsThrough (scaledUnit F E g) (sphereBundleProj F E) := by
  intro v w h
  rcases eq_or_eq_sphereBundleNeg_of_sphereBundleProj_eq hF h.symm with rfl | rfl
  · rfl
  · change TotalSpace.mk' F v.val.proj (g.val v • v.val.snd) =
      TotalSpace.mk' F (sphereBundleNeg F E v).val.proj
        (g.val (sphereBundleNeg F E v) • (sphereBundleNeg F E v).val.snd)
    rw [g.property v]
    have h := congrArg (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (-g.val v • p.snd))
      (coe_sphereBundleNeg_apply F E v)
    refine (Eq.trans h ?_).symm
    exact congrArg (TotalSpace.mk' F v.val.proj) (neg_smul_neg (g.val v) v.val.snd)

private def descendedSection (hF : finrank ℝ F = 1) (g : oddSphereFunctions F E) :
    C(B, TotalSpace F E) :=
  (isQuotientMap_sphereBundleProj F E hF).lift (scaledUnit F E g)
    (scaledUnit_factorsThrough F E hF g)

private theorem descendedSection_apply_proj (hF : finrank ℝ F = 1)
    (g : oddSphereFunctions F E) (v : sphereBundle F E) :
    descendedSection F E hF g v.val.proj = scaledUnit F E g v := by
  rw [← sphereBundleProj_apply F E v]
  exact DFunLike.congr_fun ((isQuotientMap_sphereBundleProj F E hF).lift_comp
    (scaledUnit F E g) (scaledUnit_factorsThrough F E hF g)) v

private theorem descendedSection_proj (hF : finrank ℝ F = 1)
    (g : oddSphereFunctions F E) (b : B) : (descendedSection F E hF g b).proj = b := by
  obtain ⟨v, rfl⟩ := (isQuotientMap_sphereBundleProj F E hF).surjective b
  have h := congrArg (TotalSpace.proj (F := F) (E := E)) (descendedSection_apply_proj F E hF g v)
  rw [sphereBundleProj_apply]
  exact h

/-- Descend the continuous vector `g(v) • v` to a section of the real line bundle. -/
def oddSphereFunctionToSection (hF : finrank ℝ F = 1) (g : oddSphereFunctions F E) :
    continuousSectionsSubmodule ℝ F E :=
  ⟨fun b ↦ cast (congrArg E (descendedSection_proj F E hF g b))
      (descendedSection F E hF g b).snd,
    (mem_continuousSectionsSubmodule ℝ F E _).2 <|
      (descendedSection F E hF g).continuous.congr fun b ↦
        (TotalSpace.mk_cast (descendedSection_proj F E hF g b) _).symm⟩

/-- Over a unit vector `v`, the section reconstructed from `g` has value `g(v) • v`. -/
@[simp]
theorem oddSphereFunctionToSection_apply_proj (hF : finrank ℝ F = 1)
    (g : oddSphereFunctions F E) (v : sphereBundle F E) :
    (oddSphereFunctionToSection F E hF g).val v.val.proj = g.val v • v.val.snd := by
  apply TotalSpace.mk_injective (F := F) v.val.proj
  exact (TotalSpace.mk_cast (descendedSection_proj F E hF g v.val.proj) _).trans
    (descendedSection_apply_proj F E hF g v)

/-- Continuous sections of a real line bundle correspond linearly to odd continuous functions
on its unit sphere double cover. -/
def continuousSectionsOddSphereFunctionsLinearEquiv (hF : finrank ℝ F = 1) :
    continuousSectionsSubmodule ℝ F E ≃ₗ[ℝ] oddSphereFunctions F E where
  toFun := sectionToOddSphereFunction F E
  invFun := oddSphereFunctionToSection F E hF
  left_inv s := by
    apply Subtype.ext
    funext b
    obtain ⟨v, rfl⟩ := (isQuotientMap_sphereBundleProj F E hF).surjective b
    rw [sphereBundleProj_apply, oddSphereFunctionToSection_apply_proj]
    exact inner_smul_eq_of_finrank_eq_one F hF (mem_sphereBundle.1 v.property) _
  right_inv g := by
    apply Subtype.ext
    ext v
    change inner ℝ ((oddSphereFunctionToSection F E hF g).val v.val.proj) v.val.snd = g.val v
    rw [oddSphereFunctionToSection_apply_proj, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mem_sphereBundle.1 v.property, one_pow, mul_one]
  map_add' s t := by
    apply Subtype.ext
    ext v
    exact inner_add_left _ _ _
  map_smul' c s := by
    apply Subtype.ext
    ext v
    exact real_inner_smul_left _ _ _

/-- The equivalence sends a continuous section to its inner-product coefficient. -/
@[simp]
theorem continuousSectionsOddSphereFunctionsLinearEquiv_apply (hF : finrank ℝ F = 1)
    (s : continuousSectionsSubmodule ℝ F E) (v : sphereBundle F E) :
    ((continuousSectionsOddSphereFunctionsLinearEquiv F E hF) s).val v =
      inner ℝ (s.val v.val.proj) v.val.snd :=
  sectionToOddSphereFunction_apply F E s v

/-- The inverse recovers the section by scaling the unit vector with the odd function. -/
@[simp]
theorem continuousSectionsOddSphereFunctionsLinearEquiv_symm_apply (hF : finrank ℝ F = 1)
    (g : oddSphereFunctions F E) (v : sphereBundle F E) :
    ((continuousSectionsOddSphereFunctionsLinearEquiv F E hF).symm g).val v.val.proj =
      g.val v • v.val.snd :=
  oddSphereFunctionToSection_apply_proj F E hF g v

end TauCeti.VectorBundle
