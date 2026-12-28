/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.HalfDensity.Topology
public import TauCeti.Topology.VectorBundle.Density
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The half-density line of a real vector bundle

The top-dimensional half-densities on the fibres of a finite-dimensional real vector bundle form a
real line bundle, the positive square root of its density line
(`TauCeti.Topology.VectorBundle.Density`). A bundle chart supplies a basis of the original fibre,
and evaluation on that basis is the half-density coordinate. Its transition is multiplication by
the square root of the absolute determinant of the reverse vector-bundle transition.

The line bundle is built as a vector prebundle, as the density line is, using the intrinsic
pointwise topology of the half-density fibres. The product of two sections is read in these charts
as the product of their coordinates (`Bundle.Trivialization.density_mul`).

## References

* W. Graham, D. A. Vogan, Jr.,
  [*Geometric quantization for nilpotent coadjoint orbits*](https://math.mit.edu/~dav/quant.pdf),
  Definition 5.5.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992.
-/

public section

noncomputable section

open Bundle Set Topology FiberBundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {V : B → Type*} [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)]

namespace Bundle.Trivialization

variable (e e' : Trivialization F (π F V)) [e.IsLinear ℝ] [e'.IsLinear ℝ]

open scoped Classical in
/-- Evaluation in the frame of `e`, before the half-density total space receives its topology. -/
def halfDensityPretrivialization :
    Pretrivialization ℝ (π ℝ (fun x ↦ TauCeti.HalfDensity (V x) (Module.finrank ℝ F))) where
  toFun p := ⟨p.proj, p.snd (fun i ↦ e.symm p.proj (Module.finBasis ℝ F i))⟩
  invFun p := ⟨p.1, if hx : p.1 ∈ e.baseSet then
    ((Module.finBasis ℝ F).map (e.linearEquivAt ℝ p.1 hx).symm).halfDensity p.2 else 0⟩
  source := Bundle.TotalSpace.proj ⁻¹' e.baseSet
  target := e.baseSet ×ˢ univ
  map_source' := fun _ h ↦ ⟨h, mem_univ _⟩
  map_target' := fun _ h ↦ h.1
  left_inv' := by
    rintro ⟨x, μ⟩ (hx : x ∈ e.baseSet)
    simp only [TotalSpace.mk_inj]
    rw [dite_eq_left hx]
    simpa only [Module.Basis.halfDensityEquiv_apply, Module.Basis.halfDensityEquiv_symm_apply,
      Module.Basis.coe_map, Function.comp_def, Trivialization.linearEquivAt_symm_apply] using
      ((Module.finBasis ℝ F).map
        (e.linearEquivAt ℝ x hx).symm).halfDensityEquiv.symm_apply_apply μ
  right_inv' := by
    rintro ⟨x, c⟩ ⟨hx, _⟩
    simp only [Prod.mk_right_inj]
    rw [dite_eq_left hx]
    simpa only [Module.Basis.coe_map, Function.comp_def,
      Trivialization.linearEquivAt_symm_apply] using
      ((Module.finBasis ℝ F).map (e.linearEquivAt ℝ x hx).symm).halfDensity_apply_self c
  open_target := e.open_baseSet.prod isOpen_univ
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := (rfl)
  target_eq := (rfl)
  proj_toFun _ _ := (rfl)

instance halfDensityPretrivialization_isLinear : e.halfDensityPretrivialization.IsLinear ℝ where
  linear _ _ := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp]
theorem halfDensityPretrivialization_baseSet :
    e.halfDensityPretrivialization.baseSet = e.baseSet := (rfl)

/-- A half-density coordinate is evaluation on the inverse vector-bundle frame. -/
theorem halfDensityPretrivialization_apply
    (p : TotalSpace ℝ (fun x ↦ TauCeti.HalfDensity (V x) (Module.finrank ℝ F))) :
    e.halfDensityPretrivialization p =
      (p.proj, p.snd (fun i ↦ e.symm p.proj (Module.finBasis ℝ F i))) := (rfl)

/-- The inverse chart constructs the half-density with the prescribed coefficient in its frame. -/
theorem halfDensityPretrivialization_symm_apply {x : B} (hx : x ∈ e.baseSet) (c : ℝ) :
    e.halfDensityPretrivialization.symm x c =
      ((Module.finBasis ℝ F).map (e.linearEquivAt ℝ x hx).symm).halfDensity c := by
  let b := (Module.finBasis ℝ F).map (e.linearEquivAt ℝ x hx).symm
  have hc : (e.halfDensityPretrivialization ⟨x, b.halfDensity c⟩).2 = c := by
    simpa only [halfDensityPretrivialization_apply, b, Module.Basis.coe_map,
      Function.comp_def, Trivialization.linearEquivAt_symm_apply] using b.halfDensity_apply_self c
  have h := e.halfDensityPretrivialization.symm_apply_apply_mk hx (b.halfDensity c)
  rw [hc] at h
  exact h

/-- Half-density transition functions use the square root of the absolute determinant of the reverse
vector transition. -/
def halfDensityCoordChange (x : B) : ℝ →L[ℝ] ℝ :=
  √|((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det| •
    ContinuousLinearMap.id ℝ ℝ

omit [FiniteDimensional ℝ F] in
@[simp]
theorem halfDensityCoordChange_apply (x : B) (c : ℝ) :
    e.halfDensityCoordChange e' x c =
      √|((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det| * c := (rfl)

/-- The determinant expression computes the actual change of half-density coordinates. -/
theorem halfDensityCoordChange_eq {x : B} (hx : x ∈ e.baseSet ∩ e'.baseSet) (c : ℝ) :
    e.halfDensityCoordChange e' x c =
      (e'.halfDensityPretrivialization ⟨x, e.halfDensityPretrivialization.symm x c⟩).2 := by
  rw [halfDensityPretrivialization_apply, halfDensityPretrivialization_symm_apply e hx.1]
  simp only [Module.Basis.halfDensity_apply, halfDensityCoordChange_apply,
    Module.Basis.det_map]
  have ht : (e.linearEquivAt ℝ x hx.1 : V x → F) ∘
      (fun i ↦ e'.symm x (Module.finBasis ℝ F i)) =
      ((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F) ∘ Module.finBasis ℝ F := by
    ext i
    simp [Trivialization.coordChangeL_apply _ _ ⟨hx.2, hx.1⟩,
      Trivialization.linearEquivAt_apply]
  simp only [LinearEquiv.symm_symm]
  rw [ht, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

variable [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [MemTrivializationAtlas e] [MemTrivializationAtlas e']

omit [FiniteDimensional ℝ F] in
/-- Square roots of absolute-determinant transitions vary continuously on chart overlaps. -/
theorem continuousOn_halfDensityCoordChange :
    ContinuousOn (e.halfDensityCoordChange e') (e.baseSet ∩ e'.baseSet) := by
  have h := ContinuousLinearMap.continuous_det.comp_continuousOn
    (continuousOn_coordChange ℝ e' e)
  exact (h.abs.sqrt.smul continuousOn_const).mono (by intro x hx; exact ⟨hx.2, hx.1⟩)

end Bundle.Trivialization

namespace TauCeti.HalfDensity

/-- The vector prebundle whose charts evaluate half-densities on the vector-bundle frames. -/
def vectorPrebundle (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (V : B → Type*) [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] :
    VectorPrebundle ℝ ℝ (fun x ↦ HalfDensity (V x) (Module.finrank ℝ F)) where
  pretrivializationAtlas := {d | ∃ (e : Trivialization F (π F V))
    (_ : MemTrivializationAtlas e), d = e.halfDensityPretrivialization}
  pretrivialization_linear' := by
    rintro _ ⟨e, he, rfl⟩
    infer_instance
  pretrivializationAt x := (trivializationAt F V x).halfDensityPretrivialization
  mem_base_pretrivializationAt x := mem_baseSet_trivializationAt F V x
  pretrivialization_mem_atlas x := ⟨trivializationAt F V x, inferInstance, rfl⟩
  exists_coordChange := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    exact ⟨e.halfDensityCoordChange e', e.continuousOn_halfDensityCoordChange e',
      fun x hx c ↦ e.halfDensityCoordChange_eq e' hx c⟩
  totalSpaceMk_isInducing := by
    intro x
    let e := trivializationAt F V x
    let hx := mem_baseSet_trivializationAt F V x
    let b := (Module.finBasis ℝ F).map (e.linearEquivAt ℝ x hx).symm
    have h : IsInducing (fun μ : HalfDensity (V x) (Module.finrank ℝ F) ↦
        (x, b.halfDensityContinuousLinearEquiv μ)) :=
      isInducing_const_prod.mpr b.halfDensityContinuousLinearEquiv.toHomeomorph.isInducing
    simpa only [Function.comp_def, Trivialization.halfDensityPretrivialization_apply,
      Module.Basis.halfDensityContinuousLinearEquiv_apply, b, e,
      Module.Basis.coe_map, Function.comp_def,
      Trivialization.linearEquivAt_symm_apply] using h

variable (F V) [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- A pretrivialization belongs to the half-density atlas exactly when it comes from a chart
of the original vector bundle. -/
theorem mem_pretrivializationAtlas_iff
    (d : Pretrivialization ℝ (π ℝ (fun x ↦ HalfDensity (V x) (Module.finrank ℝ F)))) :
    d ∈ (vectorPrebundle F V).pretrivializationAtlas ↔
      ∃ (e : Trivialization F (π F V)) (_ : MemTrivializationAtlas e),
        d = e.halfDensityPretrivialization := (Iff.rfl)

/-- The half-density total space topology, induced by evaluation in bundle frames. -/
instance topologicalSpaceTotalSpace :
    TopologicalSpace (TotalSpace ℝ (fun x ↦ HalfDensity (V x) (Module.finrank ℝ F))) :=
  (vectorPrebundle F V).totalSpaceTopology

/-- Top-dimensional half-density fibres form a real line bundle. -/
instance fiberBundle : FiberBundle ℝ (fun x ↦ HalfDensity (V x) (Module.finrank ℝ F)) :=
  (vectorPrebundle F V).toFiberBundle

/-- The half-density line is a real vector bundle with its pointwise fibre structures. -/
instance vectorBundle : VectorBundle ℝ ℝ (fun x ↦ HalfDensity (V x) (Module.finrank ℝ F)) :=
  (vectorPrebundle F V).toVectorBundle

end TauCeti.HalfDensity

namespace Bundle.Trivialization

variable [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (e e' : Trivialization F (π F V)) [MemTrivializationAtlas e] [MemTrivializationAtlas e']

/-- The half-density chart associated with a chart of a finite-dimensional real vector bundle. -/
def halfDensity :
    Trivialization ℝ (π ℝ (fun x ↦ TauCeti.HalfDensity (V x) (Module.finrank ℝ F))) :=
  (TauCeti.HalfDensity.vectorPrebundle F V).trivializationOfMemPretrivializationAtlas
    ⟨e, inferInstance, rfl⟩

instance halfDensity_memTrivializationAtlas : MemTrivializationAtlas e.halfDensity where
  out := ⟨_, ⟨e, inferInstance, rfl⟩, rfl⟩

@[simp]
theorem halfDensity_baseSet : e.halfDensity.baseSet = e.baseSet := (rfl)

/-- The half-density chart reads the value on the inverse model frame. -/
theorem halfDensity_apply
    (p : TotalSpace ℝ (fun x ↦ TauCeti.HalfDensity (V x) (Module.finrank ℝ F))) :
    e.halfDensity p = (p.proj, p.snd (fun i ↦ e.symm p.proj (Module.finBasis ℝ F i))) :=
  e.halfDensityPretrivialization_apply p

/-- The inverse half-density chart has the prescribed coefficient on the inverse model frame. -/
theorem halfDensity_symm_apply {x : B} (hx : x ∈ e.baseSet) (c : ℝ) :
    e.halfDensity.symm x c =
      ((Module.finBasis ℝ F).map (e.linearEquivAt ℝ x hx).symm).halfDensity c :=
  e.halfDensityPretrivialization_symm_apply hx c

/-- The native half-density coordinate change is multiplication by the square root of the absolute
determinant of the reverse vector-bundle coordinate change. -/
theorem halfDensity_coordChangeL {x : B} (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    (e.halfDensity.coordChangeL ℝ e'.halfDensity x : ℝ →L[ℝ] ℝ) =
      e.halfDensityCoordChange e' x := by
  apply ContinuousLinearMap.ext
  intro c
  simp only [ContinuousLinearEquiv.coe_coe]
  rw [Trivialization.coordChangeL_apply]
  · exact (e.halfDensityCoordChange_eq e' hx c).symm
  · exact hx

/-- The product of two half-densities has the product of their half-density coordinates as its
density coordinate. -/
theorem density_mul {x : B} (μ ν : TauCeti.HalfDensity (V x) (Module.finrank ℝ F)) :
    (e.density ⟨x, TauCeti.HalfDensity.mul μ ν⟩).2 =
      (e.halfDensity ⟨x, μ⟩).2 * (e.halfDensity ⟨x, ν⟩).2 := by
  rw [density_apply, halfDensity_apply, halfDensity_apply]
  exact TauCeti.HalfDensity.mul_apply μ ν _

end Bundle.Trivialization

namespace TauCeti.HalfDensity

variable [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- The preferred half-density chart is the half-density chart of the preferred vector-bundle
chart. -/
theorem trivializationAt_eq (x : B) :
    trivializationAt ℝ (fun x ↦ HalfDensity (V x) (Module.finrank ℝ F)) x =
      (trivializationAt F V x).halfDensity := (rfl)

end TauCeti.HalfDensity
