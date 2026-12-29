/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CharDensity.Topology
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The line bundle of twisted densities of a real vector bundle

Let `χ : ℝ →*₀ ℝ` be a multiplicative character that is continuous away from zero. The
top-dimensional densities twisted by `χ` (`TauCeti.CharDensity`) on the fibres of a
finite-dimensional real vector bundle form a real line bundle. For `χ = |·|` this is the density
line and for `χ = √|·|` the half-density line. A bundle chart supplies a basis of the original
fibre, and evaluation on that basis is the coordinate of a twisted density. Its transition is
multiplication by the character of the determinant of the reverse vector-bundle transition.

The construction follows the vector-prebundle method of Mathlib's bundle of continuous
linear maps, using the intrinsic pointwise topology of the fibres.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16, Densities.
-/

public section

noncomputable section

open Bundle Set Topology FiberBundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {V : B → Type*} [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)]

namespace Bundle.Trivialization

section Linear

variable {R B F : Type*} [CommRing R] [TopologicalSpace B] [TopologicalSpace F] [AddCommGroup F]
  [Module R F] {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module R (V x)]
  [TopologicalSpace (TotalSpace F V)]

/-- The frames that two linear trivializations pull back from one basis `b` of the model fibre
differ by the determinant of the coordinate change: the determinant in the frame of `e` of the frame
of `e'` is that of the coordinate change from `e'` to `e`. -/
theorem det_map_linearEquivAt_symm (e e' : Trivialization F (π F V)) [e.IsLinear R] [e'.IsLinear R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R F) {x : B}
    (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    (b.map (e.linearEquivAt R x hx.1).symm).det (fun i ↦ e'.symm x (b i)) =
      LinearMap.det ((e'.coordChangeL R e x : F →L[R] F) : F →ₗ[R] F) := by
  have ht : (e.linearEquivAt R x hx.1 : V x → F) ∘ (fun i ↦ e'.symm x (b i)) =
      ((e'.coordChangeL R e x : F →L[R] F) : F →ₗ[R] F) ∘ b := by
    ext i
    simp [Trivialization.coordChangeL_apply _ _ ⟨hx.2, hx.1⟩, Trivialization.linearEquivAt_apply]
  rw [Module.Basis.det_map, LinearEquiv.symm_symm, ht, Module.Basis.det_comp, Module.Basis.det_self,
    mul_one]

/-- Coordinate changes between equal linear trivializations agree. The linearity instances of the
two sides may differ syntactically, which prevents rewriting inside `coordChangeL`. -/
theorem coordChangeL_congr {e₁ e₂ e₁' e₂' : Trivialization F (π F V)} [e₁.IsLinear R]
    [e₂.IsLinear R] [e₁'.IsLinear R] [e₂'.IsLinear R] (h : e₁ = e₂) (h' : e₁' = e₂') (x : B) :
    e₁.coordChangeL R e₁' x = e₂.coordChangeL R e₂' x := by
  subst h h'
  rfl

end Linear

variable (e e' : Trivialization F (π F V)) [e.IsLinear ℝ] [e'.IsLinear ℝ] (χ : ℝ →*₀ ℝ)

open scoped Classical in
/-- Evaluation in the frame of `e`, before the total space of twisted densities receives its
topology. -/
def charDensityPretrivialization :
    Pretrivialization ℝ (π ℝ (fun x ↦ TauCeti.CharDensity χ (V x) (Module.finrank ℝ F))) where
  toFun p := ⟨p.proj, p.snd (fun i ↦ e.symm p.proj (Module.finBasis ℝ F i))⟩
  invFun p := ⟨p.1, if hx : p.1 ∈ e.baseSet then
    ((Module.finBasis ℝ F).map (e.linearEquivAt ℝ p.1 hx).symm).charDensity χ p.2 else 0⟩
  source := Bundle.TotalSpace.proj ⁻¹' e.baseSet
  target := e.baseSet ×ˢ univ
  map_source' := fun _ h ↦ ⟨h, mem_univ _⟩
  map_target' := fun _ h ↦ h.1
  left_inv' := by
    rintro ⟨x, μ⟩ (hx : x ∈ e.baseSet)
    simp only [TotalSpace.mk_inj]
    rw [dite_eq_left hx]
    simpa only [Module.Basis.charDensityEquiv_apply, Module.Basis.charDensityEquiv_symm_apply,
      Module.Basis.coe_map, Function.comp_def, Trivialization.linearEquivAt_symm_apply] using
      (((Module.finBasis ℝ F).map
        (e.linearEquivAt ℝ x hx).symm).charDensityEquiv χ).symm_apply_apply μ
  right_inv' := by
    rintro ⟨x, c⟩ ⟨hx, _⟩
    simp only [Prod.mk_right_inj]
    rw [dite_eq_left hx]
    simpa only [Module.Basis.coe_map, Function.comp_def,
      Trivialization.linearEquivAt_symm_apply] using
      ((Module.finBasis ℝ F).map (e.linearEquivAt ℝ x hx).symm).charDensity_apply_self c
  open_target := e.open_baseSet.prod isOpen_univ
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := (rfl)
  target_eq := (rfl)
  proj_toFun _ _ := (rfl)

instance charDensityPretrivialization_isLinear : (e.charDensityPretrivialization χ).IsLinear ℝ where
  linear _ _ := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp]
theorem charDensityPretrivialization_baseSet :
    (e.charDensityPretrivialization χ).baseSet = e.baseSet := (rfl)

variable {χ}

/-- The coordinate of a twisted density is evaluation on the inverse vector-bundle frame. -/
theorem charDensityPretrivialization_apply
    (p : TotalSpace ℝ (fun x ↦ TauCeti.CharDensity χ (V x) (Module.finrank ℝ F))) :
    e.charDensityPretrivialization χ p =
      (p.proj, p.snd (fun i ↦ e.symm p.proj (Module.finBasis ℝ F i))) := (rfl)

/-- The inverse chart constructs the twisted density with the prescribed coefficient in its
frame. -/
theorem charDensityPretrivialization_symm_apply {x : B} (hx : x ∈ e.baseSet) (c : ℝ) :
    (e.charDensityPretrivialization χ).symm x c =
      ((Module.finBasis ℝ F).map (e.linearEquivAt ℝ x hx).symm).charDensity χ c := by
  let b := (Module.finBasis ℝ F).map (e.linearEquivAt ℝ x hx).symm
  have hc : (e.charDensityPretrivialization χ ⟨x, b.charDensity χ c⟩).2 = c := by
    simpa only [charDensityPretrivialization_apply, b, Module.Basis.coe_map,
      Function.comp_def, Trivialization.linearEquivAt_symm_apply] using b.charDensity_apply_self c
  have h := (e.charDensityPretrivialization χ).symm_apply_apply_mk hx (b.charDensity χ c)
  rw [hc] at h
  exact h

variable (χ) in
/-- Transition functions of twisted densities use the character of the determinant of the reverse
vector transition. -/
def charDensityCoordChange (x : B) : ℝ →L[ℝ] ℝ :=
  χ ((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det • ContinuousLinearMap.id ℝ ℝ

omit [FiniteDimensional ℝ F] in
@[simp]
theorem charDensityCoordChange_apply (x : B) (c : ℝ) :
    e.charDensityCoordChange e' χ x c =
      χ ((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det * c := (rfl)

/-- The determinant expression computes the actual change of coordinates of twisted densities. -/
theorem charDensityCoordChange_eq {x : B} (hx : x ∈ e.baseSet ∩ e'.baseSet) (c : ℝ) :
    e.charDensityCoordChange e' χ x c =
      (e'.charDensityPretrivialization χ ⟨x, (e.charDensityPretrivialization χ).symm x c⟩).2 := by
  rw [charDensityPretrivialization_apply, charDensityPretrivialization_symm_apply e hx.1]
  simp only [Module.Basis.charDensity_apply, charDensityCoordChange_apply,
    e.det_map_linearEquivAt_symm e' (Module.finBasis ℝ F) hx]

variable [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [MemTrivializationAtlas e] [MemTrivializationAtlas e']

omit [FiniteDimensional ℝ F] in
/-- The transitions of twisted densities vary continuously on chart overlaps when the character is
continuous away from zero. -/
theorem continuousOn_charDensityCoordChange (hχ : ContinuousOn χ {0}ᶜ) :
    ContinuousOn (e.charDensityCoordChange e' χ) (e.baseSet ∩ e'.baseSet) := by
  have h := ContinuousLinearMap.continuous_det.comp_continuousOn
    ((continuousOn_coordChange ℝ e' e).mono (Set.inter_comm _ _).subset)
  exact (hχ.comp h fun x _ ↦
    (e'.coordChangeL ℝ e x).toLinearEquiv.isUnit_det'.ne_zero).smul continuousOn_const

end Bundle.Trivialization

namespace TauCeti

/-- The character `|·|` of densities is continuous. -/
instance : Fact (ContinuousOn (absHom : ℝ →*₀ ℝ) {0}ᶜ) := ⟨continuous_abs.continuousOn⟩

namespace CharDensity

variable (χ : ℝ →*₀ ℝ) [Fact (ContinuousOn χ {0}ᶜ)]

/-- The vector prebundle whose charts evaluate twisted densities on the vector-bundle frames. -/
def vectorPrebundle (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (V : B → Type*) [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] :
    VectorPrebundle ℝ ℝ (fun x ↦ CharDensity χ (V x) (Module.finrank ℝ F)) where
  pretrivializationAtlas := {d | ∃ (e : Trivialization F (π F V))
    (_ : MemTrivializationAtlas e), d = e.charDensityPretrivialization χ}
  pretrivialization_linear' := by
    rintro _ ⟨e, he, rfl⟩
    infer_instance
  pretrivializationAt x := (trivializationAt F V x).charDensityPretrivialization χ
  mem_base_pretrivializationAt x := mem_baseSet_trivializationAt F V x
  pretrivialization_mem_atlas x := ⟨trivializationAt F V x, inferInstance, rfl⟩
  exists_coordChange := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    exact ⟨e.charDensityCoordChange e' χ, e.continuousOn_charDensityCoordChange e' Fact.out,
      fun x hx c ↦ e.charDensityCoordChange_eq e' hx c⟩
  totalSpaceMk_isInducing := by
    intro x
    let e := trivializationAt F V x
    let hx := mem_baseSet_trivializationAt F V x
    let b := (Module.finBasis ℝ F).map (e.linearEquivAt ℝ x hx).symm
    have h : IsInducing (fun μ : CharDensity χ (V x) (Module.finrank ℝ F) ↦
        (x, b.charDensityContinuousLinearEquiv χ μ)) :=
      isInducing_const_prod.mpr (b.charDensityContinuousLinearEquiv χ).toHomeomorph.isInducing
    simpa only [Function.comp_def, Trivialization.charDensityPretrivialization_apply,
      Module.Basis.charDensityContinuousLinearEquiv_apply, b, e,
      Module.Basis.coe_map, Function.comp_def,
      Trivialization.linearEquivAt_symm_apply] using h

variable (F V)
variable [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- A pretrivialization belongs to the atlas of twisted densities exactly when it comes from a chart
of the original vector bundle. -/
theorem mem_pretrivializationAtlas_iff
    (d : Pretrivialization ℝ (π ℝ (fun x ↦ CharDensity χ (V x) (Module.finrank ℝ F)))) :
    d ∈ (vectorPrebundle χ F V).pretrivializationAtlas ↔
      ∃ (e : Trivialization F (π F V)) (_ : MemTrivializationAtlas e),
        d = e.charDensityPretrivialization χ := (Iff.rfl)

/-- The topology of the total space of twisted densities, induced by evaluation in bundle frames. -/
instance topologicalSpaceTotalSpace :
    TopologicalSpace (TotalSpace ℝ (fun x ↦ CharDensity χ (V x) (Module.finrank ℝ F))) :=
  (vectorPrebundle χ F V).totalSpaceTopology

/-- The fibres of top-dimensional twisted densities form a real line bundle. -/
instance fiberBundle : FiberBundle ℝ (fun x ↦ CharDensity χ (V x) (Module.finrank ℝ F)) :=
  (vectorPrebundle χ F V).toFiberBundle

/-- The line of twisted densities is a real vector bundle with its pointwise fibre structures. -/
instance vectorBundle : VectorBundle ℝ ℝ (fun x ↦ CharDensity χ (V x) (Module.finrank ℝ F)) :=
  (vectorPrebundle χ F V).toVectorBundle

end CharDensity

end TauCeti

namespace Bundle.Trivialization

variable [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (e e' : Trivialization F (π F V)) [MemTrivializationAtlas e] [MemTrivializationAtlas e']
  (χ : ℝ →*₀ ℝ) [Fact (ContinuousOn χ {0}ᶜ)]

/-- The chart of twisted densities associated with a chart of a finite-dimensional real vector
bundle. -/
def charDensity :
    Trivialization ℝ (π ℝ (fun x ↦ TauCeti.CharDensity χ (V x) (Module.finrank ℝ F))) :=
  (TauCeti.CharDensity.vectorPrebundle χ F V).trivializationOfMemPretrivializationAtlas
    ⟨e, inferInstance, rfl⟩

instance charDensity_memTrivializationAtlas : MemTrivializationAtlas (e.charDensity χ) where
  out := ⟨_, ⟨e, inferInstance, rfl⟩, rfl⟩

@[simp]
theorem charDensity_baseSet : (e.charDensity χ).baseSet = e.baseSet := (rfl)

variable {χ}

/-- The chart of twisted densities reads the value on the inverse model frame. -/
theorem charDensity_apply
    (p : TotalSpace ℝ (fun x ↦ TauCeti.CharDensity χ (V x) (Module.finrank ℝ F))) :
    e.charDensity χ p = (p.proj, p.snd (fun i ↦ e.symm p.proj (Module.finBasis ℝ F i))) :=
  e.charDensityPretrivialization_apply p

/-- The inverse chart of twisted densities has the prescribed coefficient on the inverse model
frame. -/
theorem charDensity_symm_apply {x : B} (hx : x ∈ e.baseSet) (c : ℝ) :
    (e.charDensity χ).symm x c =
      ((Module.finBasis ℝ F).map (e.linearEquivAt ℝ x hx).symm).charDensity χ c :=
  e.charDensityPretrivialization_symm_apply hx c

/-- The native coordinate change of twisted densities is multiplication by the character of the
determinant of the reverse vector-bundle coordinate change. -/
theorem charDensity_coordChangeL {x : B} (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    ((e.charDensity χ).coordChangeL ℝ (e'.charDensity χ) x : ℝ →L[ℝ] ℝ) =
      e.charDensityCoordChange e' χ x := by
  apply ContinuousLinearMap.ext
  intro c
  simp only [ContinuousLinearEquiv.coe_coe]
  rw [Trivialization.coordChangeL_apply]
  · exact (e.charDensityCoordChange_eq e' hx c).symm
  · exact hx

end Bundle.Trivialization

namespace TauCeti.CharDensity

variable [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] (χ : ℝ →*₀ ℝ)
  [Fact (ContinuousOn χ {0}ᶜ)]

/-- The preferred chart of twisted densities is the one of the preferred vector-bundle chart. -/
theorem trivializationAt_eq (x : B) :
    trivializationAt ℝ (fun x ↦ CharDensity χ (V x) (Module.finrank ℝ F)) x =
      (trivializationAt F V x).charDensity χ := (rfl)

end TauCeti.CharDensity
