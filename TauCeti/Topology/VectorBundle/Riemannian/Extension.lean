/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Analysis.Complex.Tietze
public import TauCeti.Topology.VectorBundle.Riemannian.FiniteDimensional
public import TauCeti.Topology.VectorBundle.SymmetricBilinear
import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Topology.VectorBundle.Extension
import TauCeti.Topology.VectorBundle.Section
import TauCeti.Topology.VectorBundle.Smul

/-!
# Extending continuous Riemannian metrics from a closed set

Extend the symmetric forms as a section of the symmetric bilinear bundle. Positivity holds in
a neighborhood of the closed set, where a cutoff blends the extended form with a given global
metric.
-/

public section

open Bundle Set
open scoped Topology

namespace TauCeti

universe u w

variable {B : Type u} [TopologicalSpace B]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

omit [FiniteDimensional ℝ F] in
/-- A symmetric bilinear section is continuous whenever its underlying bilinear section is. -/
theorem continuous_symmetricBilinearSection_of_coe
    {X : Type*} [TopologicalSpace X] {b : X → B}
    {σ : ∀ x, symmetricBilinearMaps ℝ (V (b x)) ℝ}
    (h : Continuous fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) (b x) (↑(σ x))) :
    Continuous fun x ↦ TotalSpace.mk' (symmetricBilinearMaps ℝ F ℝ)
      (E := fun y ↦ symmetricBilinearMaps ℝ (V y) ℝ) (b x) (σ x) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hc := (FiberBundle.continuousAt_totalSpace (F →L[ℝ] F →L[ℝ] ℝ) _).mp
    (h.continuousAt (x := x))
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hc.1, ?_⟩
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hc.2.congr_of_eventuallyEq ?_)
  let e := trivializationAt F V (b x)
  have hx := mem_baseSet_trivializationAt F V (b x)
  filter_upwards [hc.1.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
  exact coe_trivializationAt_symmetricBilinearMaps_snd hy (σ y)

variable [NormalSpace B] [ParacompactSpace B]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)] [∀ x, T2Space (V x)]

/-- A positive symmetric section on a closed set extends to a continuous Riemannian metric if
a continuous Riemannian metric is already given on the whole bundle. -/
theorem exists_continuousRiemannianMetric_extension
    (g₀ : ContinuousRiemannianMetric F V) {K : Set B} (hK : IsClosed K)
    (σ : ∀ x, symmetricBilinearMaps ℝ (V x) ℝ)
    (hσ : ContinuousOn (fun x ↦ TotalSpace.mk' (symmetricBilinearMaps ℝ F ℝ)
      (E := fun y ↦ symmetricBilinearMaps ℝ (V y) ℝ) x (σ x)) K)
    (hpos : ∀ x ∈ K, ∀ v : V x, v ≠ 0 → 0 < (σ x).val v v) :
    ∃ g : ContinuousRiemannianMetric F V, ∀ x ∈ K, g.inner x = (σ x).val := by
  let Eₛ := fun x ↦ symmetricBilinearMaps ℝ (V x) ℝ
  let Fₛ := symmetricBilinearMaps ℝ F ℝ
  have : TietzeExtension.{u, w} Fₛ := TietzeExtension.of_tvs ℝ
  obtain ⟨τ, hτ, heq⟩ := exists_continuous_section_extension ℝ hK hσ
  have hcτ : Continuous (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (τ x).val) :=
    continuous_totalSpace_coe_symmetricBilinearMaps.comp hτ
  let U : Set B := {x | ∀ v : V x, v ≠ 0 → 0 < (τ x).val v v}
  have hU : IsOpen U := isOpen_setOf_forall_bilinear_bundle_apply_self_pos.preimage hcτ
  have hKU : K ⊆ U := fun x hx v hv ↦ by rw [heq x hx]; exact hpos x hx v hv
  obtain ⟨c, hc₀, hc₁, hc⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK
    (disjoint_left.mpr fun x hx hKx ↦ hx (hKU hKx))
  let baseline : ∀ x, Eₛ x := fun x ↦ ⟨g₀.inner x,
    (mem_symmetricBilinearMaps ℝ (V x) ℝ _).mpr (g₀.symm x)⟩
  have hbase : Continuous (fun x ↦ TotalSpace.mk' Fₛ x (baseline x)) :=
    continuous_symmetricBilinearSection_of_coe g₀.continuous
  let A : ∀ x, Eₛ x := fun x ↦ c x • τ x + (1 - c x) • baseline x
  have hsmul := TauCeti.VectorBundle.continuous_smul ℝ Fₛ (fun x : B ↦ ↥(Eₛ x))
  have hA : Continuous (fun x ↦ TotalSpace.mk' Fₛ x (A x)) :=
    Continuous.add_section ℝ (hsmul.comp (c.continuous.prodMk hτ))
      (hsmul.comp ((continuous_const.sub c.continuous).prodMk hbase))
  have hApos (x : B) (v : V x) (hv : v ≠ 0) : 0 < (A x).val v v := by
    change 0 < c x * (τ x).val v v + (1 - c x) * g₀.inner x v v
    by_cases hzero : c x = 0
    · simpa only [hzero, zero_mul, sub_zero, one_mul, zero_add] using g₀.pos x v hv
    · have hx : x ∈ U := by
        by_contra hx
        exact hzero (hc₀ hx)
      exact add_pos_of_pos_of_nonneg
        (mul_pos (lt_of_le_of_ne (hc x).1 (Ne.symm hzero)) (hx v hv))
        (mul_nonneg (sub_nonneg.mpr (hc x).2) (g₀.pos x v hv).le)
  have hAsymm (x : B) (v w : V x) : (A x).val v w = (A x).val w v :=
    (mem_symmetricBilinearMaps ℝ (V x) ℝ _).mp (A x).property v w
  let R := RiemannianMetric.ofFiniteDimensional (fun x ↦ (A x).val.toBilinForm)
    (fun x ↦ LinearMap.BilinForm.isSymm_def.mpr (hAsymm x)) hApos
  have hR (x : B) : R.inner x = (A x).val := by
    ext v w
    exact RiemannianMetric.ofFiniteDimensional_inner
      (fun x ↦ (A x).val.toBilinForm)
      (fun x ↦ LinearMap.BilinForm.isSymm_def.mpr (hAsymm x)) hApos x v w
  refine ⟨{
    inner := fun x ↦ (A x).val
    symm := hAsymm
    pos := hApos
    isVonNBounded := fun x ↦ by rw [← hR]; exact R.isVonNBounded x
    continuous := continuous_totalSpace_coe_symmetricBilinearMaps.comp hA
  }, fun x hx ↦ ?_⟩
  change (A x).val = (σ x).val
  simp [A, hc₁ hx, heq x hx]

end TauCeti
