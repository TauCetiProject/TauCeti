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
import TauCeti.Topology.VectorBundle.Riemannian.Existence
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Extending continuous Riemannian metrics from a closed set

A continuous positive definite symmetric form prescribed on a closed subset of the base
of a finite-rank real vector bundle extends to a global continuous Riemannian metric.
The extension agrees exactly with the prescribed form on that subset, so one can globalize a
locally specified metric while retaining its values on the closed region of interest.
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

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

private theorem exists_metric_of_positive_section
    (A : ∀ x, symmetricBilinearMaps ℝ (V x) ℝ)
    (hA : Continuous (fun x ↦ TotalSpace.mk' (symmetricBilinearMaps ℝ F ℝ) x (A x)))
    (hApos : ∀ x (v : V x), v ≠ 0 → 0 < (A x).val v v) :
    ∃ g : ContinuousRiemannianMetric F V, ∀ x, g.inner x = (A x).val := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x ↦ VectorBundle.finiteDimensional ℝ F V x
  let : ∀ x, T2Space (V x) := fun x ↦ FiberBundle.t2Space F V x
  have hAsymm (x : B) (v w : V x) : (A x).val v w = (A x).val w v :=
    (mem_symmetricBilinearMaps ℝ (V x) ℝ _).mp (A x).property v w
  let R := RiemannianMetric.ofFiniteDimensional (fun x ↦ (A x).val.toBilinForm)
    (fun x ↦ LinearMap.BilinForm.isSymm_def.mpr (hAsymm x)) hApos
  have hR (x : B) : R.inner x = (A x).val := by
    ext v w
    exact RiemannianMetric.ofFiniteDimensional_inner
      (fun x ↦ (A x).val.toBilinForm)
      (fun x ↦ LinearMap.BilinForm.isSymm_def.mpr (hAsymm x)) hApos x v w
  exact ⟨{
    inner := fun x ↦ (A x).val
    symm := hAsymm
    pos := hApos
    isVonNBounded := fun x ↦ by rw [← hR]; exact R.isVonNBounded x
    continuous := continuous_totalSpace_coe_symmetricBilinearMaps.comp hA
  }, fun _ ↦ rfl⟩

variable [NormalSpace B] [ParacompactSpace B]

/-- A positive symmetric section on a closed subset of the base extends to a global
continuous Riemannian metric with the prescribed values there. -/
theorem exists_continuousRiemannianMetric_extension
    {K : Set B} (hK : IsClosed K)
    (σ : ∀ x, symmetricBilinearMaps ℝ (V x) ℝ)
    (hσ : ContinuousOn (fun x ↦ TotalSpace.mk' (symmetricBilinearMaps ℝ F ℝ)
      (E := fun y ↦ symmetricBilinearMaps ℝ (V y) ℝ) x (σ x)) K)
    (hpos : ∀ x ∈ K, ∀ v : V x, v ≠ 0 → 0 < (σ x).val v v) :
    ∃ g : ContinuousRiemannianMetric F V, ∀ x ∈ K, g.inner x = (σ x).val := by
  obtain ⟨g₀⟩ := nonempty_continuousRiemannianMetric (F := F) (E := V)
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
    continuous_totalSpace_symmetricBilinearMaps_of_coe g₀.continuous
  let A : ∀ x, Eₛ x := fun x ↦ c x • τ x + (1 - c x) • baseline x
  have hsmul := TauCeti.VectorBundle.continuous_smul ℝ Fₛ (fun x : B ↦ ↥(Eₛ x))
  have hA : Continuous (fun x ↦ TotalSpace.mk' Fₛ x (A x)) :=
    Continuous.add_section ℝ (hsmul.comp (c.continuous.prodMk hτ))
      (hsmul.comp ((continuous_const.sub c.continuous).prodMk hbase))
  have hApos (x : B) (v : V x) (hv : v ≠ 0) : 0 < (A x).val v v := by
    -- Evaluate the sum and scalar multiples of bilinear forms at `(v, v)`.
    simp only [A, baseline, Submodule.coe_add, Submodule.coe_smul,
      add_apply, smul_apply, smul_eq_mul]
    by_cases hzero : c x = 0
    · simpa only [hzero, zero_mul, sub_zero, one_mul, zero_add] using g₀.pos x v hv
    · have hx : x ∈ U := by
        by_contra hx
        exact hzero (hc₀ hx)
      exact add_pos_of_pos_of_nonneg
        (mul_pos (lt_of_le_of_ne (hc x).1 (Ne.symm hzero)) (hx v hv))
        (mul_nonneg (sub_nonneg.mpr (hc x).2) (g₀.pos x v hv).le)
  obtain ⟨g, hg⟩ := exists_metric_of_positive_section A hA hApos
  exact ⟨g, fun x hx ↦ (hg x).trans (by simp [A, hc₁ hx, heq x hx])⟩

/-- A continuous family of positive definite symmetric forms on the fibres over a closed subset
of the base, indexed by the points of the subset, extends to a global continuous Riemannian metric
with the prescribed values there. -/
theorem exists_continuousRiemannianMetric_extension_of_subtype
    {K : Set B} (hK : IsClosed K) {A : ∀ x : K, V x →L[ℝ] V x →L[ℝ] ℝ}
    (hA : Continuous fun x : K ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) (x : B) (A x))
    (hsymm : ∀ (x : K) (v w : V x), A x v w = A x w v)
    (hpos : ∀ (x : K) (v : V x), v ≠ 0 → 0 < A x v v) :
    ∃ g : ContinuousRiemannianMetric F V, ∀ x : K, g.inner x = A x := by
  classical
  let σ : ∀ x : B, symmetricBilinearMaps ℝ (V x) ℝ := fun x ↦
    if hx : x ∈ K then ⟨A ⟨x, hx⟩, (mem_symmetricBilinearMaps ℝ _ ℝ _).2 (hsymm ⟨x, hx⟩)⟩ else 0
  have hσ (x : K) : (σ x).val = A x := by simp [σ]
  have hσcont : ContinuousOn (fun x ↦ TotalSpace.mk' (symmetricBilinearMaps ℝ F ℝ)
      (E := fun y ↦ symmetricBilinearMaps ℝ (V y) ℝ) x (σ x)) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_totalSpace_symmetricBilinearMaps_of_coe (by simpa only [hσ] using hA)
  obtain ⟨g, hg⟩ := exists_continuousRiemannianMetric_extension hK σ hσcont
    fun x hx v hv ↦ by rw [hσ ⟨x, hx⟩]; exact hpos ⟨x, hx⟩ v hv
  exact ⟨g, fun x ↦ (hg x x.property).trans (hσ x)⟩

end TauCeti
