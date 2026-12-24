/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

/-!
# Uniformly continuous bilinear maps

A uniformly continuous bilinear map stays uniformly continuous when it is composed with continuous
linear maps from uniform additive groups in both arguments
(`LinearMap.uniformContinuous_compl₁₂`). The two continuous linear maps need not be uniformly
continuous, since the uniformities on their targets need not be compatible with addition.
-/

public section

open Filter Topology Uniformity

/-- If `B : V × W → M` is a uniformly continuous bilinear map to a uniform additive group, then so
is `(v, w) ↦ B (f v) (g w)` for continuous linear maps `f` and `g` from uniform additive groups. -/
theorem LinearMap.uniformContinuous_compl₁₂ {R V W M V' W' : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [UniformSpace V] [AddCommMonoid W] [Module R W] [UniformSpace W]
    [AddCommGroup M] [Module R M] [UniformSpace M] [IsUniformAddGroup M]
    [AddCommGroup V'] [Module R V'] [UniformSpace V'] [IsUniformAddGroup V']
    [AddCommGroup W'] [Module R W'] [UniformSpace W'] [IsUniformAddGroup W']
    {B : V →ₗ[R] W →ₗ[R] M} (hB : UniformContinuous fun p : V × W ↦ B p.1 p.2)
    (f : V' →L[R] V) (g : W' →L[R] W) : UniformContinuous fun p : V' × W' ↦
      B.compl₁₂ (f : V' →ₗ[R] V) (g : W' →ₗ[R] W) p.1 p.2 := by
  rw [UniformContinuous, uniformity_eq_comap_nhds_zero M, tendsto_comap_iff] at hB ⊢
  -- `B` is small if one variable is small, uniformly in the other variable.
  have hl : Tendsto (fun p : V × W ↦ B p.1 p.2) (𝓝 0 ×ˢ ⊤) (𝓝 0) := by
    have h : Tendsto (fun p : V × W ↦ (((0 : V), p.2), p)) (𝓝 0 ×ˢ ⊤) (𝓤 (V × W)) := by
      rw [uniformity_prod_eq_comap_prod, tendsto_comap_iff]
      exact (tendsto_left_nhds_uniformity.comp tendsto_fst).prodMk (tendsto_diag_uniformity _ _)
    simpa [Function.comp_def] using hB.comp h
  have hr : Tendsto (fun p : V × W ↦ B p.1 p.2) (⊤ ×ˢ 𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun p : V × W ↦ ((p.1, (0 : W)), p)) (⊤ ×ˢ 𝓝 0) (𝓤 (V × W)) := by
      rw [uniformity_prod_eq_comap_prod, tendsto_comap_iff]
      exact (tendsto_diag_uniformity _ _).prodMk (tendsto_left_nhds_uniformity.comp tendsto_snd)
    simpa [Function.comp_def] using hB.comp h
  have hd : Tendsto (fun q : (V' × W') × V' × W' ↦ q.2 - q.1) (𝓤 (V' × W')) (𝓝 0) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact tendsto_comap
  have hf : Tendsto (fun q : (V' × W') × V' × W' ↦ f (q.2 - q.1).1) (𝓤 (V' × W')) (𝓝 0) :=
    ((f.continuous.comp continuous_fst).tendsto' 0 0 (by simp)).comp hd
  have hg : Tendsto (fun q : (V' × W') × V' × W' ↦ g (q.2 - q.1).2) (𝓤 (V' × W')) (𝓝 0) :=
    ((g.continuous.comp continuous_snd).tendsto' 0 0 (by simp)).comp hd
  have h := (hl.comp (hf.prodMk (tendsto_top (f := fun q ↦ g q.2.2)))).add
    (hr.comp ((tendsto_top (f := fun q ↦ f q.1.1)).prodMk hg))
  rw [add_zero] at h
  refine h.congr fun q ↦ ?_
  have h₁ := map_sub ((B.compl₁₂ (f : V' →ₗ[R] V) (g : W' →ₗ[R] W)).flip q.2.2) q.2.1 q.1.1
  have h₂ := map_sub (B.compl₁₂ (f : V' →ₗ[R] V) (g : W' →ₗ[R] W) q.1.1) q.2.2 q.1.2
  simp only [LinearMap.flip_apply, LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe] at h₁ h₂
  simp [h₁, h₂]
