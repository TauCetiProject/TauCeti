/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Topology.Grassmannian.Realification.Basic
public import TauCeti.Topology.Grassmannian.Tautological
public import TauCeti.Topology.VectorBundle.Pullback
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.Hom

/-!
# Realification of the finite tautological bundle

Pulling back the real tautological bundle along scalar forgetting gives the underlying
real bundle of the complex tautological bundle. The comparison uses `TauCeti.bundleHomeomorph`
with the fibrewise identification that interleaves the real and imaginary coordinates.
-/

public section

open Bundle

namespace TauCeti
namespace finiteGrassmannian

variable {r N : ℕ}

private theorem map_tautological_restrictScalars (V : finiteGrassmannian ℂ r N) :
    (V.toEuclidean.starProjection.range.restrictScalars ℝ).map
        ((complexEuclideanRealLinearIsometryEquiv N).toContinuousLinearEquiv :
          EuclideanSpace ℂ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * N))) =
      V.realify.toEuclidean.starProjection.range := by
  rw [Submodule.range_starProjection, Submodule.range_starProjection]
  ext x
  obtain ⟨z, rfl⟩ :=
    (complexEuclideanRealLinearIsometryEquiv N).toContinuousLinearEquiv.surjective x
  simp only [Submodule.mem_map_equiv, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    ContinuousLinearEquiv.symm_apply_apply]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Submodule.restrictScalars_mem, mem_toEuclidean, ofLp_complexEuclideanRealLinearIsometryEquiv,
    mem_realify, ContinuousLinearEquiv.symm_apply_apply]

private noncomputable def tautologicalRestrictScalars (V : finiteGrassmannian ℂ r N) :
    Tautological ℂ r N V ≃L[ℝ] V.toEuclidean.starProjection.range.restrictScalars ℝ where
  toLinearEquiv :=
    (V.toEuclidean.starProjection.range.restrictScalarsEquiv ℝ).symm.restrictScalars ℝ
  -- Restricting scalars preserves the underlying subtype and its topology.
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

@[simp] private theorem tautologicalRestrictScalars_apply (V : finiteGrassmannian ℂ r N)
    (v : Tautological ℂ r N V) : (tautologicalRestrictScalars V v).val = v.val := by
  -- The inverse of `Submodule.restrictScalarsEquiv` keeps the ambient vector unchanged.
  rfl

/-- Interleaving coordinates identifies the underlying real vector space of the complex
tautological fibre with the real tautological fibre over the realified plane. -/
noncomputable def realifyTautologicalEquiv (V : finiteGrassmannian ℂ r N) :
    Tautological ℂ r N V ≃L[ℝ] Tautological ℝ (2 * r) (2 * N) V.realify :=
  (tautologicalRestrictScalars V).trans
    ((complexEuclideanRealLinearIsometryEquiv N).toContinuousLinearEquiv.ofSubmodules
      (V.toEuclidean.starProjection.range.restrictScalars ℝ)
      V.realify.toEuclidean.starProjection.range (map_tautological_restrictScalars V))

/-- On ambient vectors the fibre equivalence is the interleaved Euclidean isometry. -/
theorem coe_realifyTautologicalEquiv_apply_eq_complexEuclideanRealLinearIsometryEquiv
    (V : finiteGrassmannian ℂ r N)
    (v : Tautological ℂ r N V) :
    (V.realifyTautologicalEquiv v).val = complexEuclideanRealLinearIsometryEquiv N v.val := by
  simp only [realifyTautologicalEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.ofSubmodules_apply, tautologicalRestrictScalars_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- On ambient vectors the fibre equivalence splits each complex coordinate. -/
@[simp] theorem coe_realifyTautologicalEquiv_apply (V : finiteGrassmannian ℂ r N)
    (v : Tautological ℂ r N V) :
    (V.realifyTautologicalEquiv v).val =
      WithLp.toLp 2 (complexPiEquivRealPi N (WithLp.ofLp v.val)) := by
  rw [coe_realifyTautologicalEquiv_apply_eq_complexEuclideanRealLinearIsometryEquiv,
    ← ofLp_complexEuclideanRealLinearIsometryEquiv, WithLp.toLp_ofLp]

/-- The inverse fibre equivalence recombines each pair of adjacent real coordinates. -/
@[simp] theorem coe_realifyTautologicalEquiv_symm_apply (V : finiteGrassmannian ℂ r N)
    (w : Tautological ℝ (2 * r) (2 * N) V.realify) :
    (V.realifyTautologicalEquiv.symm w).val =
      WithLp.toLp 2 ((complexPiEquivRealPi N).symm (WithLp.ofLp w.val)) := by
  obtain ⟨v, rfl⟩ := V.realifyTautologicalEquiv.surjective w
  simp

noncomputable section

/-- Restrict the complex tautological atlas to real scalars. -/
instance : VectorBundle ℝ (Fin r → ℂ) (Tautological ℂ r N) :=
  VectorBundle.restrictScalars ℝ ℂ (Fin r → ℂ) (Tautological ℂ r N)

/-- Pull back the real tautological atlas along scalar forgetting. -/
instance : FiberBundle (Fin (2 * r) → ℝ)
    ((realify : finiteGrassmannian ℂ r N → _) *ᵖ (Tautological ℝ (2 * r) (2 * N))) :=
  FiberBundle.pullback (⟨realify, continuous_realify⟩ :
    C(finiteGrassmannian ℂ r N, finiteGrassmannian ℝ (2 * r) (2 * N)))

/-- The pulled-back tautological charts are real-linear on the fibres. -/
instance : VectorBundle ℝ (Fin (2 * r) → ℝ)
    ((realify : finiteGrassmannian ℂ r N → _) *ᵖ (Tautological ℝ (2 * r) (2 * N))) :=
  VectorBundle.pullback ℝ (⟨realify, continuous_realify⟩ :
    C(finiteGrassmannian ℂ r N, finiteGrassmannian ℝ (2 * r) (2 * N)))

/-- The real tautological bundle pulls back to the underlying real bundle of the complex
tautological bundle. The homeomorphism fixes the base and is real-linear on each fibre. -/
def realifyTautologicalHomeomorph :
    TotalSpace (Fin r → ℂ) (Tautological ℂ r N) ≃ₜ TotalSpace (Fin (2 * r) → ℝ)
      ((realify : finiteGrassmannian ℂ r N → _) *ᵖ (Tautological ℝ (2 * r) (2 * N))) := by
  refine bundleHomeomorph (E₂ := realify *ᵖ (Tautological ℝ (2 * r) (2 * N)))
    realifyTautologicalEquiv ?_
  have h := (isEmbedding_totalSpace_range (Fin r → ℂ)
    (fun V : finiteGrassmannian ℂ r N ↦ V.toEuclidean.starProjection)).continuous
  refine Pullback.continuous_iff.2 ⟨continuous_fst.comp h, ?_⟩
  apply (isEmbedding_totalSpace_range _ _).continuous_iff.mpr
  refine (continuous_realify.comp (continuous_fst.comp h)).prodMk ?_
  exact ((complexEuclideanRealLinearIsometryEquiv N).continuous.comp
    (continuous_snd.comp h)).congr
      fun p ↦
        (coe_realifyTautologicalEquiv_apply_eq_complexEuclideanRealLinearIsometryEquiv
          p.proj p.snd).symm

/-- The forward bundle comparison acts by coordinate realification in each fibre. -/
@[simp] theorem realifyTautologicalHomeomorph_apply
    (p : TotalSpace (Fin r → ℂ) (Tautological ℂ r N)) :
    realifyTautologicalHomeomorph p =
      TotalSpace.mk' (Fin (2 * r) → ℝ) p.proj (p.proj.realifyTautologicalEquiv p.snd) := by
  unfold realifyTautologicalHomeomorph
  apply bundleHomeomorph_apply

/-- The inverse bundle comparison recovers the complex vector over the same plane. -/
@[simp] theorem realifyTautologicalHomeomorph_symm_apply
    (p : TotalSpace (Fin (2 * r) → ℝ) ((realify : finiteGrassmannian ℂ r N → _) *ᵖ
      (Tautological ℝ (2 * r) (2 * N)))) :
    realifyTautologicalHomeomorph.symm p =
      TotalSpace.mk' (Fin r → ℂ) p.proj (p.proj.realifyTautologicalEquiv.symm p.snd) := by
  unfold realifyTautologicalHomeomorph
  apply bundleHomeomorph_symm_apply

end

end finiteGrassmannian

end TauCeti
