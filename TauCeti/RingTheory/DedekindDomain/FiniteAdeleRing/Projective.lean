/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL

/-!
# Integral projective matrices over the finite adeles

An adelic projective matrix comes from an integral adelic invertible matrix exactly when
its class at each finite place comes from an invertible matrix over the local integer ring
(`mem_projectiveImage_integralGL_iff`).

If the Dedekind domain `R` has trivial class group, a projective matrix over its fraction
field comes from `GLₙ(R)` exactly when its class at every finite place comes from an
invertible matrix over the local integer ring (`mem_projectiveImage_algebraMap_iff`). This
criterion makes the diagonal map from global integral projective right cosets to families
of local integral projective right cosets well defined and injective.
-/

public section

open scoped MatrixGroups
open Matrix ProjGenLinGroup

namespace IsDedekindDomain.FiniteAdeleRing

variable {R L ι : Type*} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
  [IsFractionRing R L] [Fintype ι] [DecidableEq ι]

/-- An adelic projective matrix is in the image of the integral general linear group
exactly when its class at each finite place comes from the local integer ring. -/
theorem mem_projectiveImage_integralGL_iff {g : PGL(ι, FiniteAdeleRing R L)} :
    g ∈ (integralGL L ι).projectiveImage ↔
      ∀ v : HeightOneSpectrum R, ProjGenLinGroup.map (proj L v : _ →+* v.adicCompletion L) g ∈
        (GeneralLinearGroup.map (v.adicCompletionIntegers L).subtype).projectiveImage := by
  obtain ⟨G, rfl⟩ := mk_surjective g
  rw [MonoidHom.mem_projectiveImage]
  constructor
  · rintro ⟨B, hB⟩ v
    rw [← hB, map_mk, ← map_subtype_map_integralProj]
    exact (GeneralLinearGroup.map _).mk_mem_projectiveImage _
  · intro h
    simp only [map_mk] at h
    choose B hB using fun v ↦ (GeneralLinearGroup.map _).mem_projectiveImage.mp (h v)
    have hcenter :
        (ofLocalIntegralGL L ι B)⁻¹ * G ∈ Subgroup.center (GL ι (FiniteAdeleRing R L)) := by
      rw [Subgroup.mem_center_iff]
      intro M
      refine (commute_of_forall_commute_map_proj fun v ↦ ?_).eq
      have hv : GeneralLinearGroup.map (proj L v : _ →+* v.adicCompletion L)
          ((ofLocalIntegralGL L ι B)⁻¹ * G) ∈
            Subgroup.center (GL ι (v.adicCompletion L)) := by
        rw [← mk_eq_one, map_mul, map_inv, map_proj_ofLocalIntegralGL, map_mul, map_inv, hB v,
          inv_mul_cancel]
      exact Subgroup.mem_center_iff.mp hv _
    obtain ⟨C, hC⟩ := ofLocalIntegralGL_mem_range_integralGL B
    refine ⟨C, ?_⟩
    rw [hC]
    exact mk_eq_mk_iff'.mpr ⟨_, hcenter, by simp⟩

end IsDedekindDomain.FiniteAdeleRing

namespace Matrix.ProjGenLinGroup

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Fintype ι] [DecidableEq ι] [Subsingleton (ClassGroup R)]

local notation "A" => FiniteAdeleRing R K
local notation "Γ[" ind "]" => MonoidHom.projectiveImage
  (GeneralLinearGroup.map (n := ind) (algebraMap R K))
local notation "U[" ind "," v "]" => MonoidHom.projectiveImage (GeneralLinearGroup.map (n := ind)
  (ValuationSubring.subtype (HeightOneSpectrum.adicCompletionIntegers K v)))

/-- Over a Dedekind domain with trivial class group, a projective matrix over its fraction field
comes from an integral invertible matrix exactly when it does so at each finite place. -/
theorem mem_projectiveImage_algebraMap_iff {g : PGL(ι, K)} :
    g ∈ Γ[ι] ↔ ∀ v : HeightOneSpectrum R, map (algebraMap K (v.adicCompletion K)) g ∈ U[ι, v] := by
  obtain ⟨G, rfl⟩ := mk_surjective g
  have hlocal :
      (∀ v : HeightOneSpectrum R, map (algebraMap K (v.adicCompletion K)) (mk G) ∈ U[ι, v]) ↔
        map (algebraMap K A) (mk G) ∈ (integralGL K ι).projectiveImage := by
    rw [mem_projectiveImage_integralGL_iff]
    simp only [map_mk, map_proj_map_algebraMap]
  rw [hlocal, map_mk, MonoidHom.mem_projectiveImage, MonoidHom.mem_projectiveImage]
  constructor
  · rintro ⟨B, hB⟩
    rw [← map_mk, ← hB, map_mk]
    obtain ⟨C, hC⟩ := (map_algebraMap_mem_range_integralGL_iff (R := R) (K := K)).mpr ⟨B, rfl⟩
    exact ⟨C, congrArg mk hC⟩
  · rintro ⟨B, hB⟩
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.mp hB
    -- This idele decomposition follows exists_pos_eq_algebraMap_mul_integralAdeles.
    have ha' : a ∈ integralUnits R K ⊔ (unitEmbedding R K).range := by
      rw [← ker_toClassGroup, MonoidHom.mem_ker]
      exact Subsingleton.elim _ _
    obtain ⟨b, hb, _, ⟨u, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp ha'
    rw [← range_units_map_val_eq_integralUnits] at hb
    obtain ⟨ε, rfl⟩ := hb
    have hG : GeneralLinearGroup.map (algebraMap K A) (G * GeneralLinearGroup.scalar ι u⁻¹) ∈
        (integralGL K ι).range := by
      refine ⟨B * GeneralLinearGroup.scalar ι ε, ?_⟩
      have hscalar : integralGL K ι (GeneralLinearGroup.scalar ι ε) =
          GeneralLinearGroup.scalar ι (Units.map (integralAdeles R K).val.toRingHom ε) := by
        rw [integralGL_def, GeneralLinearGroup.map_scalar]
      rw [map_mul, ← mul_assoc, ← hscalar, ← map_mul] at ha
      simp only [map_mul, GeneralLinearGroup.map_scalar, map_inv, unitEmbedding, ← ha,
        mul_inv_cancel_right]
    obtain ⟨C, hC⟩ := map_algebraMap_mem_range_integralGL_iff.mp hG
    exact ⟨C, by rw [hC, map_mul]; simp⟩

end Matrix.ProjGenLinGroup
