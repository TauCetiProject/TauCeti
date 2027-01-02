/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Integral projective matrices over the finite adeles

The projective image of the integral adelic general linear group is characterized by its
local components. An adelic representative of an integral projective class at every place
needs scalar corrections only at the finitely many places where it is not already integral.
When the class group is trivial, a principal factor of the resulting finite idele gives a
single scalar correction for a projective matrix over the fraction field.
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
    classical
    simp only [map_mk] at h
    let bad : Set (HeightOneSpectrum R) :=
      {v | GeneralLinearGroup.map (proj L v : _ →+* v.adicCompletion L) G ∉
        (GeneralLinearGroup.map (v.adicCompletionIntegers L).subtype).range}
    have hbad : bad.Finite := Filter.eventually_cofinite.mp (eventually_map_proj_mem_range G)
    have hu (v : bad) : ∃ t : (v.val.adicCompletion L)ˣ,
        GeneralLinearGroup.map (proj L v.val : _ →+* v.val.adicCompletion L) G *
          GeneralLinearGroup.scalar ι t ∈
          (GeneralLinearGroup.map (v.val.adicCompletionIntegers L).subtype).range := by
      obtain ⟨B, hB⟩ := (GeneralLinearGroup.map _).mem_projectiveImage.mp (h v)
      obtain ⟨t, ht⟩ := mk_eq_mk_iff.mp hB.symm
      exact ⟨t, B, ht.symm⟩
    choose t ht using hu
    let a := extendByOneUnits hbad (MulEquiv.piUnits.symm t)
    have hG : G * GeneralLinearGroup.scalar ι a ∈ (integralGL L ι).range := by
      rw [mem_range_integralGL_iff_forall_place]
      intro v
      rw [map_mul, GeneralLinearGroup.map_scalar]
      have hproj : Units.map (proj L v : FiniteAdeleRing R L →+* v.adicCompletion L).toMonoidHom a =
          unitsProj L v a :=
        Units.ext ((proj_apply _ _).trans (coe_unitsProj_apply v a).symm)
      -- The ring projection and the finite idele projection use different coercions.
      erw [hproj]
      by_cases hv : v ∈ bad
      · have ha : unitsProj L v a = t ⟨v, hv⟩ := by
          apply Units.ext
          rw [coe_unitsProj_apply, extendByOneUnits_apply_of_mem hbad _ hv]
          exact MulEquiv.val_piUnits_symm_apply _ _
        rw [ha]
        exact ht ⟨v, hv⟩
      · have ha : unitsProj L v a = 1 := unitsProj_extendByOneUnits_of_notMem hbad _ hv
        simpa only [ha, map_one, mul_one] using (not_not.mp hv)
    obtain ⟨B, hB⟩ := hG
    exact ⟨B, mk_eq_mk_iff.mpr ⟨a⁻¹, by simp [hB, mul_assoc]⟩⟩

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
