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

The projective image of the integral adelic general linear group is characterized by its
local components. An adelic representative of an integral projective class at every place
needs scalar corrections only at the finitely many places where it is not already integral.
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
    have hbad : bad.Finite := eventually_map_proj_mem_range G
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
