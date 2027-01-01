/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
# Finite algebras over a localization

A finite algebra over a localization has a finite model inside it. The model is obtained
by multiplying module generators by suitable denominators to make them integral.
-/

public section

/-- A finite algebra over a localization is the localization of a finite subalgebra. -/
theorem IsLocalization.exists_finite_subalgebra
    {A K B : Type*} [CommRing A] [CommRing K] [CommRing B]
    [Algebra A K] [Algebra A B] [Algebra K B] [IsScalarTower A K B]
    (U : Submonoid A) [IsLocalization U K] [Module.Finite K B] :
    ∃ C : Subalgebra A B, Module.Finite A C ∧
      IsLocalization (Algebra.algebraMapSubmonoid C U) B := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := B)
  choose d hd using fun b : B ↦
    IsIntegral.exists_multiple_integral_of_isLocalization U b (IsIntegral.of_finite K b)
  let t (b : B) : B := d b • b
  let C := Algebra.adjoin A (t '' (s : Set B))
  have finiteC : Module.Finite A C := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (s.finite_toSet.image t)
    rintro _ ⟨b, _, rfl⟩
    exact hd b
  have clear (z : B) : ∃ v : U, algebraMap A B (v : A) * z ∈ C := by
    have hz : z ∈ Submodule.span K (s : Set B) := by rw [hs]; trivial
    refine Submodule.span_induction
      (p := fun b _ ↦ ∃ v : U, algebraMap A B (v : A) * b ∈ C) ?_ ?_ ?_ ?_ hz
    · intro b hb
      refine ⟨d b, ?_⟩
      have h : t b ∈ C := Algebra.subset_adjoin (Set.mem_image_of_mem t hb)
      simpa only [t, Submonoid.smul_def, Algebra.smul_def] using h
    · exact ⟨1, by simp⟩
    · rintro x y _ _ ⟨u, hx⟩ ⟨v, hy⟩
      refine ⟨u * v, ?_⟩
      rw [Submonoid.coe_mul, map_mul, mul_add]
      have hx' := C.mul_mem (C.algebraMap_mem (v : A)) hx
      have hy' := C.mul_mem (C.algebraMap_mem (u : A)) hy
      rw [show (algebraMap A B (u : A) * algebraMap A B (v : A)) * x =
        algebraMap A B (v : A) * (algebraMap A B (u : A) * x) by ac_rfl, mul_assoc]
      exact C.add_mem hx' hy'
    · rintro c x _ ⟨u, hx⟩
      obtain ⟨⟨a, v⟩, hv⟩ := IsLocalization.surj U c
      have hmap : algebraMap A B (v : A) * algebraMap K B c = algebraMap A B a := by
        rw [IsScalarTower.algebraMap_apply A K B (v : A), ← map_mul, mul_comm, hv,
          ← IsScalarTower.algebraMap_apply]
      refine ⟨v * u, ?_⟩
      rw [Submonoid.coe_mul, map_mul, Algebra.smul_def,
        show (algebraMap A B (v : A) * algebraMap A B (u : A)) *
            (algebraMap K B c * x) =
          algebraMap A B (u : A) * x *
            (algebraMap A B (v : A) * algebraMap K B c) by ac_rfl, hmap]
      exact C.mul_mem hx (C.algebraMap_mem a)
  refine ⟨C, finiteC, ⟨⟨?_, ?_, ?_⟩⟩⟩
  · intro y
    obtain ⟨a, ha, heq⟩ := y.property
    rw [show (y : C) = algebraMap A C a from heq.symm,
      ← IsScalarTower.algebraMap_apply A C B, IsScalarTower.algebraMap_apply A K B]
    exact (IsLocalization.map_units K (⟨a, ha⟩ : U)).map (algebraMap K B)
  · intro z
    obtain ⟨v, hv⟩ := clear z
    refine ⟨(⟨_, hv⟩, ⟨algebraMap A C v, ⟨(v : A), v.property, rfl⟩⟩), ?_⟩
    -- The numerator is a subtype element, so its image is its underlying product.
    change z * algebraMap A B (v : A) = algebraMap A B (v : A) * z
    exact mul_comm _ _
  · intro x y hxy
    exact ⟨1, by simpa only [Submonoid.coe_one, one_mul] using (Subtype.ext hxy : x = y)⟩
