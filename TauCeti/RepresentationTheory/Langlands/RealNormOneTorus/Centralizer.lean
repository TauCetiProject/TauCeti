/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.EnhancementGroup
public import TauCeti.RepresentationTheory.Langlands.RealNormOneTorus.Basic
import Mathlib.Analysis.Complex.Convex

/-!
# Centralizers for the real norm-one torus

The dual torus centralizing a parameter over the real Weil group consists of the
two signs. Both are central in the whole L-group, so the enhancement group is trivial.
The latter conclusion even holds for maps projecting into the complex Weil subgroup,
since then the entire connected dual torus centralizes the image.
-/

public section

open SemidirectProduct TauCeti.ClassFieldTheory.WeilGroupReal

namespace TauCeti.Langlands.RealNormOneTorus

/-- A subset acts trivially on the dual torus or fixes exactly its two-torsion. -/
theorem inl_mem_centralizer_iff (s : Set WeilLGroup) (z : ℂˣ) :
    inl z ∈ Subgroup.centralizer s ↔ (∀ x ∈ s, x.right ∈ includeComplex.range) ∨ z ^ 2 = 1 := by
  simp only [Subgroup.mem_centralizer_iff, ← commute_iff_eq, commute_inl_iff, forall_or_right]

/-- As soon as the projection meets the nonidentity Galois coset, the centralizer
in the dual torus consists of the two signs. -/
theorem comap_centralizer_inl_eq_pair {s : Set WeilLGroup}
    (hs : ∃ x ∈ s, x.right ∉ includeComplex.range) :
    ↑((Subgroup.centralizer s).comap inl) = ({1, -1} : Set ℂˣ) := by
  obtain ⟨x, hx, h⟩ := hs
  ext z
  rw [SetLike.mem_coe, Subgroup.mem_comap, inl_mem_centralizer_iff,
    or_iff_right (fun ha ↦ h (ha x hx)), Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have e := congrArg Units.val hz
    rw [Units.val_pow_eq_pow_val, Units.val_one, sq_eq_one_iff] at e
    exact e.imp Units.ext Units.ext
  · rintro (rfl | rfl) <;> simp

/-- The enhancement group for the real norm-one torus is trivial for every source group. -/
theorem subsingleton_enhancementGroup {D : Type*} [Group D] (ψ : D →* WeilLGroup) :
    Subsingleton (ψ.EnhancementGroup rightHom) := by
  by_cases h : ∀ x ∈ Set.range ψ, x.right ∈ includeComplex.range
  · have he : Subgroup.centralizer (Set.range ψ) ⊓ rightHom.ker =
        (inl : ℂˣ →* WeilLGroup).range := by
      rw [← range_inl_eq_ker_rightHom, inf_eq_right]
      rintro _ ⟨z, rfl⟩
      exact (inl_mem_centralizer_iff _ _).mpr (.inl h)
    have : PreconnectedSpace ↥(Subgroup.centralizer (Set.range ψ) ⊓ rightHom.ker) := by
      rw [he]
      exact isPreconnected_iff_preconnectedSpace.mp
        (isPreconnected_range (continuous_inl : Continuous (inl : ℂˣ → WeilLGroup)))
    infer_instance
  · rw [QuotientGroup.subsingleton_iff, eq_top_iff]
    intro x _
    apply MonoidHom.mem_enhancementKernel_of_mem_center
    obtain ⟨y, hy, hy'⟩ := x
    rw [← range_inl_eq_ker_rightHom] at hy'
    obtain ⟨z, rfl⟩ := hy'
    have hz := ((inl_mem_centralizer_iff _ _).mp hy).resolve_left h
    exact Subgroup.mem_center_iff.mpr fun g ↦ ((commute_inl_iff g z).mpr (.inr hz)).eq

end TauCeti.Langlands.RealNormOneTorus
