/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Replacing the coordinates of a restricted product away from a set of indices

Let `S` be a set of indices, possibly infinite. A point `a` of the restricted product of `(G i)`
with respect to `(A i)` and a point `b` of the restricted product over the indices outside `S`
glue to the point with the coordinates of `a` in `S` and those of `b` outside `S`. For fixed `a`
this is a continuous section of the restriction of coordinates to the complement of `S`, for
arbitrary reference sets `A i`.

## Main definitions

* `TauCeti.RestrictedProductAway.glue S a b`: the glued point.

## Main results

* `TauCeti.RestrictedProductAway.continuous_glue`: the glued point depends continuously on the
  coordinates outside `S`.
-/

public section

open Filter Set
open scoped RestrictedProduct

namespace TauCeti.RestrictedProductAway

variable {ι : Type*} {G : ι → Type*} {A : ∀ i, Set (G i)} (S : Set ι)

open Classical in
/-- The point of a restricted product with the coordinates of `a` in `S` and the coordinates of `b`
outside `S`. -/
noncomputable def glue (a : Πʳ i, [G i, A i]) (b : Πʳ i : {i // i ∉ S}, [G i, A i]) :
    Πʳ i, [G i, A i] :=
  ⟨fun i ↦ if h : i ∈ S then a i else b ⟨i, h⟩, by
    refine (a.property.and ((eventually_cofinite.1 b.property).image Subtype.val
      |>.compl_mem_cofinite)).mono fun i hi ↦ ?_
    by_cases h : i ∈ S
    · simp only [dite_eq_left h]
      exact hi.1
    · simp only [dite_eq_right h]
      by_contra hb
      exact hi.2 ⟨⟨i, h⟩, hb, rfl⟩⟩

variable {S}

/-- In `S`, the coordinates of `glue S a b` are those of `a`. -/
@[simp]
theorem glue_apply_of_mem (a : Πʳ i, [G i, A i]) (b : Πʳ i : {i // i ∉ S}, [G i, A i]) {i : ι}
    (hi : i ∈ S) : glue S a b i = a i :=
  dite_eq_left hi

/-- Outside `S`, the coordinates of `glue S a b` are those of `b`. -/
@[simp]
theorem glue_apply_of_notMem (a : Πʳ i, [G i, A i]) (b : Πʳ i : {i // i ∉ S}, [G i, A i]) {i : ι}
    (hi : i ∉ S) : glue S a b i = b ⟨i, hi⟩ :=
  dite_eq_right hi

/-- The point `glue S a b` depends continuously on `b`. -/
@[fun_prop]
theorem continuous_glue [∀ i, TopologicalSpace (G i)] (a : Πʳ i, [G i, A i]) :
    Continuous (glue S a) := by
  refine RestrictedProduct.continuous_dom.2 fun T hT ↦ ?_
  -- On the stage of points integral on `T`, gluing lands in the stage of points integral on `T'`.
  let T' : Set ι := {i | a i ∈ A i} ∩ (Subtype.val '' Tᶜ)ᶜ
  have hT' : cofinite ≤ 𝓟 T' :=
    le_principal_iff.2 <| inter_mem a.property
      (((mem_cofinite.1 (le_principal_iff.1 hT)).image Subtype.val).compl_mem_cofinite)
  let f (b : Πʳ i : {i // i ∉ S}, [G i, A i]_[𝓟 T]) : Πʳ i, [G i, A i]_[𝓟 T'] :=
    ⟨glue S a (RestrictedProduct.inclusion _ _ hT b), eventually_principal.2 fun i hi ↦ by
      by_cases h : i ∈ S
      · rw [glue_apply_of_mem _ _ h]
        exact hi.1
      · have hiT : (⟨i, h⟩ : {i // i ∉ S}) ∈ T := by
          by_contra hiT
          exact hi.2 ⟨_, hiT, rfl⟩
        rw [glue_apply_of_notMem _ _ h]
        exact eventually_principal.1 b.property _ hiT⟩
  have hf : Continuous f := by
    refine RestrictedProduct.continuous_rng_of_principal.2 (continuous_pi fun i ↦ ?_)
    by_cases h : i ∈ S
    · exact continuous_const.congr fun b ↦ (glue_apply_of_mem a _ h).symm
    · exact (RestrictedProduct.continuous_eval (⟨i, h⟩ : {i // i ∉ S})).congr fun b ↦
        (glue_apply_of_notMem a (RestrictedProduct.inclusion _ _ hT b) h).symm
  exact (RestrictedProduct.continuous_inclusion hT').comp hf

end TauCeti.RestrictedProductAway
