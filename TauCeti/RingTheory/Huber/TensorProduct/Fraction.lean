/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TensorProduct.Completion

/-!
# Fractions in the completed tensor product

Let `B` and `C` be topological rings over `A`, along adic structure maps. Suppose that the
elements of `C` which are fractions `a / s` with `a s : A` and `s` a unit of `C` are dense in `C`.
Then the elements of `B ⊗̂_A C` which are fractions of elements of `B` are dense.

## Main definitions

* `TauCeti.Huber.CompletedTensor.denominators`: the images in `B` of the elements of `A` that are
  units in `C`.
* `TauCeti.Huber.CompletedTensor.fractionHom`: the map from the localization of `B` at these
  elements to `B ⊗̂_A C`.

## Main results

Suppose that the fractions of elements of `A` are dense in `C`.

* `TauCeti.Huber.CompletedTensor.denseRange_fractionHom`: the map `fractionHom` has dense range.
* `TauCeti.Huber.CompletedTensor.dense_setOf_mul_inl_eq`: the fractions of elements of `B` are
  dense in `B ⊗̂_A C`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, (1.2.4).
-/

public section

namespace TauCeti.Huber.CompletedTensor

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

section Denominators

variable [Algebra A B] [Algebra A C]

variable (A B C) in
/-- The elements of `B` which come from elements of `A` that are units in `C`. -/
def denominators : Submonoid B :=
  Algebra.algebraMapSubmonoid B ((IsUnit.submonoid C).comap (algebraMap A C))

/-- An element of `B` is in `denominators A B C` exactly when it is the image of an element of `A`
that is a unit in `C`. -/
theorem mem_denominators {b : B} :
    b ∈ denominators A B C ↔ ∃ s : A, IsUnit (algebraMap A C s) ∧ algebraMap A B s = b := by
  simp only [denominators, Algebra.algebraMapSubmonoid, Submonoid.mem_map, Submonoid.mem_comap,
    IsUnit.mem_submonoid_iff]

end Denominators

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
  [Algebra A B] [Algebra A C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]

/-- The elements of `denominators A B C` become units in the completed tensor ring. -/
theorem isUnit_inl_denominators (y : denominators A B C) : IsUnit (inl A B C y) := by
  obtain ⟨_, hy⟩ := y
  obtain ⟨s, hs, rfl⟩ := mem_denominators.mp hy
  rw [inl_algebraMap, ← inr_algebraMap]
  exact hs.map _

variable (A B C) in
/-- The map from the localization of `B` at `denominators A B C` to the completed tensor ring. -/
noncomputable def fractionHom : Localization (denominators A B C) →+* CompletedTensor A B C :=
  IsLocalization.lift (M := denominators A B C) (g := inl A B C) isUnit_inl_denominators

/-- On elements of `B`, the map `fractionHom` is the left inclusion. -/
@[simp]
theorem fractionHom_algebraMap (b : B) :
    fractionHom A B C (algebraMap B _ b) = inl A B C b :=
  IsLocalization.lift_eq _ b

/-- The map `fractionHom` takes the fraction `b / y` to an element whose product with the image of
`y` is the image of `b`. -/
theorem fractionHom_mk'_mul_inl (b : B) (y : denominators A B C) :
    fractionHom A B C (IsLocalization.mk' _ b y) * inl A B C y = inl A B C b := by
  rw [← fractionHom_algebraMap, ← map_mul, IsLocalization.mk'_spec, fractionHom_algebraMap]

attribute [local instance] rightAlgebra

/-- If the fractions of elements of `A` are dense in `C`, then `fractionHom` has dense range. -/
theorem denseRange_fractionHom
    (hC : Dense {c : C | ∃ a s : A, IsUnit (algebraMap A C s) ∧
      c * algebraMap A C s = algebraMap A C a}) :
    DenseRange (fractionHom A B C) := by
  set R := (fractionHom A B C).range with hR
  have hinl (b : B) : inl A B C b ∈ R := ⟨algebraMap B _ b, fractionHom_algebraMap b⟩
  have hinr (c : C) : inr A B C c ∈ R.topologicalClosure := by
    rw [← SetLike.mem_coe, Subring.coe_topologicalClosure]
    refine map_mem_closure (continuous_inr A B C) (hC c) ?_
    rintro d ⟨a, s, hs, h⟩
    let y : denominators A B C := ⟨algebraMap A B s, mem_denominators.mpr ⟨s, hs, rfl⟩⟩
    refine ⟨IsLocalization.mk' _ (algebraMap A B a) y,
      (isUnit_inl_denominators y).mul_right_cancel ?_⟩
    rw [fractionHom_mk'_mul_inl, inl_algebraMap, inl_algebraMap, ← inr_algebraMap,
      ← inr_algebraMap, ← map_mul, h]
  have key : Dense (R : Set (CompletedTensor A B C)) := by
    refine dense_closure.mp ((dense_adjoin_range_inl A B C).mono fun x hx ↦ ?_)
    rw [← Subring.coe_topologicalClosure, SetLike.mem_coe]
    refine Algebra.adjoin_induction (p := fun y _ ↦ y ∈ R.topologicalClosure)
      ?_ ?_ (fun _ _ _ _ ↦ add_mem) (fun _ _ _ _ ↦ mul_mem) hx
    · rintro _ ⟨b, rfl⟩
      exact R.le_topologicalClosure (hinl b)
    · intro c
      rw [algebraMap_rightAlgebra]
      exact hinr c
  rwa [hR, RingHom.coe_range] at key

/-- The elements of the completed tensor ring which are fractions of elements of `B` are dense
when the fractions of elements of `A` are dense in the second factor. -/
theorem dense_setOf_mul_inl_eq
    (hC : Dense {c : C | ∃ a s : A, IsUnit (algebraMap A C s) ∧
      c * algebraMap A C s = algebraMap A C a}) :
    Dense {c : CompletedTensor A B C | ∃ b s : B, IsUnit (inl A B C s) ∧
      c * inl A B C s = inl A B C b} := by
  refine (denseRange_fractionHom (B := B) hC).mono ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨b, y, rfl⟩ := IsLocalization.exists_mk'_eq (denominators A B C) q
  exact ⟨b, y, isUnit_inl_denominators y, fractionHom_mk'_mul_inl b y⟩

end TauCeti.Huber.CompletedTensor

end
