/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Basic

/-!
# Relations supported on a single branch

The path basis of an arrow ideal in the quotient lifts to the surviving paths in the
path algebra. Subtracting this linear lift discards exactly the surviving terms. Thus
a relation on a single branch is a linear combination of paths that vanish individually.

See Wald and Waschbüsch, *Tame biserial algebras* (1985), §1.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- Every relation supported on paths starting with one arrow is spanned by zero paths. -/
theorem ArrowTail.IsLongest.mem_span_zeroPaths_of_mem_branch
    {i j : Q} {a : i ⟶ j} (hs : HasUniqueSuccessor I)
    {p : ArrowTail I a} (hp : p.IsLongest) {x : pathAlgebra k Q}
    (hx : x ∈ Ideal.span {ofArrow a}) (hi : x ∈ I) :
    x ∈ Submodule.span k (zeroPaths I) := by
  let b := hp.basis hs
  let lift := b.constr k ArrowTail.fullPath
  let B := Ideal.span {Ideal.Quotient.mk I (ofArrow a)}
  let f : pathAlgebra k Q →ₗ[k] B :=
    ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (LinearMap.mulRight k (ofArrow a))).codRestrict
      (B.restrictScalars k) (fun y ↦ Ideal.mem_span_singleton'.mpr
        ⟨Ideal.Quotient.mk I y, (map_mul _ _ _).symm⟩)
  have hf (y : pathAlgebra k Q) : (f y).val = Ideal.Quotient.mk I (y * ofArrow a) := rfl
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  have hr : f r = 0 := Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hi)
  have hl : lift (f r) = 0 := (congrArg lift hr).trans lift.map_zero
  rw [← sub_zero (r * ofArrow a), ← hl]
  clear hi hr hl hx
  induction r using induction_linear with
  | zero =>
    rw [zero_mul, map_zero, map_zero, sub_zero]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [add_mul, map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | single q c =>
    rw [single_eq_smul_ofPath, smul_mul_assoc, map_smul, map_smul, ← smul_sub]
    apply Submodule.smul_mem
    obtain ⟨s, t, q⟩ := q
    by_cases hjs : j = s
    · subst s
      by_cases hq : (ofPath ⟨j, t, q⟩ : pathAlgebra k Q) * ofArrow a ∈ I
      · have he : f (ofPath ⟨j, t, q⟩) = 0 :=
          Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hq)
        rw [he, map_zero, sub_zero]
        exact Submodule.subset_span
          ⟨hq, _, by rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]⟩
      · let u : ArrowTail I a := ⟨⟨t, q⟩, hq⟩
        have he : f (ofPath ⟨j, t, q⟩) = b u := by
          rw [show b u = u.vector from hp.basis_apply _ _]
          apply Subtype.ext
          rw [hf, ArrowTail.vector_val]
        rw [he, show lift (b u) = u.fullPath from b.constr_basis k ArrowTail.fullPath u,
          show u.fullPath = ofPath ⟨j, t, q⟩ * ofArrow a from rfl, sub_self]
        exact Submodule.zero_mem _
    · have he : (ofPath ⟨s, t, q⟩ : pathAlgebra k Q) * ofArrow a = 0 := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable hjs]
      have hz : f (ofPath ⟨s, t, q⟩) = 0 := by
        apply Subtype.ext
        rw [hf, he, map_zero]
        rfl
      rw [he, hz, map_zero, sub_zero]
      exact Submodule.zero_mem _

end TauCeti.PathAlgebra
