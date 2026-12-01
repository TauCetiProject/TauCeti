/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.PointedSection.Presentation

/-!
# Reflexivity of the section ideal of a pointed node

Let `A` be any commutative ring, `γ δ s t : A`, and `R = TauCeti.PointedNodeRing γ δ s t` the
pointed node ring `A[Y][X] ⧸ (q(X, Y) - q(s, t))` with section ideal `J = (u - ι s, v - ι t)`.
Here we prove that `J` is reflexive over `R` (`Module.IsReflexive R J`), over every commutative
base `A` including zero and nonreduced rings and with no discriminant or Noetherian assumption.

Given an `R`-linear functional `F : Module.Dual R (Module.Dual R J)` on the dual, applying `F` to
the defining relation `d • dualGen = dualGenNumerator • J.subtype` gives
`d * F dualGen = dualGenNumerator * F J.subtype`. By the dual syzygy
(`exists_eq_of_coordY_sub_mul_eq_dualGenNumerator_mul`), `F J.subtype` lies in `J = (c, d)`,
defining an `R`-linear map `bidualInv : Module.Dual R (Module.Dual R J) →ₗ[R] J` with underlying
value `F J.subtype`. Since `dualGeneratorsMap` surjects onto `Module.Dual R J`, checking
`Module.Dual.eval R J (bidualInv F) = F` reduces to evaluating on `J.subtype` and on `dualGen`,
where it follows from the defining relation and regularity of `d = v - ι t`.

Reflexivity of `Module.Dual R J` then follows automatically from Mathlib's
`Module.instIsReflexiveDual`.

## Main declarations

* `TauCeti.PointedNodeRing.dual_apply_dualGen`: `d * F dualGen = dualGenNumerator * F J.subtype`.
* `TauCeti.PointedNodeRing.dual_apply_subtype_mem_sectionIdeal`: `F J.subtype ∈ J`.
* `TauCeti.PointedNodeRing.bidualInv`: explicit two-sided inverse to `Module.Dual.eval R J`.
* `TauCeti.PointedNodeRing.instIsReflexiveSectionIdeal`: `Module.IsReflexive R J`.

## References

* F. F. Knudsen, *A closer look at the stacks of stable pointed curves*, arXiv:1106.1588v2
  (2012), §3, Key Example and Proposition 3.1.
-/

public section

noncomputable section

namespace TauCeti

namespace PointedNodeRing

variable {A : Type*} [CommRing A] (γ δ s t : A)

/-- Any functional `F` on `Module.Dual R J` satisfies `d * F ε = dualGenNumerator * F J.subtype`. -/
theorem dual_apply_dualGen
    (F : Module.Dual (PointedNodeRing γ δ s t)
      (Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t))) :
    (coordY γ δ s t - algebraMap A _ t) * F (dualGen γ δ s t) =
      dualGenNumerator γ δ s t * F (sectionIdeal γ δ s t).subtype := by
  have h := congrArg F (coordY_sub_smul_dualGen γ δ s t)
  simpa [smul_eq_mul] using h

/-- For every functional `F` on `Module.Dual R J`, the value `F J.subtype` lies in `J`. -/
theorem dual_apply_subtype_mem_sectionIdeal
    (F : Module.Dual (PointedNodeRing γ δ s t)
      (Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t))) :
    F (sectionIdeal γ δ s t).subtype ∈ sectionIdeal γ δ s t := by
  obtain ⟨r, α, _, hy⟩ :=
    exists_eq_of_coordY_sub_mul_eq_dualGenNumerator_mul γ δ s t (dual_apply_dualGen γ δ s t F)
  rw [hy]
  exact (sectionIdeal γ δ s t).add_mem
    (Ideal.mul_mem_right _ _ (coordY_sub_mem_sectionIdeal γ δ s t))
    (Ideal.mul_mem_left _ _ (coordX_sub_mem_sectionIdeal γ δ s t))

/-- The explicit `R`-linear inverse `F ↦ F J.subtype` to canonical evaluation
`Module.Dual.eval R J : J →ₗ[R] Module.Dual R (Module.Dual R J)`. -/
def bidualInv :
    Module.Dual (PointedNodeRing γ δ s t)
        (Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t)) →ₗ[PointedNodeRing γ δ s t]
      sectionIdeal γ δ s t where
  toFun F := ⟨F (sectionIdeal γ δ s t).subtype, dual_apply_subtype_mem_sectionIdeal γ δ s t F⟩
  map_add' F G := by
    ext
    simp
  map_smul' r F := by
    ext
    simp

@[simp]
theorem coe_bidualInv_apply
    (F : Module.Dual (PointedNodeRing γ δ s t)
      (Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t))) :
    (bidualInv γ δ s t F : PointedNodeRing γ δ s t) = F (sectionIdeal γ δ s t).subtype :=
  (rfl)

@[simp]
theorem bidualInv_eval (j : sectionIdeal γ δ s t) :
    bidualInv γ δ s t (Module.Dual.eval (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t) j) =
      j := by
  ext
  simp

@[simp]
theorem eval_bidualInv
    (F : Module.Dual (PointedNodeRing γ δ s t)
      (Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t))) :
    Module.Dual.eval (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t) (bidualInv γ δ s t F) =
      F := by
  ext h
  obtain ⟨z, rfl⟩ := dualGeneratorsMap_surjective γ δ s t h
  have heps : dualGen γ δ s t (bidualInv γ δ s t F) = F (dualGen γ δ s t) := by
    apply isSMulRegular_coordY_sub γ δ s t
    simp only [smul_eq_mul, coordY_sub_mul_dualGen, coe_bidualInv_apply]
    exact (dual_apply_dualGen γ δ s t F).symm
  rw [Module.Dual.eval_apply, dualGeneratorsMap_apply, coe_bidualInv_apply, heps,
    dualGeneratorsMap_def, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The section ideal `J = (u - ι s, v - ι t)` of the pointed node ring is reflexive over
`R`, over every commutative ring `A` including zero and nonreduced rings. Reflexivity of
`Module.Dual R J` follows via `Module.instIsReflexiveDual`. -/
instance instIsReflexiveSectionIdeal :
    Module.IsReflexive (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t) where
  bijective_dual_eval' :=
    Function.bijective_iff_has_inverse.mpr
      ⟨bidualInv γ δ s t, bidualInv_eval γ δ s t, eval_bidualInv γ δ s t⟩

end PointedNodeRing

end TauCeti
