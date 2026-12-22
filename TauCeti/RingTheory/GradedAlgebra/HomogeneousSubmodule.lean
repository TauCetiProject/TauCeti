/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

/-!
# A homogeneous submodule is the direct sum of its graded pieces

Let `M = ⨁ ℳ i` be a graded `S`-module, and let `N` be an `R`-submodule of `M` which contains the
homogeneous components of its elements, where `R` acts on `M` through `S`. Then `N` is the direct
sum of the `R`-submodules `N ∩ ℳ i`. The ring `R` may be smaller than `S`, as for a lattice in a
graded vector space; `Subalgebra.isInternal_grading` is a version for subalgebras over the ring of
scalars of the grading.

## Main definitions and results

* `Submodule.IsHomogeneous.directSumEquiv`: the isomorphism `⨁ (N ∩ ℳ i) ≃ N`.
* `Submodule.IsHomogeneous.coe_directSumEquiv_symm_apply`: its inverse takes homogeneous components.
-/

public section

open DirectSum

namespace Submodule

variable {ι R S M : Type*} [DecidableEq ι] [Semiring R] [Semiring S] [AddCommMonoid M]
  [Module R M] [Module S M] [SMul R S] [IsScalarTower R S M]
  (ℳ : ι → Submodule S M) [Decomposition ℳ] {N : Submodule R M}

/-- The components of a sum of elements of the `N ∩ ℳ i` are its summands. -/
theorem decompose_coeLinearMap_inf_restrictScalars
    (c : ⨁ i, ↥(N ⊓ (ℳ i).restrictScalars R)) (i : ι) :
    (decompose ℳ (coeLinearMap (fun i => N ⊓ (ℳ i).restrictScalars R) c) i : M) = c i := by
  induction c using DirectSum.induction_on with
  | zero => simp
  | of j x =>
    have hx : (x : M) ∈ ℳ j := x.property.2
    rw [coeLinearMap_of]
    by_cases h : j = i
    · subst h
      rw [decompose_of_mem_same _ hx, DirectSum.of_eq_same]
    · rw [decompose_of_mem_ne _ hx h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        ZeroMemClass.coe_zero]
  | add c d hc hd => simp [hc, hd]

namespace IsHomogeneous

variable {ℳ}

/-- A homogeneous submodule is spanned by its graded pieces. -/
theorem iSup_inf_restrictScalars (hN : N.IsHomogeneous ℳ) :
    ⨆ i, N ⊓ (ℳ i).restrictScalars R = N := by
  classical
  refine le_antisymm (iSup_le fun _ => inf_le_left) fun x hx => ?_
  rw [← sum_support_decompose ℳ x]
  exact sum_mem fun i _ => mem_iSup_of_mem i ⟨hN i hx, (decompose ℳ x i).property⟩

/-- A homogeneous submodule is the direct sum of its graded pieces. -/
noncomputable def directSumEquiv (hN : N.IsHomogeneous ℳ) :
    (⨁ i, ↥(N ⊓ (ℳ i).restrictScalars R)) ≃ₗ[R] N :=
  (LinearEquiv.ofInjective (coeLinearMap fun i => N ⊓ (ℳ i).restrictScalars R)
    fun c d h => DFinsupp.ext fun i => Subtype.ext <| by
      rw [← decompose_coeLinearMap_inf_restrictScalars, h,
        decompose_coeLinearMap_inf_restrictScalars]).trans
    (LinearEquiv.ofEq _ _ (range_coeLinearMap.trans hN.iSup_inf_restrictScalars))

/-- `directSumEquiv` adds the components. -/
@[simp]
theorem coe_directSumEquiv (hN : N.IsHomogeneous ℳ) (c : ⨁ i, ↥(N ⊓ (ℳ i).restrictScalars R)) :
    (hN.directSumEquiv c : M) = coeLinearMap (fun i => N ⊓ (ℳ i).restrictScalars R) c := by
  rfl

/-- The components of an element of `N` are its homogeneous components in `M`. -/
@[simp]
theorem coe_directSumEquiv_symm_apply (hN : N.IsHomogeneous ℳ) (x : N) (i : ι) :
    (hN.directSumEquiv.symm x i : M) = decompose ℳ (x : M) i := by
  rw [← decompose_coeLinearMap_inf_restrictScalars, ← coe_directSumEquiv hN,
    LinearEquiv.apply_symm_apply]

end IsHomogeneous

end Submodule
