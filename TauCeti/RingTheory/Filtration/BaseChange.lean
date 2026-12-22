/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.Filtration.AssociatedGraded
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Flat.QuotientIdeal

/-!
# Base change of the steps of an `I`-filtration

Let `I` be an ideal of a commutative ring `A`, let `M = N 0 ⊇ N 1 ⊇ ⋯` be an `I`-filtration of an
`A`-module `M`, and let `A'` be a commutative `A`-algebra for which `A' ⊗[A] I → A' ⊗[A] A` is
injective, that is, `Tor₁^A(A', A ⧸ I) = 0`. If the graded pieces `N j ⧸ N (j + 1)` are projective
over `A ⧸ I` for `j < i`, then `A' ⊗[A] N i → A' ⊗[A] M` is injective, although `A'` need not be
flat over `A`. So `A' ⊗[A] N i` is the `A'`-span of the image of `N i` in `A' ⊗[A] M`.

Only the graded pieces before step `i` enter. This allows an induction on `i` in which the graded
pieces are shown to be projective one at a time, by comparing `N i` with its base changes.

## Main results

* `Ideal.Filtration.lTensor_inclusion_injective`: `A' ⊗[A] N (i + 1) → A' ⊗[A] N i` is injective
  if the `i`-th graded piece is projective over `A ⧸ I`.
* `Ideal.Filtration.lTensor_subtype_N_injective`: `A' ⊗[A] N i → A' ⊗[A] M` is injective if the
  graded pieces before step `i` are projective over `A ⧸ I`.
-/

public section

open Function TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {A' : Type*} [CommRing A'] [Algebra A A'] (F : I.Filtration M)

/-- The map `N i → (A ⧸ I) ⊗[A] (N i ⧸ N (i + 1))`, `x ↦ 1 ⊗ [x]`, onto the base change of the
`i`-th graded piece, which is the graded piece itself as `I` kills it. -/
private noncomputable def toGr (i : ℕ) :
    ↥(F.N i) →ₗ[A] (A ⧸ I) ⊗[A] F.GradedPiece i :=
  TensorProduct.mk A (A ⧸ I) _ 1 ∘ₗ Submodule.mkQ _

private theorem toGr_surjective (i : ℕ) : Surjective (F.toGr i) := by
  intro y
  obtain ⟨x, rfl⟩ := TensorProduct.exists_one_tmul_eq I y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  exact ⟨x, rfl⟩

/-- `0 → N (i + 1) → N i → (A ⧸ I) ⊗[A] (N i ⧸ N (i + 1)) → 0` is exact. -/
private theorem exact_inclusion_toGr (i : ℕ) :
    Exact (Submodule.inclusion (F.mono i)) (F.toGr i) := by
  refine LinearMap.exact_iff.2 ?_
  ext x
  -- `I` kills the graded piece, so `1 ⊗ [x]` vanishes exactly when `[x]` does.
  simp [toGr, ← quotTensorEquivQuotSMul_symm_mk, F.smul_top_gr_eq_bot i, Submodule.range_inclusion]

variable (hI : Injective (I.subtype.lTensor A'))
include hI

/-- **A step stays nested after base change.** Let `N` be an `I`-filtration whose `i`-th graded
piece `N i ⧸ N (i + 1)` is projective over `A ⧸ I`. If `A' ⊗[A] I → A' ⊗[A] A` is injective, then
so is `A' ⊗[A] N (i + 1) → A' ⊗[A] N i`. -/
theorem lTensor_inclusion_injective (i : ℕ)
    [Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece i)] :
    Injective ((Submodule.inclusion (F.mono i)).lTensor A') :=
  LinearMap.lTensor_injective_of_exact_of_projective_quotient I hI (F.toGr i)
    (F.toGr_surjective i) _ (Submodule.inclusion_injective _) (F.exact_inclusion_toGr i)

/-- **A step embeds after base change.** Let `N` be an `I`-filtration with `N 0 = M` whose graded
pieces `N j ⧸ N (j + 1)` are projective over `A ⧸ I` for `j < i`. If `A' ⊗[A] I → A' ⊗[A] A` is
injective, then so is `A' ⊗[A] N i → A' ⊗[A] M`. -/
theorem lTensor_subtype_N_injective (h₀ : F.N 0 = ⊤) (i : ℕ)
    (hgr : ∀ j < i, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece j)) :
    Injective ((F.N i).subtype.lTensor A') := by
  induction i with
  | zero =>
    have h : (F.N 0).subtype = (LinearEquiv.ofTop _ h₀).toLinearMap :=
      LinearMap.ext fun x ↦ (LinearEquiv.ofTop_apply _ x).symm
    rw [h]
    exact (LinearEquiv.lTensor A' (LinearEquiv.ofTop _ h₀)).injective
  | succ i ih =>
    have := hgr i i.lt_succ_self
    rw [← Submodule.subtype_comp_inclusion _ _ (F.mono i), LinearMap.lTensor_comp,
      LinearMap.coe_comp]
    exact (ih fun j hj ↦ hgr j (hj.trans i.lt_succ_self)).comp (F.lTensor_inclusion_injective hI i)

end Ideal.Filtration
