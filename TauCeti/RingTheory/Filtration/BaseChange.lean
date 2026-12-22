/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.TensorProduct.Submodule
public import TauCeti.RingTheory.Filtration.AssociatedGraded
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Flat.QuotientIdeal

/-!
# Base change of the steps of an `I`-filtration

Let `I` be an ideal of a commutative ring `A`, let `M = N 0 ⊇ N 1 ⊇ ⋯` be an `I`-filtration of an
`A`-module `M`, and let `P` be an `A`-module for which `P ⊗[A] I → P ⊗[A] A` is injective, that is,
`Tor₁^A(P, A ⧸ I) = 0`. If the graded pieces `N j ⧸ N (j + 1)` are projective over `A ⧸ I` for
`j < i`, then `P ⊗[A] N i → P ⊗[A] M` is injective, although `P` need not be flat over `A`.

Only the graded pieces before step `i` enter. This allows an induction on `i` in which the graded
pieces are shown to be projective one at a time, by comparing `N i` with its base changes.

When `P = A'` is an `A`-algebra, this identifies `A' ⊗[A] N i` with the `A'`-span of the image of
`N i` in `A' ⊗[A] M`, and the quotient of the spans of `N i` and `N (i + 1)` with the base change
`A' ⊗[A] (N i ⧸ N (i + 1))` of the graded piece.

## Main definitions

* `Ideal.Filtration.baseChangeGrMap`: the projection from the `A'`-span of `N i` onto
  `A' ⊗[A] (N i ⧸ N (i + 1))`, if `A' ⊗[A] N i → A' ⊗[A] M` is injective.

## Main results

* `Ideal.Filtration.lTensor_inclusion_injective`: `P ⊗[A] N (i + 1) → P ⊗[A] N i` is injective
  if the `i`-th graded piece is projective over `A ⧸ I`.
* `Ideal.Filtration.lTensor_subtype_N_injective`: `P ⊗[A] N i → P ⊗[A] M` is injective if the
  graded pieces before step `i` are projective over `A ⧸ I`.
* `Ideal.Filtration.baseChangeGrMap_surjective`, `Ideal.Filtration.ker_baseChangeGrMap`:
  `baseChangeGrMap` is surjective, and its kernel is the `A'`-span of `N (i + 1)`.
* `Ideal.Filtration.baseChange_N_eq_pow_smul_top`: the `A'`-spans of the steps of the `I`-adic
  filtration are the steps of the `I A'`-adic filtration.
-/

public section

open Function TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  (F : I.Filtration M)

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

variable {P : Type*} [AddCommGroup P] [Module A P] (hI : Injective (I.subtype.lTensor P))
include hI

/-- **A step stays nested after base change.** Let `N` be an `I`-filtration whose `i`-th graded
piece `N i ⧸ N (i + 1)` is projective over `A ⧸ I`. If `P ⊗[A] I → P ⊗[A] A` is injective, then
so is `P ⊗[A] N (i + 1) → P ⊗[A] N i`. -/
theorem lTensor_inclusion_injective (i : ℕ)
    [Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece i)] :
    Injective ((Submodule.inclusion (F.mono i)).lTensor P) :=
  LinearMap.lTensor_injective_of_exact_of_projective_quotient I hI (F.toGr i)
    (F.toGr_surjective i) _ (Submodule.inclusion_injective _) (F.exact_inclusion_toGr i)

/-- **A step embeds after base change.** Let `N` be an `I`-filtration with `N 0 = M` whose graded
pieces `N j ⧸ N (j + 1)` are projective over `A ⧸ I` for `j < i`. If `P ⊗[A] I → P ⊗[A] A` is
injective, then so is `P ⊗[A] N i → P ⊗[A] M`. -/
theorem lTensor_subtype_N_injective (h₀ : F.N 0 = ⊤) (i : ℕ)
    (hgr : ∀ j < i, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece j)) :
    Injective ((F.N i).subtype.lTensor P) := by
  induction i with
  | zero =>
    have h : (F.N 0).subtype = (LinearEquiv.ofTop _ h₀).toLinearMap :=
      LinearMap.ext fun x ↦ (LinearEquiv.ofTop_apply _ x).symm
    rw [h]
    exact (LinearEquiv.lTensor P (LinearEquiv.ofTop _ h₀)).injective
  | succ i ih =>
    have := hgr i i.lt_succ_self
    rw [← Submodule.subtype_comp_inclusion _ _ (F.mono i), LinearMap.lTensor_comp,
      LinearMap.coe_comp]
    exact (ih fun j hj ↦ hgr j (hj.trans i.lt_succ_self)).comp (F.lTensor_inclusion_injective hI i)

omit hI

section BaseChangeGrMap

variable {A' : Type*} [Ring A'] [Algebra A A'] {i : ℕ}
  (hinj : Injective ((F.N i).subtype.lTensor A'))

/-- **The graded pieces after base change.** If `A' ⊗[A] N i → A' ⊗[A] M` is injective, the base
change `A' ⊗[A] N i → A' ⊗[A] (N i ⧸ N (i + 1))` of the projection, read on the `A'`-span
`Submodule.baseChange A' (N i)` of `N i` through `Submodule.baseChangeEquivOfInjective`. It is
surjective, and its kernel is the `A'`-span of `N (i + 1)`
(`Ideal.Filtration.baseChangeGrMap_surjective`, `Ideal.Filtration.ker_baseChangeGrMap`), so it
identifies the quotient of these spans with the base change of the `i`-th graded piece. -/
noncomputable def baseChangeGrMap :
    (F.N i).baseChange A' →ₗ[A'] A' ⊗[A] F.GradedPiece i :=
  (Submodule.mkQ _).baseChange A' ∘ₗ ((F.N i).baseChangeEquivOfInjective hinj).symm.toLinearMap

/-- The base-changed projection `Ideal.Filtration.baseChangeGrMap` is surjective. -/
theorem baseChangeGrMap_surjective : Surjective (F.baseChangeGrMap hinj) :=
  (LinearMap.baseChange_surjective A' (Submodule.mkQ_surjective _)).comp
    ((F.N i).baseChangeEquivOfInjective hinj).symm.surjective

/-- On `A' ⊗[A] N i`, the base-changed projection is `1 ⊗ mkQ`. -/
theorem baseChangeGrMap_baseChangeEquivOfInjective (y : A' ⊗[A] ↥(F.N i)) :
    F.baseChangeGrMap hinj ((F.N i).baseChangeEquivOfInjective hinj y) =
      (Submodule.mkQ ((F.N (i + 1)).comap (F.N i).subtype)).lTensor A' y := by
  rw [baseChangeGrMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_eq_lTensor]

/-- The base-changed projection sends `1 ⊗ x` to `1 ⊗ [x]`. -/
@[simp]
theorem baseChangeGrMap_one_tmul (x : F.N i) :
    F.baseChangeGrMap hinj
        ⟨(1 : A') ⊗ₜ[A] (x : M), Submodule.tmul_mem_baseChange_of_mem 1 x.property⟩ =
      (1 : A') ⊗ₜ[A] Submodule.Quotient.mk x := by
  have hx : (F.N i).baseChangeEquivOfInjective hinj (1 ⊗ₜ x) =
      ⟨(1 : A') ⊗ₜ[A] (x : M), Submodule.tmul_mem_baseChange_of_mem 1 x.property⟩ :=
    Subtype.ext (by
      rw [Submodule.baseChangeEquivOfInjective_apply, Submodule.coe_toBaseChange_tmul])
  rw [← hx, baseChangeGrMap_baseChangeEquivOfInjective, LinearMap.lTensor_tmul,
    Submodule.mkQ_apply]

/-- The kernel of the base-changed projection is the `A'`-span of `N (i + 1)`. -/
theorem ker_baseChangeGrMap :
    LinearMap.ker (F.baseChangeGrMap hinj) =
      ((F.N (i + 1)).baseChange A').comap ((F.N i).baseChange A').subtype := by
  have hex := lTensor_exact A' (LinearMap.exact_iff.2 (by
      rw [Submodule.ker_mkQ, Submodule.range_inclusion]) :
    Exact (Submodule.inclusion (F.mono i)) (Submodule.mkQ ((F.N (i + 1)).comap (F.N i).subtype)))
    (Submodule.mkQ_surjective _)
  ext x
  obtain ⟨y, rfl⟩ := ((F.N i).baseChangeEquivOfInjective hinj).surjective x
  -- The substantive step is `hex`: the kernel of `1 ⊗ mkQ` is the image of `A' ⊗ N (i + 1)`.
  rw [LinearMap.mem_ker, baseChangeGrMap_baseChangeEquivOfInjective, hex]
  simp only [Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.baseChangeEquivOfInjective_apply, Submodule.toBaseChange]
  have hcomp (w : A' ⊗[A] ↥(F.N (i + 1))) :
      (F.N i).subtype.lTensor A' ((Submodule.inclusion (F.mono i)).lTensor A' w) =
        (F.N (i + 1)).subtype.baseChange A' w := by
    rw [← LinearMap.lTensor_comp_apply, Submodule.subtype_comp_inclusion,
      LinearMap.baseChange_eq_lTensor]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, (hcomp w).symm⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, hinj ((hcomp w).trans hw)⟩

end BaseChangeGrMap

/-- **Base change of the `I`-adic filtration.** For a commutative `A`-algebra `A'`, the `A'`-span of
`I ^ i • M` in `A' ⊗[A] M` is `(I A') ^ i • (A' ⊗[A] M)`. -/
theorem baseChange_N_eq_pow_smul_top {F : I.Filtration M} {A' : Type*} [CommRing A']
    [Algebra A A'] (hF : ∀ i, F.N i = I ^ i • ⊤) (i : ℕ) :
    (F.N i).baseChange A' = I.map (algebraMap A A') ^ i • ⊤ := by
  rw [hF, Submodule.baseChange_smul, Ideal.map_pow, Submodule.baseChange_top]

end Ideal.Filtration
