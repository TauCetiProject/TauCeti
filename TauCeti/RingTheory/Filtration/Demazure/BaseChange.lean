/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.Demazure
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Ideal.Over
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.Flat.QuotientIdeal

/-!
# Base change of Demazure filtrations

Let `A` be a commutative ring with an ideal `I`, let `M` be an `A`-module and let `A'` be a
commutative `A`-algebra for which `A' ⊗[A] I → A' ⊗[A] A` is injective, that is,
`Tor₁^A(A', A ⧸ I) = 0`. This file shows that a Demazure filtration `N` of type `μ` on `M`
(`Ideal.DemazureFiltration`) base changes to a Demazure filtration of type `μ` on `A' ⊗[A] M`
for the ideal `I A'`, whose `i`-th step is the `A'`-span `N i A'` of the image of `N i`
(`Ideal.DemazureFiltration.baseChange`).

The hypothesis on `A'` is what the graded pieces need. Each graded piece `N i ⧸ N (i + 1)` is a
finite projective `A ⧸ I`-module, so `A' ⊗[A] N (i + 1) → A' ⊗[A] N i` stays injective
(`LinearMap.lTensor_injective_of_exact_of_projective_quotient`), and therefore so does
`A' ⊗[A] N i → A' ⊗[A] M` (`Ideal.DemazureFiltration.lTensor_subtype_N_injective`). By right
exactness of the tensor product, the `i`-th graded piece of the base change is then the base change
`A' ⊗[A] (N i ⧸ N (i + 1))` of the `i`-th graded piece, so modulo `I A'` it is the base change of a
finite projective `A ⧸ I`-module along `A ⧸ I → A' ⧸ I A'`: finite projective of the same rank
`#{j | i < μ j}` at every prime. Without the hypothesis the steps `N i A'` can fail to be nested
injectively, and the graded pieces need not be the base changed ones. Every flat `A'` satisfies
the hypothesis (`Module.Flat.lTensor_preserves_injective_linearMap`).

For the Witt vectors `A = W(R)` of a perfect ring `R` of characteristic `p`, the ideal `I = (p)`
and a perfect `R`-algebra `R'`, the algebra `A' = W(R')` has no `p`-torsion, so it satisfies the
hypothesis (`LinearMap.lTensor_subtype_span_singleton_injective`), although it is not flat over
`W(R)` in general. So a Demazure filtration of an isogeny cokernel `Q` over `W(R)` pulls back to
one of `W(R') ⊗[W(R)] Q`: these are the transition maps of the functor `R' ↦ Dem_μ(Q)(R')`
of Demazure filtrations of `Q` on perfect `R`-algebras, whose points the Demazure resolution of the
Witt vector affine Grassmannian classifies.

## Main definitions

* `Ideal.DemazureFiltration.baseChange A' F hI`: the base change of a Demazure filtration `F` on
  `M` to a Demazure filtration of the same type on `A' ⊗[A] M`.

## Main results

* `Ideal.DemazureFiltration.lTensor_inclusion_injective`: `A' ⊗[A] N (i + 1) → A' ⊗[A] N i` is
  injective.
* `Ideal.DemazureFiltration.lTensor_subtype_N_injective`: `A' ⊗[A] N i → A' ⊗[A] M` is
  injective, so `A' ⊗[A] N i` is the `A'`-span of the image of `N i`.
* `Ideal.DemazureFiltration.baseChange_N`: the steps of the base change are the base changes
  `Submodule.baseChange A' (N i)` of the steps.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
-/

public section

open Finset Function Module TensorProduct

namespace Ideal.DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*} [Fintype ι] {μ : ι → ℕ}
  {M : Type*} [AddCommGroup M] [Module A M] (F : I.DemazureFiltration μ M)
  {A' : Type*} [CommRing A'] [Algebra A A']

/-- The map `N i → (A ⧸ I) ⊗[A] (N i ⧸ N (i + 1))`, `x ↦ 1 ⊗ [x]`, onto the base change of the
`i`-th graded piece, which is the graded piece itself as `I` kills it. -/
private noncomputable def toGr (i : ℕ) :
    ↥(F.N i) →ₗ[A] (A ⧸ I) ⊗[A] (↥(F.N i) ⧸ (F.N (i + 1)).comap (F.N i).subtype) :=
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
  rw [LinearMap.mem_ker, Submodule.range_inclusion, toGr, LinearMap.comp_apply,
    TensorProduct.mk_apply, ← quotTensorEquivQuotSMul_symm_mk, LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero, F.smul_top_gr_eq_bot i, Submodule.mem_bot,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

variable (hI : Injective (I.subtype.lTensor A'))
include hI

/-- **The steps stay nested after base change**: `A' ⊗[A] N (i + 1) → A' ⊗[A] N i` is
injective, since the cokernel `N i ⧸ N (i + 1)` is projective over `A ⧸ I`. -/
theorem lTensor_inclusion_injective (i : ℕ) :
    Injective ((Submodule.inclusion (F.mono i)).lTensor A') := by
  have := F.projective_gr i
  exact LinearMap.lTensor_injective_of_exact_of_projective_quotient I hI (F.toGr i)
    (F.toGr_surjective i) _ (Submodule.inclusion_injective _) (F.exact_inclusion_toGr i)

/-- **The steps embed after base change**: `A' ⊗[A] N i → A' ⊗[A] M` is injective, so
`A' ⊗[A] N i` is identified with the `A'`-span `Submodule.baseChange A' (N i)` of the image of
`N i`. -/
theorem lTensor_subtype_N_injective (i : ℕ) : Injective ((F.N i).subtype.lTensor A') := by
  induction i with
  | zero =>
    have h : (F.N 0).subtype = (LinearEquiv.ofTop _ F.N_zero).toLinearMap :=
      LinearMap.ext fun x ↦ (LinearEquiv.ofTop_apply _ x).symm
    rw [h]
    exact (LinearEquiv.lTensor A' (LinearEquiv.ofTop _ F.N_zero)).injective
  | succ i ih =>
    rw [← Submodule.subtype_comp_inclusion _ _ (F.mono i), LinearMap.lTensor_comp,
      LinearMap.coe_comp]
    exact ih.comp (F.lTensor_inclusion_injective hI i)

/-- `A' ⊗[A] N i` is the `A'`-span of the image of `N i` in `A' ⊗[A] M`. -/
private noncomputable def baseChangeNEquiv (i : ℕ) :
    A' ⊗[A] ↥(F.N i) ≃ₗ[A'] (F.N i).baseChange A' :=
  LinearEquiv.ofInjective ((F.N i).subtype.baseChange A')
    (by rw [LinearMap.baseChange_eq_lTensor]; exact F.lTensor_subtype_N_injective hI i)

private theorem coe_baseChangeNEquiv (i : ℕ) (y : A' ⊗[A] ↥(F.N i)) :
    (F.baseChangeNEquiv hI i y : A' ⊗[A] M) = (F.N i).subtype.lTensor A' y :=
  -- `LinearEquiv.ofInjective f` sends `y` to `f y`, and `f.baseChange A'` is `f.lTensor A'`.
  LinearEquiv.ofInjective_apply _ y

/-- The base change of the projection `N i → N i ⧸ N (i + 1)`, as a map on
`Submodule.baseChange A' (N i)`. -/
private noncomputable def baseChangeGrMap (i : ℕ) :
    (F.N i).baseChange A' →ₗ[A'] A' ⊗[A] (↥(F.N i) ⧸ (F.N (i + 1)).comap (F.N i).subtype) :=
  (Submodule.mkQ _).baseChange A' ∘ₗ (F.baseChangeNEquiv hI i).symm.toLinearMap

private theorem baseChangeGrMap_surjective (i : ℕ) : Surjective (F.baseChangeGrMap hI i) :=
  (LinearMap.baseChange_surjective A' (Submodule.mkQ_surjective _)).comp
    (F.baseChangeNEquiv hI i).symm.surjective

/-- The kernel of the base-changed projection is `N (i + 1) A'`, so the `i`-th graded piece of
the base change is `A' ⊗[A] (N i ⧸ N (i + 1))`. -/
private theorem ker_baseChangeGrMap (i : ℕ) :
    LinearMap.ker (F.baseChangeGrMap hI i) =
      ((F.N (i + 1)).baseChange A').comap ((F.N i).baseChange A').subtype := by
  have hex := lTensor_exact A' (LinearMap.exact_iff.2 (by
      rw [Submodule.ker_mkQ, Submodule.range_inclusion]) :
    Exact (Submodule.inclusion (F.mono i)) (Submodule.mkQ ((F.N (i + 1)).comap (F.N i).subtype)))
    (Submodule.mkQ_surjective _)
  ext x
  obtain ⟨y, rfl⟩ := (F.baseChangeNEquiv hI i).surjective x
  rw [LinearMap.mem_ker, baseChangeGrMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_eq_lTensor, hex, Submodule.mem_comap,
    Submodule.subtype_apply, coe_baseChangeNEquiv]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w, ?_⟩
    rw [LinearMap.baseChange_eq_lTensor, ← LinearMap.lTensor_comp_apply,
      Submodule.subtype_comp_inclusion]
  · rintro ⟨w, hw⟩
    refine ⟨w, F.lTensor_subtype_N_injective hI i ?_⟩
    rw [← hw, LinearMap.baseChange_eq_lTensor, ← LinearMap.lTensor_comp_apply,
      Submodule.subtype_comp_inclusion]

omit hI in
/-- A graded piece `X ⧸ Y` of an `A'`-module that is the base change `A' ⊗[A] (N i ⧸ N (i + 1))`
of the `i`-th graded piece of `F` is, modulo `I A'`, finite projective of rank `#{j | i < μ j}`
at every prime. Stated for an arbitrary ambient module, to be applied to `A' ⊗[A] M`. -/
private theorem residue_gr {M' : Type*} [AddCommGroup M'] [Module A' M'] {X Y : Submodule A' M'}
    (i : ℕ) (Ψ : X →ₗ[A'] A' ⊗[A] (↥(F.N i) ⧸ (F.N (i + 1)).comap (F.N i).subtype))
    (hΨ : Surjective Ψ) (hker : LinearMap.ker Ψ = Y.comap X.subtype) :
    Module.Finite (A' ⧸ I.map (algebraMap A A'))
        ((A' ⧸ I.map (algebraMap A A')) ⊗[A'] (↥X ⧸ Y.comap X.subtype)) ∧
      Module.Projective (A' ⧸ I.map (algebraMap A A'))
        ((A' ⧸ I.map (algebraMap A A')) ⊗[A'] (↥X ⧸ Y.comap X.subtype)) ∧
      ∀ 𝔭, rankAtStalk (R := A' ⧸ I.map (algebraMap A A'))
        ((A' ⧸ I.map (algebraMap A A')) ⊗[A'] (↥X ⧸ Y.comap X.subtype)) 𝔭 = #{j | i < μ j} := by
  -- The graded piece is `A' ⊗[A] gr`, so its reduction is `(A' ⧸ I A') ⊗[A ⧸ I] ((A ⧸ I) ⊗ gr)`.
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (Ψ.quotKerEquivOfSurjective hΨ)
  let R' := A' ⧸ I.map (algebraMap A A')
  let G := ↥(F.N i) ⧸ (F.N (i + 1)).comap (F.N i).subtype
  let E := AlgebraTensorModule.congr (LinearEquiv.refl R' R') e ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange A A' R' R' G ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange A (A ⧸ I) R' R' G).symm
  have := F.finite_gr i
  have := F.projective_gr i
  refine ⟨Module.Finite.equiv E.symm, Module.Projective.of_equiv' E.symm, fun 𝔭 ↦ ?_⟩
  rw [rankAtStalk_eq_of_equiv E, rankAtStalk_baseChange, F.rankAtStalk_gr]

variable (A') in
/-- **Base change of a Demazure filtration.** If `A' ⊗[A] I → A' ⊗[A] A` is injective, the
`A'`-spans `N i A' ⊆ A' ⊗[A] M` of the steps of a Demazure filtration `N` of type `μ` on `M` form
a Demazure filtration of type `μ` on `A' ⊗[A] M` for the ideal `I A'`. -/
noncomputable def baseChange : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M) where
  N i := (F.N i).baseChange A'
  mono i := Submodule.baseChange_mono A' (F.mono i)
  smul_le i := by
    rw [← Submodule.baseChange_smul]
    exact Submodule.baseChange_mono A' (F.smul_le i)
  N_zero := by simp
  N_eq_bot_of_forall_le i hi := by simp [F.N_eq_bot_of_forall_le i hi]
  finite_gr i :=
    (F.residue_gr i _ (F.baseChangeGrMap_surjective hI i) (F.ker_baseChangeGrMap hI i)).1
  projective_gr i :=
    (F.residue_gr i _ (F.baseChangeGrMap_surjective hI i) (F.ker_baseChangeGrMap hI i)).2.1
  rankAtStalk_gr i :=
    (F.residue_gr i _ (F.baseChangeGrMap_surjective hI i) (F.ker_baseChangeGrMap hI i)).2.2

/-- The `i`-th step of the base change is the `A'`-span of the image of the `i`-th step. -/
@[simp]
theorem baseChange_N (i : ℕ) : (F.baseChange A' hI).N i = (F.N i).baseChange A' :=
  (rfl)

end Ideal.DemazureFiltration
