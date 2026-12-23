/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
public import TauCeti.RingTheory.Filtration.Demazure
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Ideal.Over
import TauCeti.LinearAlgebra.TensorProduct.Quotient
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
`#{j | i < μ j}` at every prime. Without the hypothesis `A' ⊗[A] N i → A' ⊗[A] M` can fail to be
injective, so `N i A'` need not be `A' ⊗[A] N i` and the graded pieces need not be the base changed
ones. Every flat `A'` satisfies
the hypothesis (`Module.Flat.lTensor_preserves_injective_linearMap`).

For the Witt vectors `A = W(R)` of a perfect ring `R` of characteristic `p`, the ideal `I = (p)`
and a perfect `R`-algebra `R'`, the algebra `A' = W(R')` has no `p`-torsion, so it satisfies the
hypothesis (`IsSMulRegular.span_singleton_subtype_rTensor_injective`, transported to `lTensor` by
`LinearMap.lTensor_inj_iff_rTensor_inj`), although it is not flat over
`W(R)` in general. So a Demazure filtration of an isogeny cokernel `Q` over `W(R)` pulls back to
one of `W(R') ⊗[W(R)] Q`: these are the transition maps of the functor `R' ↦ Dem_μ(Q)(R')`
of Demazure filtrations of `Q` on perfect `R`-algebras, whose points the Demazure resolution of the
Witt vector affine Grassmannian classifies.

Base change carries the `I`-adic filtration to the `I A'`-adic one, since
`(I ^ i • M) A' = (I A') ^ i • (A' ⊗[A] M)` (`Submodule.baseChange_smul`). So if `M` has exact
type `μ`, that is, if its `I`-adic filtration is a Demazure filtration of type `μ`, then for every
`A'` with `A' ⊗[A] I → A' ⊗[A] A` injective, so is the `I A'`-adic filtration of `A' ⊗[A] M`, and
it is the only Demazure filtration of type `μ` on `A' ⊗[A] M` for the ideal `I A'`
(`Ideal.DemazureFiltration.uniqueBaseChange`). This is the pointwise content, after base change, of
the Demazure resolution being an isomorphism over the locus of exact type `μ`.

## Main definitions

* `Ideal.DemazureFiltration.baseChange F A' hI`: the base change of a Demazure filtration `F` on
  `M` to a Demazure filtration of the same type on `A' ⊗[A] M`.
* `Ideal.DemazureFiltration.uniqueBaseChange`: if `F` is the `I`-adic filtration, its base change
  is the only Demazure filtration of its type on `A' ⊗[A] M`.
* `Ideal.DemazureFiltration.baseChangeGrMap`: the base change `N i A' → A' ⊗[A] (N i ⧸ N (i + 1))`
  of the projection onto the `i`-th graded piece.

## Main results

* `Ideal.DemazureFiltration.lTensor_inclusion_injective`: `A' ⊗[A] N (i + 1) → A' ⊗[A] N i` is
  injective.
* `Ideal.DemazureFiltration.lTensor_subtype_N_injective`: `A' ⊗[A] N i → A' ⊗[A] M` is
  injective, so `A' ⊗[A] N i` is the `A'`-span of the image of `N i`.
* `Ideal.DemazureFiltration.baseChange_N`: the steps of the base change are the base changes
  `Submodule.baseChange A' (N i)` of the steps.
* `Ideal.DemazureFiltration.baseChangeGrMap_surjective`,
  `Ideal.DemazureFiltration.ker_baseChangeGrMap`: `baseChangeGrMap` is surjective with kernel
  `N (i + 1) A'`, so the `i`-th graded piece of the base change is the base change of the `i`-th
  graded piece.
* `Ideal.DemazureFiltration.baseChangeGrMap_one_tmul`: `baseChangeGrMap` sends `1 ⊗ x` to
  `1 ⊗ [x]`.
* `Ideal.DemazureFiltration.baseChange_N_eq_pow_smul_top`: the base change of the `I`-adic
  filtration is the `I A'`-adic filtration.

## TODO

The functoriality of `baseChange` is not yet stated: base change along `A` itself recovers `F`
under `A ⊗[A] M ≃ M`, base change along a composite `A → A' → A''` is the iterated base change
under `AlgebraTensorModule.cancelBaseChange`, and base change commutes with
`Ideal.DemazureFiltration.toGrassmannian` and `Ideal.DemazureFiltration.tail`. These are deferred
to the representability of the functor `R' ↦ Dem_μ(Q)(R')`, which needs them.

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
  -- `I` kills the graded piece, so `1 ⊗ [x]` vanishes exactly when `[x]` does.
  simp [toGr, ← quotTensorEquivQuotSMul_symm_mk, F.smul_top_gr_eq_bot i, Submodule.range_inclusion]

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

/-- **The graded pieces of the base change**: the base change
`A' ⊗[A] N i → A' ⊗[A] (N i ⧸ N (i + 1))` of the projection, read on
`N i A' = Submodule.baseChange A' (N i)` through `Submodule.baseChangeEquivOfInjective`.
It is surjective with kernel `N (i + 1) A'`
(`Ideal.DemazureFiltration.baseChangeGrMap_surjective`,
`Ideal.DemazureFiltration.ker_baseChangeGrMap`), so it identifies the `i`-th graded piece of the
base change with the base change of the `i`-th graded piece. -/
noncomputable def baseChangeGrMap (i : ℕ) :
    (F.N i).baseChange A' →ₗ[A'] A' ⊗[A] (↥(F.N i) ⧸ (F.N (i + 1)).comap (F.N i).subtype) :=
  (Submodule.mkQ _).baseChange A' ∘ₗ
    ((F.N i).baseChangeEquivOfInjective (F.lTensor_subtype_N_injective hI i)).symm.toLinearMap

/-- The base-changed projection `N i A' → A' ⊗[A] (N i ⧸ N (i + 1))` is surjective. -/
theorem baseChangeGrMap_surjective (i : ℕ) : Surjective (F.baseChangeGrMap hI i) :=
  (LinearMap.baseChange_surjective A' (Submodule.mkQ_surjective _)).comp
    ((F.N i).baseChangeEquivOfInjective (F.lTensor_subtype_N_injective hI i)).symm.surjective

/-- On `A' ⊗[A] N i`, the base-changed projection is `1 ⊗ mkQ`. -/
theorem baseChangeGrMap_baseChangeEquivOfInjective (i : ℕ) (y : A' ⊗[A] ↥(F.N i)) :
    F.baseChangeGrMap hI i
        ((F.N i).baseChangeEquivOfInjective (F.lTensor_subtype_N_injective hI i) y) =
      (Submodule.mkQ ((F.N (i + 1)).comap (F.N i).subtype)).lTensor A' y := by
  rw [baseChangeGrMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_eq_lTensor]

/-- The base-changed projection sends `1 ⊗ x` to `1 ⊗ [x]`. -/
@[simp]
theorem baseChangeGrMap_one_tmul (i : ℕ) (x : F.N i) :
    F.baseChangeGrMap hI i
        ⟨(1 : A') ⊗ₜ[A] (x : M), Submodule.tmul_mem_baseChange_of_mem 1 x.property⟩ =
      (1 : A') ⊗ₜ[A] Submodule.Quotient.mk x := by
  have hx : (F.N i).baseChangeEquivOfInjective (F.lTensor_subtype_N_injective hI i) (1 ⊗ₜ x) =
      ⟨(1 : A') ⊗ₜ[A] (x : M), Submodule.tmul_mem_baseChange_of_mem 1 x.property⟩ :=
    Subtype.ext (by
      rw [Submodule.baseChangeEquivOfInjective_apply, Submodule.coe_toBaseChange_tmul])
  rw [← hx, baseChangeGrMap_baseChangeEquivOfInjective, LinearMap.lTensor_tmul,
    Submodule.mkQ_apply]

/-- The kernel of the base-changed projection is `N (i + 1) A'`, so the `i`-th graded piece of
the base change is `A' ⊗[A] (N i ⧸ N (i + 1))`. -/
theorem ker_baseChangeGrMap (i : ℕ) :
    LinearMap.ker (F.baseChangeGrMap hI i) =
      ((F.N (i + 1)).baseChange A').comap ((F.N i).baseChange A').subtype := by
  have hex := lTensor_exact A' (LinearMap.exact_iff.2 (by
      rw [Submodule.ker_mkQ, Submodule.range_inclusion]) :
    Exact (Submodule.inclusion (F.mono i)) (Submodule.mkQ ((F.N (i + 1)).comap (F.N i).subtype)))
    (Submodule.mkQ_surjective _)
  ext x
  obtain ⟨y, rfl⟩ :=
    ((F.N i).baseChangeEquivOfInjective (F.lTensor_subtype_N_injective hI i)).surjective x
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
    exact ⟨w, F.lTensor_subtype_N_injective hI i ((hcomp w).trans hw)⟩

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
noncomputable def baseChange : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M) :=
  -- The graded pieces are the base changed ones, so they are finite projective of the right rank.
  have hgr i := F.residue_gr i _ (F.baseChangeGrMap_surjective hI i) (F.ker_baseChangeGrMap hI i)
  { N i := (F.N i).baseChange A'
    mono i := Submodule.baseChange_mono A' (F.mono i)
    smul_le i := by
      rw [← Submodule.baseChange_smul]
      exact Submodule.baseChange_mono A' (F.smul_le i)
    N_zero := by simp
    N_eq_bot_of_forall_le i hi := by simp [F.N_eq_bot_of_forall_le i hi]
    finite_gr i := (hgr i).1
    projective_gr i := (hgr i).2.1
    rankAtStalk_gr i := (hgr i).2.2 }

/-- The `i`-th step of the base change is the `A'`-span of the image of the `i`-th step. -/
@[simp]
theorem baseChange_N (i : ℕ) : (F.baseChange A' hI).N i = (F.N i).baseChange A' :=
  (rfl)

/-- **Base change preserves the exact type.** If `F` is the `I`-adic filtration `I ^ i • M`, its
base change is the `I A'`-adic filtration of `A' ⊗[A] M`. -/
theorem baseChange_N_eq_pow_smul_top (hF : ∀ i, F.N i = I ^ i • ⊤) (i : ℕ) :
    (F.baseChange A' hI).N i = I.map (algebraMap A A') ^ i • ⊤ := by
  rw [baseChange_N, hF, Submodule.baseChange_smul, Ideal.map_pow, Submodule.baseChange_top]

variable (A') in
/-- **Uniqueness over the exact type, after base change.** If
the `I`-adic filtration of `M` is a Demazure filtration `F` of type `μ`, then for every `A'` with
`A' ⊗[A] I → A' ⊗[A] A` injective, `A' ⊗[A] M` carries exactly one Demazure filtration of type `μ`
for the ideal `I A'`: the base change of `F`, which is the `I A'`-adic filtration. -/
@[instance_reducible]
noncomputable def uniqueBaseChange (hF : ∀ i, F.N i = I ^ i • ⊤) :
    Unique ((I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M)) :=
  uniqueOfForallNEqPowSmulTop (F.baseChange A' hI) (F.baseChange_N_eq_pow_smul_top hI hF)

end Ideal.DemazureFiltration
