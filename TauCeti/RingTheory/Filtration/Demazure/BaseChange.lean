/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Submodule
public import TauCeti.RingTheory.Filtration.Demazure
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Ideal.Over
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Flat.QuotientIdeal
import TauCeti.RingTheory.Ideal.TensorProduct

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

Base change is functorial. Along an algebra map `φ : A' → B`, a Demazure filtration of
`A' ⊗[A] M` for `I A'` base changes to one of `B ⊗[A] M` for `I B`, whose steps are the `B`-spans of
the images of the given steps (`Ideal.DemazureFiltration.map`), and this respects identities,
composites and base change from `A`. The first step of a filtration of `A' ⊗[A] M` is a point over
`A' ⧸ I A'` of the Grassmannian of `M`, compatibly with `map`
(`Ideal.DemazureFiltration.map_reductionEquiv_toGrassmannian`). For a point `x` of the Grassmannian
of `M ⧸ I • M` over `A ⧸ I`, the filtrations of `A' ⊗[A] M` whose first step is the extension of `x`
are the filtrations of type `μ - 1` on `A' ⊗[A] x.comapMkQ`
(`Ideal.DemazureFiltration.fiberBaseChangeEquiv`), again compatibly with `map`.

## Main definitions

* `Ideal.DemazureFiltration.baseChange F A' hI`: the base change of a Demazure filtration `F` on
  `M` to a Demazure filtration of the same type on `A' ⊗[A] M`.
* `Ideal.DemazureFiltration.uniqueBaseChange`: if `F` is the `I`-adic filtration, its base change
  is the only Demazure filtration of its type on `A' ⊗[A] M`.
* `Ideal.DemazureFiltration.baseChangeGrMap`: the base change `N i A' → A' ⊗[A] (N i ⧸ N (i + 1))`
  of the projection onto the `i`-th graded piece.
* `Ideal.DemazureFiltration.map φ hB G`: base change of `G` along an algebra map `φ : A' → B`.
* `Ideal.DemazureFiltration.fiberBaseChangeEquiv x hA'`: the filtrations of `A' ⊗[A] M` whose first
  step is the extension of `x`, as filtrations of type `μ - 1` on `A' ⊗[A] x.comapMkQ`.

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
* `Ideal.DemazureFiltration.map_N`: the steps of `G.map φ hB` are the `B`-spans of the images of
  the steps of `G`.
* `Ideal.DemazureFiltration.map_id`, `Ideal.DemazureFiltration.map_comp`,
  `Ideal.DemazureFiltration.map_baseChange`, `Ideal.DemazureFiltration.congr_lid_baseChange`:
  functoriality of base change.
* `Ideal.DemazureFiltration.reductionEquiv_toGrassmannian_baseChange`: base change commutes with
  `Ideal.DemazureFiltration.toGrassmannian`.
* `Ideal.DemazureFiltration.map_fiberBaseChangeEquiv_N`: `fiberBaseChangeEquiv` shifts the steps by
  one.
* `Ideal.DemazureFiltration.fiberBaseChangeEquiv_map`,
  `Ideal.DemazureFiltration.fiberBaseChangeEquiv_baseChange`: `fiberBaseChangeEquiv` is natural in
  the algebra, and base change commutes with `Ideal.DemazureFiltration.tail`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
-/

public section

open Finset Function Module TensorProduct
open scoped Module.Grassmannian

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

omit hI

section Map

variable {B C : Type*} [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]

/-- **Base change of Demazure filtrations along an algebra map.** For an `A`-algebra map
`φ : A' → B` with `B ⊗[A] I → B ⊗[A] A` injective, a Demazure filtration of type `μ` on
`A' ⊗[A] M` for `I A'` gives one on `B ⊗[A] M` for `I B`, whose steps are the `B`-spans of the
images of the given steps (`Ideal.DemazureFiltration.map_N`). -/
noncomputable def map (φ : A' →ₐ[A] B) (hB : Injective (I.subtype.lTensor B))
    (G : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M)) :
    (I.map (algebraMap A B)).DemazureFiltration μ (B ⊗[A] M) :=
  letI := φ.toAlgebra
  haveI : IsScalarTower A A' B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  congr (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq])
    (AlgebraTensorModule.cancelBaseChange A A' B B M)
    (G.baseChange B ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).2
      (Ideal.map_subtype_rTensor_injective ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).1 hB))))

variable (φ : A' →ₐ[A] B) (hB : Injective (I.subtype.lTensor B))
  (G : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M))

/-- The steps of the base change along `φ` are the `B`-spans of the images of the steps. -/
@[simp]
theorem map_N (i : ℕ) :
    (G.map φ hB).N i = Submodule.span B (φ.toLinearMap.rTensor M '' G.N i) := by
  let := φ.toAlgebra
  have : IsScalarTower A A' B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have hφ : IsScalarTower.toAlgHom A A' B = φ :=
    AlgHom.ext fun x ↦ congr($(RingHom.algebraMap_toAlgebra φ.toRingHom) x)
  simp only [map, congr_N, baseChange_N, Submodule.baseChange_eq_span, Submodule.map_span,
    Submodule.map_coe, ← Set.image_comp]
  refine congrArg _ (Set.image_congr fun x _ ↦ ?_)
  exact (AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor (1 : B) x).trans
    (by rw [hφ, one_smul])

/-- Base change along the identity does nothing. -/
@[simp]
theorem map_id (hA' : Injective (I.subtype.lTensor A')) : G.map (.id A A') hA' = G :=
  ext fun i ↦ by simp

/-- Base change along a composite is the iterated base change. -/
theorem map_comp (ψ : B →ₐ[A] C) (hC : Injective (I.subtype.lTensor C)) :
    G.map (ψ.comp φ) hC = (G.map φ hB).map ψ hC :=
  ext fun i ↦ by
    rw [map_N, map_N, map_N, Submodule.span_rTensor_image_span, ← Set.image_comp,
      AlgHom.comp_toLinearMap, LinearMap.rTensor_comp, LinearMap.coe_comp]

/-- Base changing `F` to `A'` and then along `φ : A' → B` is base changing it to `B`. -/
@[simp]
theorem map_baseChange (hA' : Injective (I.subtype.lTensor A')) :
    (F.baseChange A' hA').map φ hB = F.baseChange B hB :=
  ext fun i ↦ by
    simp only [map_N, baseChange_N, Submodule.baseChange_eq_span, Submodule.map_coe,
      Submodule.span_rTensor_image_span, ← Set.image_comp]
    exact congrArg _ (Set.image_congr fun x _ ↦ by simp)

end Map

/-- **Base change along `A` itself** recovers the filtration, under `A ⊗[A] M ≃ M`. -/
theorem congr_lid_baseChange :
    congr (by rw [Algebra.algebraMap_self, Ideal.map_id]) (TensorProduct.lid A M)
      (F.baseChange A (Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype)) = F :=
  ext fun i ↦ by
    simp [Submodule.baseChange_eq_span, ← TensorProduct.toLinearMap_symm_lid, ← Submodule.map_comp]

section FirstStep

universe w

variable {A' B : Type w} [CommRing A'] [Algebra A A'] [CommRing B] [Algebra A B]

/-- **The first step is natural in the base.** The first step of the base change of `G` along
`φ : A' → B`, read as a point over `B ⧸ I B` of the Grassmannian of `M`, is the image of the first
step of `G` under the map `A' ⧸ I A' → B ⧸ I B` induced by `φ`. -/
theorem map_reductionEquiv_toGrassmannian (φ : A' →ₐ[A] B)
    (h : I.map (algebraMap A A') ≤ (I.map (algebraMap A B)).comap φ)
    (hB : Injective (I.subtype.lTensor B))
    (G : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M)) :
    Grassmannian.map (Ideal.quotientMapₐ _ φ h) (Grassmannian.reductionEquiv _ G.toGrassmannian) =
      Grassmannian.reductionEquiv _ (G.map φ hB).toGrassmannian := by
  ext : 1
  rw [Grassmannian.toSubmodule_map_reductionEquiv, Grassmannian.toSubmodule_reductionEquiv,
    comapMkQ_toGrassmannian, comapMkQ_toGrassmannian, map_N, Submodule.span_rTensor_image_span,
    ← Set.image_comp, ← LinearMap.coe_comp, ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap,
    Ideal.quotient_map_comp_mkₐ]

/-- Over `A'`, the first step of `G` is the extension of a point `x` of the Grassmannian of
`M ⧸ I • M` exactly when `N 1` is the base change of `x.comapMkQ`. -/
theorem reductionEquiv_toGrassmannian_eq_iff
    {G : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M)}
    {x : G(#{j | 0 < μ j}, M ⧸ I • (⊤ : Submodule A M); A ⧸ I)} :
    Grassmannian.reductionEquiv _ G.toGrassmannian = x.reductionBaseChange A' ↔
      G.N 1 = x.comapMkQ.baseChange A' := by
  rw [Grassmannian.reductionEquiv_eq_reductionBaseChange_iff, comapMkQ_toGrassmannian]

/-- The first step of the base change of `F` is the extension of the first step of `F`. -/
@[simp]
theorem reductionEquiv_toGrassmannian_baseChange (hA' : Injective (I.subtype.lTensor A')) :
    Grassmannian.reductionEquiv _ (F.baseChange A' hA').toGrassmannian =
      F.toGrassmannian.reductionBaseChange A' :=
  reductionEquiv_toGrassmannian_eq_iff.2 (by simp)

/-- Base change along `φ : A' → B` preserves the filtrations whose first step is the extension of
`x`. -/
theorem reductionEquiv_toGrassmannian_map (φ : A' →ₐ[A] B) (hB : Injective (I.subtype.lTensor B))
    {G : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M)}
    {x : G(#{j | 0 < μ j}, M ⧸ I • (⊤ : Submodule A M); A ⧸ I)}
    (hG : Grassmannian.reductionEquiv _ G.toGrassmannian = x.reductionBaseChange A') :
    Grassmannian.reductionEquiv _ (G.map φ hB).toGrassmannian = x.reductionBaseChange B := by
  have h : I.map (algebraMap A A') ≤ (I.map (algebraMap A B)).comap φ :=
    Ideal.map_le_iff_le_comap.2 fun r hr ↦ by simpa using Ideal.mem_map_of_mem (algebraMap A B) hr
  rw [← map_reductionEquiv_toGrassmannian φ h hB, hG, Grassmannian.map_reductionBaseChange]

variable (x : G(#{j | 0 < μ j}, M ⧸ I • (⊤ : Submodule A M); A ⧸ I))
  (hA' : Injective (I.subtype.lTensor A'))

/-- The kernel of the extension of `x` to `A' ⧸ I A'`, as a submodule of `A' ⊗[A] M`, is the base
change of the kernel of `x`. -/
private noncomputable def kernelEquiv :
    ((Grassmannian.reductionEquiv _).symm (x.reductionBaseChange A')).comapMkQ ≃ₗ[A']
      A' ⊗[A] x.comapMkQ :=
  LinearEquiv.ofEq _ _ (x.comapMkQ_reductionEquiv_symm_reductionBaseChange.trans
      (by rw [Submodule.baseChange])) ≪≫ₗ
    (LinearEquiv.ofInjective (x.comapMkQ.subtype.baseChange A') (by
      rw [LinearMap.baseChange_eq_lTensor]
      exact x.lTensor_subtype_comapMkQ_injective hA')).symm

private theorem baseChange_subtype_comp_kernelEquiv :
    x.comapMkQ.subtype.baseChange A' ∘ₗ (kernelEquiv x hA').toLinearMap =
      ((Grassmannian.reductionEquiv _).symm (x.reductionBaseChange A')).comapMkQ.subtype := by
  ext z
  simp [kernelEquiv]

/-- **The fibres of the first step after base change.** Over an `A`-algebra `A'` with
`A' ⊗[A] I → A' ⊗[A] A` injective, the Demazure filtrations of type `μ` on `A' ⊗[A] M` whose first
step is the extension of `x` are the Demazure filtrations of type `μ - 1` on the base change
`A' ⊗[A] x.comapMkQ` of the kernel of `x`. The filtration `G'` attached to `G` is the one whose
`i`-th step maps onto `G.N (i + 1)` (`Ideal.DemazureFiltration.map_fiberBaseChangeEquiv_N`). -/
noncomputable def fiberBaseChangeEquiv :
    {G : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M) //
        Grassmannian.reductionEquiv _ G.toGrassmannian = x.reductionBaseChange A'} ≃
      (I.map (algebraMap A A')).DemazureFiltration (μ - 1) (A' ⊗[A] x.comapMkQ) :=
  (Equiv.subtypeEquivRight fun _ ↦ (Equiv.eq_symm_apply _).symm).trans <|
    (fiberEquiv _).trans <| congr rfl (kernelEquiv x hA')

/-- The steps of `fiberBaseChangeEquiv x hA' G` map onto the steps of `G`, shifted by one. -/
@[simp]
theorem map_fiberBaseChangeEquiv_N
    (G : {G : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M) //
      Grassmannian.reductionEquiv _ G.toGrassmannian = x.reductionBaseChange A'}) (i : ℕ) :
    ((fiberBaseChangeEquiv x hA' G).N i).map (x.comapMkQ.subtype.baseChange A') =
      G.val.N (i + 1) := by
  have hG : G.val.N 1 =
      ((Grassmannian.reductionEquiv _).symm (x.reductionBaseChange A')).comapMkQ := by
    rw [x.comapMkQ_reductionEquiv_symm_reductionBaseChange,
      reductionEquiv_toGrassmannian_eq_iff.1 G.property]
  conv_rhs => rw [← G.val.map_subtype_comap_N_succ hG i]
  simp [fiberBaseChangeEquiv, ← Submodule.map_comp, baseChange_subtype_comp_kernelEquiv]

/-- The steps of a filtration in the fibre are the images of the steps of the filtration of type
`μ - 1` it comes from. -/
@[simp]
theorem coe_fiberBaseChangeEquiv_symm_N_succ
    (G : (I.map (algebraMap A A')).DemazureFiltration (μ - 1) (A' ⊗[A] x.comapMkQ)) (i : ℕ) :
    ((fiberBaseChangeEquiv x hA').symm G).val.N (i + 1) =
      (G.N i).map (x.comapMkQ.subtype.baseChange A') := by
  rw [← map_fiberBaseChangeEquiv_N x hA', Equiv.apply_symm_apply]

/-- `fiberBaseChangeEquiv x hA' G` is the only Demazure filtration of type `μ - 1` whose steps map
onto the steps of `G`, shifted by one. -/
theorem fiberBaseChangeEquiv_eq_iff
    {G : {G : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M) //
      Grassmannian.reductionEquiv _ G.toGrassmannian = x.reductionBaseChange A'}}
    {H : (I.map (algebraMap A A')).DemazureFiltration (μ - 1) (A' ⊗[A] x.comapMkQ)} :
    fiberBaseChangeEquiv x hA' G = H ↔
      ∀ i, (H.N i).map (x.comapMkQ.subtype.baseChange A') = G.val.N (i + 1) := by
  refine ⟨fun h i ↦ h ▸ map_fiberBaseChangeEquiv_N x hA' G i, fun h ↦ ext fun i ↦ ?_⟩
  refine Submodule.map_injective_of_injective (f := x.comapMkQ.subtype.baseChange A') ?_
    ((map_fiberBaseChangeEquiv_N x hA' G i).trans (h i).symm)
  rw [LinearMap.baseChange_eq_lTensor]
  exact x.lTensor_subtype_comapMkQ_injective hA'

/-- **The fibres are compatible with base change.** Base change along `φ : A' → B` carries the
filtration of type `μ - 1` attached to `G` to the one attached to the base change of `G`. -/
theorem fiberBaseChangeEquiv_map (φ : A' →ₐ[A] B) (hB : Injective (I.subtype.lTensor B))
    (G : {G : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M) //
      Grassmannian.reductionEquiv _ G.toGrassmannian = x.reductionBaseChange A'}) :
    fiberBaseChangeEquiv x hB
        ⟨G.val.map φ hB, reductionEquiv_toGrassmannian_map φ hB G.property⟩ =
      (fiberBaseChangeEquiv x hA' G).map φ hB := by
  refine (fiberBaseChangeEquiv_eq_iff x hB).2 fun i ↦ ?_
  rw [map_N, map_N, ← map_fiberBaseChangeEquiv_N x hA' G i, Submodule.map_span, Submodule.map_coe,
    ← Set.image_comp, ← Set.image_comp]
  exact congrArg _ (Set.image_congr fun z _ ↦
    (LinearMap.rTensor_baseChange φ z x.comapMkQ.subtype).symm)

/-- **Base change commutes with taking the tail.** The filtration of type `μ - 1` attached to the
base change of `F` is the base change of the tail of `F`. -/
theorem fiberBaseChangeEquiv_baseChange :
    fiberBaseChangeEquiv F.toGrassmannian hA'
        ⟨F.baseChange A' hA', F.reductionEquiv_toGrassmannian_baseChange hA'⟩ =
      (F.tail F.comapMkQ_toGrassmannian.symm).baseChange A' hA' := by
  refine (fiberBaseChangeEquiv_eq_iff _ hA').2 fun i ↦ ?_
  rw [baseChange_N, baseChange_N, tail_N, ← Submodule.baseChange_map,
    F.map_subtype_comap_N_succ F.comapMkQ_toGrassmannian.symm]

end FirstStep

end Ideal.DemazureFiltration
