/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.LinearAlgebra.Dimension.Prod
public import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import TauCeti.LinearAlgebra.Prod

/-!
# Involutions and the doubling of kernels, cokernels and indices

Let `σ_X` and `σ_Y` be continuous linear involutions of topological vector spaces `X` and `Y`
over a field in which `2 ≠ 0`, and let `J_X`, `J_Y` be continuous linear maps with `J² = -1` that
anticommute with them. A continuous linear operator `T : X →L Y` commuting with `σ` maps each
eigenspace `ker (σ_X - μ)` into `ker (σ_Y - μ)`. Splitting `X` and `Y` into their `±1`-eigenspaces
conjugates `T` to the product of its two restrictions, and `J` exchanges the two eigenspaces. If `T`
also commutes with `J`, this conjugates the restriction to the `1`-eigenspaces to the restriction to
the `-1`-eigenspaces. Hence the kernel and the cokernel of `T` have twice the dimension of those of
its restriction to the `1`-eigenspaces, and the index doubles. None of this needs any Fredholm
hypothesis; the corresponding statement about Fredholmness is
`TauCeti.Analysis.Fredholm.Involution`.

This is the abstract form of the doubling step for real Cauchy–Riemann operators with totally real
boundary conditions, McDuff–Salamon, *J-holomorphic Curves and Symplectic Topology*, proof of
Theorem C.1.10: the operator on the doubled bundle commutes with the lifted reflection `τ` and
with multiplication by `i`, which anticommutes with `τ`, and the `τ`-invariant part is the operator
with the boundary condition.

## Main declarations

* `ContinuousLinearMap.restrictEigenspace`: the restriction of an intertwining operator to
  eigenspaces with the same eigenvalue, bijective when the operator is
  (`ContinuousLinearMap.restrictEigenspace_bijective`).
* `ContinuousLinearMap.restrictEigenspace_comp_ofInjective`: injective operators onto the
  `μ`-eigenspaces which conjugate an operator `T₀` to `T` conjugate `T₀` to the restriction of `T`,
  so they identify its kernel and cokernel with those of `T₀`
  (`ContinuousLinearMap.finrank_ker_restrictEigenspace_eq_of_comp_eq`,
  `ContinuousLinearMap.finrank_coker_restrictEigenspace_eq_of_comp_eq`).
* `ContinuousLinearMap.equivEigenspaceProd`: the splitting `X ≃L ker (σ - 1) × ker (σ + 1)` of a
  space by a continuous linear involution, and `ContinuousLinearMap.equivEigenspaceProd_comp`,
  which conjugates an intertwining operator to the product of its restrictions, with its
  linear-map form `ContinuousLinearMap.prodMap_comp_equivEigenspaceProd`; so the operator is
  bijective exactly when both restrictions are
  (`ContinuousLinearMap.bijective_iff_bijective_restrictEigenspace_one_and_neg_one`), and both
  restrictions have finite-dimensional kernels and cokernels when the operator does
  (`ContinuousLinearMap.finiteDimensional_restrictEigenspace`), whose dimensions add up to those
  of the operator (`ContinuousLinearMap.finrank_ker_eq_finrank_ker_restrictEigenspace_add`,
  `ContinuousLinearMap.finrank_coker_eq_finrank_coker_restrictEigenspace_add`). If injective maps
  onto the `1`-eigenspaces conjugate an operator `T₀` with the kernel and cokernel dimensions of
  `T` to `T`, the restriction of `T` to the `-1`-eigenspaces is bijective
  (`ContinuousLinearMap.bijective_restrictEigenspace_neg_one_of_comp_eq`).
* `ContinuousLinearEquiv.restrictEigenspace`: an isomorphism `g : X ≃L Y` with
  `g ∘ σ_X = σ_Y ∘ g` maps the `μ`-eigenspace of `σ_X` onto the `μ`-eigenspace of `σ_Y`.
* `ContinuousLinearMap.eigenspaceNegEquiv`: a map `J` with `J² = -1` anticommuting with `σ`
  identifies the `μ`- and `-μ`-eigenspaces of `σ`, and
  `ContinuousLinearMap.restrictEigenspace_comp_eigenspaceNegEquiv` intertwines the restrictions.
* `ContinuousLinearEquiv.restrictEigenspaceNeg`: more generally, an isomorphism `g : X ≃L Y` with
  `σ_Y ∘ g = -(g ∘ σ_X)` maps the `μ`-eigenspace of `σ_X` onto the `-μ`-eigenspace of `σ_Y`, and
  `ContinuousLinearMap.restrictEigenspace_comp_restrictEigenspaceNeg` intertwines the restrictions
  of operators conjugated by such isomorphisms.
* `ContinuousLinearMap.finrank_ker_eq_two_mul_finrank_ker_restrictEigenspace`,
  `ContinuousLinearMap.finrank_coker_eq_two_mul_finrank_coker_restrictEigenspace` and
  `ContinuousLinearMap.index_eq_two_mul_index_restrictEigenspace`: the kernel, cokernel and index
  double.
-/

public section

namespace ContinuousLinearMap

open Module Module.End

section Restrict

variable {𝕜 X Y : Type*} [CommRing 𝕜]
variable [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
variable [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]

/-- An operator `T` intertwining `σX` and `σY` maps the `μ`-eigenspace of `σX` into the
`μ`-eigenspace of `σY`; this is the restricted operator. -/
def restrictEigenspace (T : X →L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hT : T.comp σX = σY.comp T) (μ : 𝕜) :
    eigenspace (σX : End 𝕜 X) μ →L[𝕜] eigenspace (σY : End 𝕜 Y) μ :=
  T.restrict fun _ hx ↦
    mapsTo_genEigenspace_of_comp (T : X →ₗ[𝕜] Y) congr(toLinearMap $hT.symm) μ 1 hx

@[simp]
lemma coe_restrictEigenspace_apply (T : X →L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hT : T.comp σX = σY.comp T) (μ : 𝕜) (x : eigenspace (σX : End 𝕜 X) μ) :
    (T.restrictEigenspace hT μ x : Y) = T x := by
  rfl

/-- The restriction to `μ`-eigenspaces of a bijective operator intertwining `σX` and `σY` is
bijective: the preimage `x` of a `μ`-eigenvector `y` satisfies `T (σX x) = σY y = T (μ • x)`. -/
theorem restrictEigenspace_bijective {T : X →L[𝕜] Y} (hb : Function.Bijective T)
    {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y} (hT : T.comp σX = σY.comp T) (μ : 𝕜) :
    Function.Bijective (T.restrictEigenspace hT μ) := by
  refine ⟨fun x y h ↦ Subtype.ext (hb.1 (congrArg Subtype.val h)), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hb.2 y
  have hy : σY (T x) = μ • T x := by simpa [hx] using mem_eigenspace_iff.1 y.property
  refine ⟨⟨x, mem_eigenspace_iff.2 (hb.1 ?_)⟩, Subtype.ext hx⟩
  simpa [hy] using congr($hT x)

variable {X₀ Y₀ : Type*}
variable [AddCommGroup X₀] [Module 𝕜 X₀] [TopologicalSpace X₀]
variable [AddCommGroup Y₀] [Module 𝕜 Y₀] [TopologicalSpace Y₀]

/-- Let `T` intertwine `σX` and `σY`, and let `P` and `Q` be injective operators onto the
`μ`-eigenspaces of `σX` and `σY` which conjugate an operator `T₀` to `T`. Then the linear
isomorphisms onto the eigenspaces given by `P` and `Q` conjugate `T₀` to the restriction of `T` to
the `μ`-eigenspaces. -/
theorem restrictEigenspace_comp_ofInjective {T : X →L[𝕜] Y} {σX : X →L[𝕜] X}
    {σY : Y →L[𝕜] Y} (hT : T.comp σX = σY.comp T) {μ : 𝕜} {T₀ : X₀ →L[𝕜] Y₀}
    {P : X₀ →L[𝕜] X} {Q : Y₀ →L[𝕜] Y} (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPr : LinearMap.range (P : X₀ →ₗ[𝕜] X) = eigenspace (σX : End 𝕜 X) μ)
    (hQr : LinearMap.range (Q : Y₀ →ₗ[𝕜] Y) = eigenspace (σY : End 𝕜 Y) μ)
    (hTP : T.comp P = Q.comp T₀) :
    (T.restrictEigenspace hT μ : eigenspace (σX : End 𝕜 X) μ →ₗ[𝕜] eigenspace (σY : End 𝕜 Y) μ) ∘ₗ
        ((LinearEquiv.ofInjective (P : X₀ →ₗ[𝕜] X) hP).trans (LinearEquiv.ofEq _ _ hPr) :
          X₀ →ₗ[𝕜] eigenspace (σX : End 𝕜 X) μ) =
      ((LinearEquiv.ofInjective (Q : Y₀ →ₗ[𝕜] Y) hQ).trans (LinearEquiv.ofEq _ _ hQr) :
          Y₀ →ₗ[𝕜] eigenspace (σY : End 𝕜 Y) μ) ∘ₗ (T₀ : X₀ →ₗ[𝕜] Y₀) :=
  LinearMap.ext fun x ↦ Subtype.ext congr($hTP x)

/-- **Kernels on eigenspaces through a conjugate operator.** Let `T` intertwine `σX` and `σY`, and
let `P` and `Q` be injective operators onto the `μ`-eigenspaces of `σX` and `σY` which conjugate
an operator `T₀` to `T`. Then the kernel of the restriction of `T` to the `μ`-eigenspaces has the
dimension of the kernel of `T₀`. -/
theorem finrank_ker_restrictEigenspace_eq_of_comp_eq {T : X →L[𝕜] Y} {σX : X →L[𝕜] X}
    {σY : Y →L[𝕜] Y} (hT : T.comp σX = σY.comp T) {μ : 𝕜} {T₀ : X₀ →L[𝕜] Y₀}
    {P : X₀ →L[𝕜] X} {Q : Y₀ →L[𝕜] Y} (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPr : LinearMap.range (P : X₀ →ₗ[𝕜] X) = eigenspace (σX : End 𝕜 X) μ)
    (hQr : LinearMap.range (Q : Y₀ →ₗ[𝕜] Y) = eigenspace (σY : End 𝕜 Y) μ)
    (hTP : T.comp P = Q.comp T₀) :
    finrank 𝕜 (T.restrictEigenspace hT μ).ker = finrank 𝕜 T₀.ker :=
  (LinearMap.kerEquivOfComp _ _ (restrictEigenspace_comp_ofInjective hT hP hQ hPr hQr
    hTP).symm).finrank_eq.symm

/-- **Cokernels on eigenspaces through a conjugate operator.** Let `T` intertwine `σX` and `σY`,
and let `P` and `Q` be injective operators onto the `μ`-eigenspaces of `σX` and `σY` which
conjugate an operator `T₀` to `T`. Then the cokernel of the restriction of `T` to the
`μ`-eigenspaces has the dimension of the cokernel of `T₀`. -/
theorem finrank_coker_restrictEigenspace_eq_of_comp_eq {T : X →L[𝕜] Y} {σX : X →L[𝕜] X}
    {σY : Y →L[𝕜] Y} (hT : T.comp σX = σY.comp T) {μ : 𝕜} {T₀ : X₀ →L[𝕜] Y₀}
    {P : X₀ →L[𝕜] X} {Q : Y₀ →L[𝕜] Y} (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPr : LinearMap.range (P : X₀ →ₗ[𝕜] X) = eigenspace (σX : End 𝕜 X) μ)
    (hQr : LinearMap.range (Q : Y₀ →ₗ[𝕜] Y) = eigenspace (σY : End 𝕜 Y) μ)
    (hTP : T.comp P = Q.comp T₀) :
    finrank 𝕜 (eigenspace (σY : End 𝕜 Y) μ ⧸ (T.restrictEigenspace hT μ).range) =
      finrank 𝕜 (Y₀ ⧸ T₀.range) :=
  (LinearMap.cokerEquivOfComp _ _ (restrictEigenspace_comp_ofInjective hT hP hQ hPr hQr
    hTP).symm).finrank_eq.symm

end Restrict

section Involution

variable {𝕜 X : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
variable [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
variable [ContinuousConstSMul 𝕜 X]

/-- A continuous linear involution `σ` splits `X` as the product of its `1`- and
`-1`-eigenspaces, through `x ↦ (2⁻¹ • (x + σ x), 2⁻¹ • (x - σ x))`. -/
noncomputable def equivEigenspaceProd (σ : X →L[𝕜] X) (hσ : Function.Involutive σ) :
    X ≃L[𝕜] eigenspace (σ : End 𝕜 X) 1 × eigenspace (σ : End 𝕜 X) (-1) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((((2 : 𝕜)⁻¹ • (ContinuousLinearMap.id 𝕜 X + σ)).codRestrict _ fun x ↦ by
        rw [mem_eigenspace_iff]
        simp [hσ x, add_comm]).prod
      (((2 : 𝕜)⁻¹ • (ContinuousLinearMap.id 𝕜 X - σ)).codRestrict _ fun x ↦ by
        rw [mem_eigenspace_iff]
        simp [hσ x, smul_sub]
        abel))
    ((Submodule.subtypeL _).coprod (Submodule.subtypeL _))
    (ContinuousLinearMap.ext fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
      rw [mem_eigenspace_iff] at ha hb
      simp only [coe_coe, one_smul, neg_smul] at ha hb
      ext <;>
      simp [ha, hb, ← add_smul, ← two_mul, mul_inv_cancel₀ (two_ne_zero (α := 𝕜))])
    (ContinuousLinearMap.ext fun x ↦ by
      have h2 : x + σ x + (x - σ x) = (2 : 𝕜) • x := by module
      simp only [comp_apply, coprod_apply, prod_apply,
        Submodule.subtypeL_apply, coe_codRestrict_apply, smul_apply, add_apply, sub_apply,
        id_apply]
      rw [← smul_add, h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])

@[simp]
lemma coe_equivEigenspaceProd_fst (σ : X →L[𝕜] X) (hσ : Function.Involutive σ) (x : X) :
    ((equivEigenspaceProd σ hσ x).1 : X) = (2 : 𝕜)⁻¹ • (x + σ x) := by
  rfl

@[simp]
lemma coe_equivEigenspaceProd_snd (σ : X →L[𝕜] X) (hσ : Function.Involutive σ) (x : X) :
    ((equivEigenspaceProd σ hσ x).2 : X) = (2 : 𝕜)⁻¹ • (x - σ x) := by
  rfl

@[simp]
lemma equivEigenspaceProd_symm_apply (σ : X →L[𝕜] X) (hσ : Function.Involutive σ)
    (p : eigenspace (σ : End 𝕜 X) 1 × eigenspace (σ : End 𝕜 X) (-1)) :
    (equivEigenspaceProd σ hσ).symm p = (p.1 : X) + p.2 := by
  rfl

variable {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
variable [ContinuousConstSMul 𝕜 Y]

/-- Splitting by the involutions conjugates an intertwining operator to the product of its
restrictions to the `1`- and `-1`-eigenspaces. -/
lemma equivEigenspaceProd_comp (T : X →L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hσX : Function.Involutive σX) (hσY : Function.Involutive σY) (hT : T.comp σX = σY.comp T) :
    (equivEigenspaceProd σY hσY : Y →L[𝕜] _).comp T =
      ((T.restrictEigenspace hT 1).prodMap (T.restrictEigenspace hT (-1))).comp
        (equivEigenspaceProd σX hσX : X →L[𝕜] _) := by
  have hTx (x : X) : T (σX x) = σY (T x) := congr($hT x)
  ext x
  · simp [hTx]
  · simp [hTx]

/-- `ContinuousLinearMap.equivEigenspaceProd_comp` as a commuting square of linear maps: the form
along which linear-algebraic constructions such as determinant lines are transported. -/
theorem prodMap_comp_equivEigenspaceProd (T : X →L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hσX : Function.Involutive σX) (hσY : Function.Involutive σY) (hT : T.comp σX = σY.comp T) :
    (T.restrictEigenspace hT 1 : eigenspace (σX : End 𝕜 X) 1 →ₗ[𝕜]
          eigenspace (σY : End 𝕜 Y) 1).prodMap
        (T.restrictEigenspace hT (-1) : eigenspace (σX : End 𝕜 X) (-1) →ₗ[𝕜]
          eigenspace (σY : End 𝕜 Y) (-1)) ∘ₗ
        (equivEigenspaceProd σX hσX).toLinearEquiv.toLinearMap =
      (equivEigenspaceProd σY hσY).toLinearEquiv.toLinearMap ∘ₗ (T : X →ₗ[𝕜] Y) :=
  congr(toLinearMap $(equivEigenspaceProd_comp T hσX hσY hT)).symm

/-- An operator intertwining the involutions is bijective if and only if its restrictions to the
`1`- and `-1`-eigenspaces are, since splitting conjugates it to their product. -/
theorem bijective_iff_bijective_restrictEigenspace_one_and_neg_one (T : X →L[𝕜] Y)
    {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y} (hσX : Function.Involutive σX)
    (hσY : Function.Involutive σY) (hT : T.comp σX = σY.comp T) :
    Function.Bijective T ↔ Function.Bijective (T.restrictEigenspace hT 1) ∧
      Function.Bijective (T.restrictEigenspace hT (-1)) := by
  have h := congr(⇑$(equivEigenspaceProd_comp T hσX hσY hT))
  simp only [coe_comp, ContinuousLinearEquiv.coe_coe, coe_prodMap'] at h
  rw [← (equivEigenspaceProd σY hσY).bijective.of_comp_iff', h,
    Function.Bijective.of_comp_iff _ (equivEigenspaceProd σX hσX).bijective, Prod.map_bijective]

/-- The kernel of an operator intertwining the involutions has the total dimension of the kernels
of its restrictions to the `1`- and `-1`-eigenspaces, when these are finite-dimensional, since
splitting conjugates it to their product. -/
theorem finrank_ker_eq_finrank_ker_restrictEigenspace_add (T : X →L[𝕜] Y) {σX : X →L[𝕜] X}
    {σY : Y →L[𝕜] Y} (hσX : Function.Involutive σX) (hσY : Function.Involutive σY)
    (hT : T.comp σX = σY.comp T) [FiniteDimensional 𝕜 (T.restrictEigenspace hT 1).ker]
    [FiniteDimensional 𝕜 (T.restrictEigenspace hT (-1)).ker] :
    finrank 𝕜 T.ker = finrank 𝕜 (T.restrictEigenspace hT 1).ker +
      finrank 𝕜 (T.restrictEigenspace hT (-1)).ker := by
  have hconj := congr(toLinearMap $(equivEigenspaceProd_comp T hσX hσY hT))
  simp only [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap] at hconj
  rw [(LinearMap.kerEquivOfComp _ _ hconj).finrank_eq, coe_prodMap,
    (LinearMap.kerProdMapEquiv _ _).finrank_eq, finrank_prod]

/-- The cokernel of an operator intertwining the involutions has the total dimension of the
cokernels of its restrictions to the `1`- and `-1`-eigenspaces, when these are finite-dimensional,
since splitting conjugates it to their product. -/
theorem finrank_coker_eq_finrank_coker_restrictEigenspace_add (T : X →L[𝕜] Y) {σX : X →L[𝕜] X}
    {σY : Y →L[𝕜] Y} (hσX : Function.Involutive σX) (hσY : Function.Involutive σY)
    (hT : T.comp σX = σY.comp T)
    [FiniteDimensional 𝕜 (eigenspace (σY : End 𝕜 Y) 1 ⧸ (T.restrictEigenspace hT 1).range)]
    [FiniteDimensional 𝕜 (eigenspace (σY : End 𝕜 Y) (-1) ⧸ (T.restrictEigenspace hT (-1)).range)] :
    finrank 𝕜 (Y ⧸ T.range) =
      finrank 𝕜 (eigenspace (σY : End 𝕜 Y) 1 ⧸ (T.restrictEigenspace hT 1).range) +
        finrank 𝕜 (eigenspace (σY : End 𝕜 Y) (-1) ⧸ (T.restrictEigenspace hT (-1)).range) := by
  have hconj := congr(toLinearMap $(equivEigenspaceProd_comp T hσX hσY hT))
  simp only [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap] at hconj
  rw [(LinearMap.cokerEquivOfComp _ _ hconj).finrank_eq, coe_prodMap,
    (LinearMap.cokerProdMapEquiv _ _).finrank_eq, finrank_prod]

/-- The restrictions to the `1`- and `-1`-eigenspaces of an operator intertwining the involutions
have finite-dimensional kernels and cokernels when the operator does, since splitting conjugates
it to their product. -/
theorem finiteDimensional_restrictEigenspace (T : X →L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hσX : Function.Involutive σX) (hσY : Function.Involutive σY) (hT : T.comp σX = σY.comp T)
    [FiniteDimensional 𝕜 T.ker] [FiniteDimensional 𝕜 (Y ⧸ T.range)] :
    FiniteDimensional 𝕜 (T.restrictEigenspace hT 1).ker ∧
      FiniteDimensional 𝕜 (T.restrictEigenspace hT (-1)).ker ∧
      FiniteDimensional 𝕜 (eigenspace (σY : End 𝕜 Y) 1 ⧸ (T.restrictEigenspace hT 1).range) ∧
      FiniteDimensional 𝕜
        (eigenspace (σY : End 𝕜 Y) (-1) ⧸ (T.restrictEigenspace hT (-1)).range) := by
  have hconj := (prodMap_comp_equivEigenspaceProd T hσX hσY hT).symm
  have hker := Module.Finite.equiv
    ((LinearMap.kerEquivOfComp _ _ hconj).trans (LinearMap.kerProdMapEquiv _ _))
  have hcoker := Module.Finite.equiv
    ((LinearMap.cokerEquivOfComp _ _ hconj).trans (LinearMap.cokerProdMapEquiv _ _))
  exact ⟨Module.Finite.of_surjective (hM := hker) _ LinearMap.fst_surjective,
    Module.Finite.of_surjective (hM := hker) _ LinearMap.snd_surjective,
    Module.Finite.of_surjective (hM := hcoker) _ LinearMap.fst_surjective,
    Module.Finite.of_surjective (hM := hcoker) _ LinearMap.snd_surjective⟩

/-- **The anti-invariant part of an operator with the kernel and cokernel of its invariant part.**
Let `T` intertwine the involutions `σX` and `σY`, with finite-dimensional kernel and cokernel, and
let `P` and `Q` be injective operators onto the `1`-eigenspaces which conjugate an operator `T₀` to
`T`. If the kernels of `T` and `T₀` have the same dimension, and so do their cokernels, then the
restriction of `T` to the `-1`-eigenspaces is bijective: its kernel and cokernel account for the
difference between those of `T` and of its restriction to the `1`-eigenspaces, which are those of
`T₀`. On a cover whose deck transformations determine the involution, with `P` and `Q` the
pullbacks, this says that an operator with the kernel and cokernel dimensions of the operator
downstairs is bijective on the sections that are not pulled back. -/
theorem bijective_restrictEigenspace_neg_one_of_comp_eq (T : X →L[𝕜] Y) {σX : X →L[𝕜] X}
    {σY : Y →L[𝕜] Y} (hσX : Function.Involutive σX) (hσY : Function.Involutive σY)
    (hT : T.comp σX = σY.comp T) [FiniteDimensional 𝕜 T.ker] [FiniteDimensional 𝕜 (Y ⧸ T.range)]
    {X₀ Y₀ : Type*} [AddCommGroup X₀] [Module 𝕜 X₀] [TopologicalSpace X₀] [AddCommGroup Y₀]
    [Module 𝕜 Y₀] [TopologicalSpace Y₀] {T₀ : X₀ →L[𝕜] Y₀} {P : X₀ →L[𝕜] X} {Q : Y₀ →L[𝕜] Y}
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPr : LinearMap.range (P : X₀ →ₗ[𝕜] X) = eigenspace (σX : End 𝕜 X) 1)
    (hQr : LinearMap.range (Q : Y₀ →ₗ[𝕜] Y) = eigenspace (σY : End 𝕜 Y) 1)
    (hTP : T.comp P = Q.comp T₀) (hker : finrank 𝕜 T.ker = finrank 𝕜 T₀.ker)
    (hcoker : finrank 𝕜 (Y ⧸ T.range) = finrank 𝕜 (Y₀ ⧸ T₀.range)) :
    Function.Bijective (T.restrictEigenspace hT (-1)) := by
  obtain ⟨_, _, _, _⟩ := T.finiteDimensional_restrictEigenspace hσX hσY hT
  have h₁ := finrank_ker_eq_finrank_ker_restrictEigenspace_add T hσX hσY hT
  have h₂ := finrank_coker_eq_finrank_coker_restrictEigenspace_add T hσX hσY hT
  rw [finrank_ker_restrictEigenspace_eq_of_comp_eq hT hP hQ hPr hQr hTP] at h₁
  rw [finrank_coker_restrictEigenspace_eq_of_comp_eq hT hP hQ hPr hQr hTP] at h₂
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega)), ?_⟩
  rw [← coe_coe, ← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  exact (Module.finrank_zero_iff (R := 𝕜)).1 (by omega)

end Involution

end ContinuousLinearMap

/-! ### Isomorphisms commuting or anticommuting with the involutions -/

namespace ContinuousLinearEquiv

open Module Module.End

section Commute

variable {𝕜 X Y : Type*} [CommRing 𝕜]
variable [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
variable [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]

/-- An isomorphism `g : X ≃L Y` intertwining `σX` and `σY` maps the `μ`-eigenspace of `σX`
isomorphically onto the `μ`-eigenspace of `σY`, with inverse the restriction of `g⁻¹`. -/
def restrictEigenspace (g : X ≃L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hg : (g : X →L[𝕜] Y).comp σX = σY.comp (g : X →L[𝕜] Y)) (μ : 𝕜) :
    eigenspace (σX : End 𝕜 X) μ ≃L[𝕜] eigenspace (σY : End 𝕜 Y) μ :=
  ContinuousLinearEquiv.ofContinuousLinearMap ((g : X →L[𝕜] Y).restrictEigenspace hg μ)
    ((g.symm : Y →L[𝕜] X).restrictEigenspace (ContinuousLinearMap.ext fun y ↦ g.injective <| by
      simpa using congr($hg (g.symm y)).symm) μ)
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext (by simp))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext (by simp))

@[simp]
lemma coe_restrictEigenspace_apply (g : X ≃L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hg : (g : X →L[𝕜] Y).comp σX = σY.comp (g : X →L[𝕜] Y)) (μ : 𝕜)
    (x : eigenspace (σX : End 𝕜 X) μ) :
    (g.restrictEigenspace hg μ x : Y) = g x :=
  (rfl)

@[simp]
lemma coe_restrictEigenspace_symm_apply (g : X ≃L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hg : (g : X →L[𝕜] Y).comp σX = σY.comp (g : X →L[𝕜] Y)) (μ : 𝕜)
    (y : eigenspace (σY : End 𝕜 Y) μ) :
    ((g.restrictEigenspace hg μ).symm y : X) = g.symm y :=
  (rfl)

end Commute

section Anticommute

variable {𝕜 X Y : Type*} [CommRing 𝕜]
variable [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
variable [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

/-- An isomorphism `g : X ≃L Y` anticommuting with `σX` and `σY`, that is `σY ∘ g = -(g ∘ σX)`,
maps the `μ`-eigenspace of `σX` isomorphically onto the `-μ`-eigenspace of `σY`, with inverse the
restriction of `g⁻¹`. -/
def restrictEigenspaceNeg (g : X ≃L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hg : σY.comp (g : X →L[𝕜] Y) = -(g : X →L[𝕜] Y).comp σX) (μ : 𝕜) :
    eigenspace (σX : End 𝕜 X) μ ≃L[𝕜] eigenspace (σY : End 𝕜 Y) (-μ) :=
  have hgx (x : X) : σY (g x) = -g (σX x) := congr($hg x)
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((g : X →L[𝕜] Y).restrict fun x hx ↦ by
      rw [mem_eigenspace_iff] at hx ⊢
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe] at hx ⊢
      rw [hgx, hx, map_smul, neg_smul])
    ((g.symm : Y →L[𝕜] X).restrict fun y hy ↦ by
      rw [mem_eigenspace_iff] at hy ⊢
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe] at hy ⊢
      have hy' := hgx (g.symm y)
      rw [g.apply_symm_apply, hy, neg_smul, neg_inj] at hy'
      exact g.injective (by rw [map_smul, g.apply_symm_apply, hy']))
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext (by simp))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext (by simp))

@[simp]
lemma coe_restrictEigenspaceNeg_apply (g : X ≃L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hg : σY.comp (g : X →L[𝕜] Y) = -(g : X →L[𝕜] Y).comp σX) (μ : 𝕜)
    (x : eigenspace (σX : End 𝕜 X) μ) :
    (g.restrictEigenspaceNeg hg μ x : Y) = g x :=
  (rfl)

@[simp]
lemma coe_restrictEigenspaceNeg_symm_apply (g : X ≃L[𝕜] Y) {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y}
    (hg : σY.comp (g : X →L[𝕜] Y) = -(g : X →L[𝕜] Y).comp σX) (μ : 𝕜)
    (y : eigenspace (σY : End 𝕜 Y) (-μ)) :
    ((g.restrictEigenspaceNeg hg μ).symm y : X) = g.symm y :=
  (rfl)

end Anticommute

end ContinuousLinearEquiv

namespace ContinuousLinearMap

open Module Module.End

section Anticommute

variable {𝕜 X : Type*} [CommRing 𝕜]
variable [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]

/-- A continuous linear map `J` with `J² = -1` anticommuting with `σ` maps the `μ`-eigenspace of
`σ` isomorphically onto its `-μ`-eigenspace, with inverse `-J`
(`ContinuousLinearEquiv.restrictEigenspaceNeg` for the isomorphism `J`). -/
def eigenspaceNegEquiv {σ J : X →L[𝕜] X} (hJ : J.comp J = -ContinuousLinearMap.id 𝕜 X)
    (hJσ : σ.comp J = -J.comp σ) (μ : 𝕜) :
    eigenspace (σ : End 𝕜 X) μ ≃L[𝕜] eigenspace (σ : End 𝕜 X) (-μ) :=
  (ContinuousLinearEquiv.ofContinuousLinearMap J (-J)
    (by simpa using congr(-$hJ)) (by simpa using congr(-$hJ))).restrictEigenspaceNeg hJσ μ

@[simp]
lemma coe_eigenspaceNegEquiv_apply {σ J : X →L[𝕜] X}
    (hJ : J.comp J = -ContinuousLinearMap.id 𝕜 X) (hJσ : σ.comp J = -J.comp σ) (μ : 𝕜)
    (x : eigenspace (σ : End 𝕜 X) μ) :
    (eigenspaceNegEquiv hJ hJσ μ x : X) = J x := by
  rfl

@[simp]
lemma coe_eigenspaceNegEquiv_symm_apply {σ J : X →L[𝕜] X}
    (hJ : J.comp J = -ContinuousLinearMap.id 𝕜 X) (hJσ : σ.comp J = -J.comp σ) (μ : 𝕜)
    (y : eigenspace (σ : End 𝕜 X) (-μ)) :
    ((eigenspaceNegEquiv hJ hJσ μ).symm y : X) = -J y := by
  rfl

variable {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

variable {X' Y' : Type*}
variable [AddCommGroup X'] [Module 𝕜 X'] [TopologicalSpace X'] [IsTopologicalAddGroup X']
variable [AddCommGroup Y'] [Module 𝕜 Y'] [TopologicalSpace Y'] [IsTopologicalAddGroup Y']

omit [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y] in
/-- If isomorphisms `g` and `g'` anticommuting with the involutions conjugate an operator `T`
commuting with them to an operator `T'`, `T' ∘ g = g' ∘ T`, then they conjugate the restriction of
`T` to the `μ`-eigenspaces to the restriction of `T'` to the `-μ`-eigenspaces
(`ContinuousLinearEquiv.restrictEigenspaceNeg`). -/
lemma restrictEigenspace_comp_restrictEigenspaceNeg {T : X →L[𝕜] Y} {T' : X' →L[𝕜] Y'}
    {σX : X →L[𝕜] X} {σY : Y →L[𝕜] Y} {σX' : X' →L[𝕜] X'} {σY' : Y' →L[𝕜] Y'}
    (hT : T.comp σX = σY.comp T) (hT' : T'.comp σX' = σY'.comp T') {g : X ≃L[𝕜] X'}
    {g' : Y ≃L[𝕜] Y'} (hg : σX'.comp (g : X →L[𝕜] X') = -(g : X →L[𝕜] X').comp σX)
    (hg' : σY'.comp (g' : Y →L[𝕜] Y') = -(g' : Y →L[𝕜] Y').comp σY)
    (hTg : T'.comp (g : X →L[𝕜] X') = (g' : Y →L[𝕜] Y').comp T) (μ : 𝕜) :
    (T'.restrictEigenspace hT' (-μ)).comp (g.restrictEigenspaceNeg hg μ : _ →L[𝕜] _) =
      (g'.restrictEigenspaceNeg hg' μ : _ →L[𝕜] _).comp (T.restrictEigenspace hT μ) := by
  ext x
  simpa using congr($hTg x)

/-- An operator commuting with `σ` and `J` intertwines its restrictions to the `μ`- and
`-μ`-eigenspaces through `eigenspaceNegEquiv` (the case `g = J` of
`ContinuousLinearMap.restrictEigenspace_comp_restrictEigenspaceNeg`). -/
lemma restrictEigenspace_comp_eigenspaceNegEquiv (T : X →L[𝕜] Y) {σX JX : X →L[𝕜] X}
    {σY JY : Y →L[𝕜] Y} (hJX : JX.comp JX = -ContinuousLinearMap.id 𝕜 X)
    (hJσX : σX.comp JX = -JX.comp σX) (hJY : JY.comp JY = -ContinuousLinearMap.id 𝕜 Y)
    (hJσY : σY.comp JY = -JY.comp σY) (hT : T.comp σX = σY.comp T)
    (hTJ : T.comp JX = JY.comp T) (μ : 𝕜) :
    (T.restrictEigenspace hT (-μ)).comp (eigenspaceNegEquiv hJX hJσX μ : _ →L[𝕜] _) =
      (eigenspaceNegEquiv hJY hJσY μ : _ →L[𝕜] _).comp (T.restrictEigenspace hT μ) := by
  apply restrictEigenspace_comp_restrictEigenspaceNeg
  exact hTJ

end Anticommute

section Doubling

variable {𝕜 X Y : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
variable [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
variable [ContinuousConstSMul 𝕜 X]
variable [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
variable [ContinuousConstSMul 𝕜 Y]
variable {σX JX : X →L[𝕜] X} {σY JY : Y →L[𝕜] Y}

/-- The kernel of an operator commuting with the involutions `σ` and the anticommuting maps `J`
has twice the dimension of the kernel of its restriction to the `1`-eigenspaces. If the kernel is
infinite-dimensional, both sides vanish. -/
theorem finrank_ker_eq_two_mul_finrank_ker_restrictEigenspace (T : X →L[𝕜] Y)
    (hσX : Function.Involutive σX) (hσY : Function.Involutive σY)
    (hJX : JX.comp JX = -ContinuousLinearMap.id 𝕜 X) (hJσX : σX.comp JX = -JX.comp σX)
    (hJY : JY.comp JY = -ContinuousLinearMap.id 𝕜 Y) (hJσY : σY.comp JY = -JY.comp σY)
    (hT : T.comp σX = σY.comp T) (hTJ : T.comp JX = JY.comp T) :
    finrank 𝕜 T.ker = 2 * finrank 𝕜 (T.restrictEigenspace hT 1).ker := by
  have hconj := congr(toLinearMap $(equivEigenspaceProd_comp T hσX hσY hT))
  have hswap :=
    congr(toLinearMap $(restrictEigenspace_comp_eigenspaceNegEquiv T hJX hJσX hJY hJσY hT hTJ 1))
  simp only [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
    at hconj hswap
  rw [(LinearMap.kerEquivOfComp _ _ hconj).finrank_eq, coe_prodMap,
    (LinearMap.kerProdMapEquiv _ _).finrank_eq,
    ((LinearEquiv.refl 𝕜 _).prodCongr (LinearMap.kerEquivOfComp _ _ hswap.symm).symm).finrank_eq,
    finrank_prod_self]

/-- The cokernel of an operator commuting with the involutions `σ` and the anticommuting maps `J`
has twice the dimension of the cokernel of its restriction to the `1`-eigenspaces. If the cokernel
is infinite-dimensional, both sides vanish. -/
theorem finrank_coker_eq_two_mul_finrank_coker_restrictEigenspace (T : X →L[𝕜] Y)
    (hσX : Function.Involutive σX) (hσY : Function.Involutive σY)
    (hJX : JX.comp JX = -ContinuousLinearMap.id 𝕜 X) (hJσX : σX.comp JX = -JX.comp σX)
    (hJY : JY.comp JY = -ContinuousLinearMap.id 𝕜 Y) (hJσY : σY.comp JY = -JY.comp σY)
    (hT : T.comp σX = σY.comp T) (hTJ : T.comp JX = JY.comp T) :
    finrank 𝕜 (Y ⧸ T.range) =
      2 * finrank 𝕜 (eigenspace (σY : End 𝕜 Y) 1 ⧸ (T.restrictEigenspace hT 1).range) := by
  have hconj := congr(toLinearMap $(equivEigenspaceProd_comp T hσX hσY hT))
  have hswap :=
    congr(toLinearMap $(restrictEigenspace_comp_eigenspaceNegEquiv T hJX hJσX hJY hJσY hT hTJ 1))
  simp only [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
    at hconj hswap
  rw [(LinearMap.cokerEquivOfComp _ _ hconj).finrank_eq, coe_prodMap,
    (LinearMap.cokerProdMapEquiv _ _).finrank_eq,
    ((LinearEquiv.refl 𝕜 _).prodCongr
      (LinearMap.cokerEquivOfComp _ _ hswap.symm).symm).finrank_eq,
    finrank_prod_self]

/-- The index of an operator commuting with the involutions `σ` and the anticommuting maps `J` is
twice the index of its restriction to the `1`-eigenspaces. -/
theorem index_eq_two_mul_index_restrictEigenspace (T : X →L[𝕜] Y)
    (hσX : Function.Involutive σX) (hσY : Function.Involutive σY)
    (hJX : JX.comp JX = -ContinuousLinearMap.id 𝕜 X) (hJσX : σX.comp JX = -JX.comp σX)
    (hJY : JY.comp JY = -ContinuousLinearMap.id 𝕜 Y) (hJσY : σY.comp JY = -JY.comp σY)
    (hT : T.comp σX = σY.comp T) (hTJ : T.comp JX = JY.comp T) :
    T.index = 2 * (T.restrictEigenspace hT 1).index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub,
    finrank_ker_eq_two_mul_finrank_ker_restrictEigenspace T hσX hσY hJX hJσX hJY hJσY hT hTJ,
    finrank_coker_eq_two_mul_finrank_coker_restrictEigenspace T hσX hσY hJX hJσX hJY hJσY hT hTJ]
  push_cast
  ring

end Doubling

end ContinuousLinearMap

