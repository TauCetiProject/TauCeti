/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Index
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Index of continuous linear maps

The index of a continuous linear map is the integer `dim ker T − dim coker T`. Mathlib
already develops the purely algebraic `LinearMap.index`; this file transfers its elementary API to
continuous linear maps. The value is junk when the kernel or cokernel is infinite-dimensional,
following Mathlib's convention for `LinearMap.index`. The definition and its elementary formulas
need only algebraic module structures and topologies; continuity hypotheses are confined to the
operations that need them.

## Main declarations

* `ContinuousLinearMap.index`: the index of a continuous linear map.
* `ContinuousLinearMap.index_eq_finrank_sub`: the defining dimension formula.
* `ContinuousLinearMap.index_eq_finrank_sub_of_isCompl`: the same formula with the cokernel
  replaced by any complement of the range.
* `ContinuousLinearMap.index_eq_of_finiteDimensional`: between finite-dimensional spaces,
  the index is the dimension of the domain minus the dimension of the codomain.
* `ContinuousLinearMap.index_zero`: the index of the zero map is the difference of the dimensions.
* `ContinuousLinearMap.index_id`, `ContinuousLinearEquiv.index_eq_zero`, and
  `index_eq_zero_of_bijective`: identities, continuous linear equivalences, and bijective maps have
  index zero.
* `ContinuousLinearMap.index_smul` and `index_neg`: nonzero rescaling and negation preserve
  the index.
* `ContinuousLinearMap.index_equiv_comp` and `index_comp_equiv`: composition with a
  continuous linear equivalence preserves the index.
* `ContinuousLinearMap.index_prodMap` and `index_piMap`: the index is additive under binary and
  finite products with finite free kernels and cokernels.
* `ContinuousLinearMap.finiteDimensional_ker_prodMap`: a product of operators with
  finite-dimensional kernels has finite-dimensional kernel.
* `ContinuousLinearMap.index_of_surjective` and `index_of_injective`: the index in the one-sided
  cases.
* `ContinuousLinearMap.index_restrictScalars`: restricting scalars along a tower of division rings
  `K → L` multiplies the index by `finrank K L`; `index_restrictScalars_real` specializes this
  to the realification of a complex-linear map, whose index is twice the complex index.
* `ContinuousLinearMap.finrank_ker_eq_iff_index_eq` and
  `bijective_of_surjective_of_index_eq_zero`: index zero detects bijectivity for a surjective map
  with finite-dimensional kernel, and so does index at most zero
  (`bijective_of_surjective_of_index_nonpos`); `bijective_of_injective_of_index_eq_zero` does the
  same for an injective map with finite-dimensional cokernel.
* `ContinuousLinearMap.surjective_of_index_eq_finrank_ker`: a map with finite-dimensional cokernel
  whose index is the dimension of its kernel is surjective.

The sign convention follows McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Appendix A.1.
-/

public section

namespace ContinuousLinearMap

open Module

section Ring

variable {𝕜 : Type*} [Ring 𝕜]
variable {E F G : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
variable [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

/-- The **index** of a continuous linear map, `dim ker T − dim coker T`, defined as the index of
the underlying linear map. -/
noncomputable def index (T : E →L[𝕜] F) : ℤ := (T : E →ₗ[𝕜] F).index

/-- The index as the algebraic index of the underlying linear map. -/
lemma index_def (T : E →L[𝕜] F) : index T =
    (T : E →ₗ[𝕜] F).index := (rfl)

/-- The index is `dim ker T − dim coker T`. -/
lemma index_eq_finrank_sub (T : E →L[𝕜] F) :
    index T = (finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) : ℤ) -
      finrank 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) := by
  rw [index_def]
  exact LinearMap.index_eq_finrank_sub

/-- The index is `dim ker T − dim Q` for any complement `Q` of the range of `T`. -/
lemma index_eq_finrank_sub_of_isCompl (T : E →L[𝕜] F) {Q : Submodule 𝕜 F}
    (h : IsCompl (LinearMap.range (T : E →ₗ[𝕜] F)) Q) :
    index T = (finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) : ℤ) - finrank 𝕜 Q :=
  (T : E →ₗ[𝕜] F).index_eq_finrank_sub_of_isCompl h

/-- The index of the zero continuous linear map is the dimension of its domain minus the
dimension of its codomain. -/
@[simp]
lemma index_zero :
    (0 : E →L[𝕜] F).index = (finrank 𝕜 E : ℤ) - finrank 𝕜 F := by
  simpa only [index_def, toLinearMap_zero] using
    (LinearMap.index_zero (R := 𝕜) (M := E) (N := F))

/-- A surjective continuous linear map has index the dimension of its kernel. -/
lemma index_of_surjective [Nontrivial 𝕜] (T : E →L[𝕜] F) (hT : Function.Surjective T) :
    T.index = (finrank 𝕜 T.ker : ℤ) := by
  rw [index_eq_finrank_sub, LinearMap.range_eq_top.mpr hT]
  simp [Module.finrank_zero_of_subsingleton]

/-- For a surjective continuous linear map, having index `n` and having a kernel of dimension `n`
are the same statement. -/
lemma finrank_ker_eq_iff_index_eq [Nontrivial 𝕜] {n : ℕ} (T : E →L[𝕜] F)
    (hT : Function.Surjective T) :
    finrank 𝕜 T.ker = n ↔ T.index = n := by
  rw [T.index_of_surjective hT, Nat.cast_inj]

/-- An injective continuous linear map has index the negative of the dimension of its cokernel. -/
lemma index_of_injective [Nontrivial 𝕜] (T : E →L[𝕜] F) (hT : Function.Injective T) :
    T.index = -(finrank 𝕜 (F ⧸ T.range) : ℤ) := by
  rw [index_def, LinearMap.index_of_injective hT]

/-- A bijective continuous linear map has index zero. -/
lemma index_eq_zero_of_bijective (T : E →L[𝕜] F)
    (hT : Function.Bijective T) : index T = 0 := by
  rw [index_def]
  nontriviality 𝕜
  rw [LinearMap.index_of_injective hT.injective, LinearMap.range_eq_top.mpr hT.surjective]
  simp [Module.finrank_zero_of_subsingleton]

/-- The identity operator has index `0`. -/
@[simp] lemma index_id : index
    (ContinuousLinearMap.id 𝕜 E) = 0 :=
  index_eq_zero_of_bijective _ Function.bijective_id

/-- A continuous linear equivalence has index `0`. -/
@[simp] lemma _root_.ContinuousLinearEquiv.index_eq_zero (e : E ≃L[𝕜] F) :
    index (e : E →L[𝕜] F) = 0 :=
  index_eq_zero_of_bijective _ e.bijective

/-- The index is unchanged by negation. -/
@[simp] lemma index_neg [IsTopologicalAddGroup F] (T : E →L[𝕜] F) : index (-T)
    = index T := by
  have hneg : ((LinearEquiv.neg 𝕜 : F ≃ₗ[𝕜] F) : F →ₗ[𝕜] F).comp
      (T : E →ₗ[𝕜] F) = -(T : E →ₗ[𝕜] F) := by
    ext x
    simp
  simpa only [index_def, toLinearMap_neg, hneg] using
    (T : E →ₗ[𝕜] F).index_equiv_comp (LinearEquiv.neg 𝕜)

/-- Postcomposing with a continuous linear equivalence leaves the index unchanged. -/
@[simp] lemma index_equiv_comp (T : E →L[𝕜] F) (e : F ≃L[𝕜] G) :
    index ((e : F →L[𝕜] G).comp T) = index T := by
  rw [index_def, index_def,
    toLinearMap_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  rw [LinearMap.index_equiv_comp]

/-- Precomposing with a continuous linear equivalence leaves the index unchanged. -/
@[simp] lemma index_comp_equiv (T : E →L[𝕜] F) (e : G ≃L[𝕜] E) :
    index (T.comp (e : G →L[𝕜] E)) = index T := by
  rw [index_def, index_def,
    toLinearMap_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  rw [LinearMap.index_comp_equiv]

end Ring

section Prod

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [Ring 𝕜] [StrongRankCondition 𝕜]
variable [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
variable [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
variable [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
variable [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]

/-- The index is additive under Cartesian products when the kernels and cokernels are finite
free modules. In particular, this applies to Fredholm operators over a nontrivially normed field. -/
@[simp]
lemma index_prodMap (T : E₁ →L[𝕜] F₁) (S : E₂ →L[𝕜] F₂)
    [Module.Free 𝕜 T.ker] [Module.Free 𝕜 S.ker]
    [Module.Finite 𝕜 T.ker] [Module.Finite 𝕜 S.ker]
    [Module.Free 𝕜 (F₁ ⧸ T.range)] [Module.Free 𝕜 (F₂ ⧸ S.range)]
    [Module.Finite 𝕜 (F₁ ⧸ T.range)] [Module.Finite 𝕜 (F₂ ⧸ S.range)] :
    (T.prodMap S).index = T.index + S.index := by
  simpa only [index_def, coe_prodMap] using
    (T : E₁ →ₗ[𝕜] F₁).index_prodMap (S : E₂ →ₗ[𝕜] F₂)

end Prod

section Pi

variable {𝕜 ι : Type*} [Ring 𝕜] [StrongRankCondition 𝕜] [Fintype ι] {E F : ι → Type*}
variable [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
variable [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]

/-- The index is additive under finite products when the kernels and cokernels are finite free
modules. In particular, this applies to Fredholm operators over a nontrivially normed field. -/
@[simp]
lemma index_piMap (T : ∀ i, E i →L[𝕜] F i) [∀ i, Module.Free 𝕜 (T i).ker]
    [∀ i, Module.Finite 𝕜 (T i).ker] [∀ i, Module.Free 𝕜 (F i ⧸ (T i).range)]
    [∀ i, Module.Finite 𝕜 (F i ⧸ (T i).range)] :
    (piMap T).index = ∑ i, (T i).index := by
  simpa only [index_def, coe_piMap] using LinearMap.index_piMap fun i ↦ (T i : E i →ₗ[𝕜] F i)

end Pi

section DivisionRing

variable {𝕜 : Type*} [DivisionRing 𝕜]
variable {E F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The kernel of a direct sum of operators with finite-dimensional kernels is
finite-dimensional. -/
instance finiteDimensional_ker_prodMap {E' F' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    [TopologicalSpace E'] [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F']
    {T : E →L[𝕜] F} {T' : E' →L[𝕜] F'} [FiniteDimensional 𝕜 T.ker] [FiniteDimensional 𝕜 T'.ker] :
    FiniteDimensional 𝕜 (T.prodMap T').ker :=
  ((LinearEquiv.ofEq _ _ (LinearMap.ker_prodMap (T : E →ₗ[𝕜] F) (T' : E' →ₗ[𝕜] F'))).trans
    (Submodule.prodEquiv _ _)).symm.finiteDimensional

/-- Between finite-dimensional spaces the index is `dim E − dim F`, for any operator. -/
lemma index_eq_of_finiteDimensional [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F]
    (T : E →L[𝕜] F) : index T = (finrank 𝕜 E : ℤ) - finrank 𝕜 F := by
  rw [index_def, LinearMap.index_eq_of_finiteDimensional]

/-- A surjective operator of index zero with finite-dimensional kernel is bijective. Only
finiteness of the kernel is used, not the full Fredholm property. This is the converse of
`ContinuousLinearMap.index_eq_zero_of_bijective` for a surjective operator. -/
lemma bijective_of_surjective_of_index_eq_zero (T : E →L[𝕜] F)
    (hfin : FiniteDimensional 𝕜 T.ker) (hT : Function.Surjective T)
    (hindex : T.index = 0) : Function.Bijective T := by
  have := hfin
  have hker : T.ker = ⊥ :=
    Submodule.finrank_eq_zero.1
      ((T.finrank_ker_eq_iff_index_eq hT).2 (by exact_mod_cast hindex))
  exact ⟨LinearMap.ker_eq_bot.1 hker, hT⟩

/-- A surjective operator of index at most zero with finite-dimensional kernel is bijective: the
index of a surjective operator is the dimension of its kernel, so it is zero. -/
lemma bijective_of_surjective_of_index_nonpos (T : E →L[𝕜] F)
    (hfin : FiniteDimensional 𝕜 T.ker) (hT : Function.Surjective T)
    (hindex : T.index ≤ 0) : Function.Bijective T :=
  T.bijective_of_surjective_of_index_eq_zero hfin hT
    (le_antisymm hindex (T.index_of_surjective hT ▸ Int.natCast_nonneg _))

/-- An injective operator of index zero with finite-dimensional cokernel is bijective. Only
finiteness of the cokernel is used, not the full Fredholm property. This is the converse of
`ContinuousLinearMap.index_eq_zero_of_bijective` for an injective operator. -/
lemma bijective_of_injective_of_index_eq_zero (T : E →L[𝕜] F)
    [FiniteDimensional 𝕜 (F ⧸ T.range)] (hT : Function.Injective T)
    (hindex : T.index = 0) : Function.Bijective T := by
  have hcoker : finrank 𝕜 (F ⧸ T.range) = 0 := by
    have := T.index_of_injective hT
    omega
  have hrange : T.range = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp (finrank_zero_iff.mp hcoker)
  exact ⟨hT, LinearMap.range_eq_top.1 hrange⟩

/-- An operator with finite-dimensional cokernel whose index is the dimension of its kernel is
surjective: the dimension of the cokernel is then `0`. This is the converse of
`ContinuousLinearMap.index_of_surjective`, and the case of
`LinearMap.surjective_of_index_eq_finrank_ker` for the underlying linear map. -/
lemma surjective_of_index_eq_finrank_ker (T : E →L[𝕜] F) [FiniteDimensional 𝕜 (F ⧸ T.range)]
    (hindex : T.index = finrank 𝕜 T.ker) : Function.Surjective T :=
  (T : E →ₗ[𝕜] F).surjective_of_index_eq_finrank_ker hindex

end DivisionRing

section Field

variable {𝕜 : Type*} [Field 𝕜]
variable {E F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousConstSMul 𝕜 F]

/-- The index is unchanged by a nonzero scalar multiple. -/
lemma index_smul (T : E →L[𝕜] F) {c : 𝕜} (hc : c ≠ 0) :
    index (c • T) = index T := by
  rw [index_def, index_def,
    toLinearMap_smul, LinearMap.index_smul _ hc]

end Field

section RestrictScalars

variable (K : Type*) {L E F : Type*} [DivisionRing K] [DivisionRing L] [Module K L]
  [AddCommGroup E] [Module K E] [Module L E] [IsScalarTower K L E] [TopologicalSpace E]
  [AddCommGroup F] [Module K F] [Module L F] [IsScalarTower K L F] [TopologicalSpace F]

/-- Restricting scalars along a tower of division rings `K → L` multiplies the index by
`finrank K L`. -/
@[simp]
lemma index_restrictScalars (T : E →L[L] F) :
    (T.restrictScalars K).index = finrank K L * T.index := by
  rw [index_def, index_def, coe_restrictScalars, LinearMap.index_restrictScalars]

end RestrictScalars

section Complex

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F] [TopologicalSpace F]

/-- The realification of a complex-linear operator has twice its complex index. -/
lemma index_restrictScalars_real (T : E →L[ℂ] F) :
    (T.restrictScalars ℝ).index = 2 * T.index := by
  simp

end Complex

end ContinuousLinearMap
