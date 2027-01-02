/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Corner.Induction
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis

/-!
# Induced modules over the base ring

Let `A` and `B` be algebras over a commutative semiring `k`, let `e` be an idempotent of `B` and
let `φ : A → eBe` be a homomorphism of `k`-algebras. Let `N` be an `A`-module, which is then a
`k`-module through `k → A`. The base ring `k` acts on the induced module
`Be ⊗_A N` through `B`, and equally through `N`. For a finite family `(xᵤ)` of elements of `Be`,
this file studies the `k`-linear map `(nᵤ) ↦ ∑ᵤ xᵤ ⊗ nᵤ` from families in `N` to `Be ⊗_A N`. It is
surjective if the `xᵤ` generate `Be` as a right `A`-module and injective if they form a basis.

## Main definitions

* `IsIdempotentElem.Induction.tmulLinearMap`: the `k`-linear map `n ↦ be ⊗ n`.
* `IsIdempotentElem.Induction.sumTmul`: the `k`-linear map `(nᵤ) ↦ ∑ᵤ xᵤ ⊗ nᵤ`.

## Main results

* `IsIdempotentElem.Induction.smul_sumTmul`: the action on `∑ᵤ xᵤ ⊗ nᵤ` of an element `c` with
  `c xᵤ = xᵤ φ(fᵤ)`.
* `IsIdempotentElem.Induction.sumTmul_surjective` and
  `IsIdempotentElem.Induction.sumTmul_injective`.
* `IsIdempotentElem.Induction.finite_baseModule`: `Be ⊗_A N` is finite over `k` if `N` is and `Be`
  is a finite right `A`-module.
-/

public section

noncomputable section

open MulOpposite

namespace IsIdempotentElem.Induction

attribute [local instance] baseModule baseModule_isScalarTower

variable {k A B : Type*} [CommSemiring k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {e : B} {he : IsIdempotentElem e} {φ : A →ₐ[k] he.Corner}
  {N : Type*} [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]

/-- The base ring acts on a tensor `be ⊗ n` through either factor. -/
theorem tmul_base_smul (b : B) (r : k) (n : N) :
    tmul he (RingHomClass.toRingHom φ) b (r • n) =
      r • tmul he (RingHomClass.toRingHom φ) b n := by
  calc
    _ = tmul he (RingHomClass.toRingHom φ) (b * (φ (algebraMap k A r)).val) n := by
      rw [← algebraMap_smul A r n, tmul_smul, RingHom.coe_coe]
    _ = tmul he (RingHomClass.toRingHom φ) (r • b) n := by
      rw [AlgHom.commutes, Corner.val_algebraMap, mul_smul_comm, ← smul_mul_assoc, tmul_mul_self]
    _ = r • tmul he (RingHomClass.toRingHom φ) b n := by
      rw [Algebra.smul_def, ← smul_tmul, algebraMap_smul]

variable (he φ) in
/-- The map `n ↦ be ⊗ n` into the induced module, linear over the base ring. -/
def tmulLinearMap (b : B) : N →ₗ[k] he.Induction (RingHomClass.toRingHom φ) N where
  toFun n := tmul he (RingHomClass.toRingHom φ) b n
  map_add' n n' := tmul_add b n n'
  map_smul' r n := tmul_base_smul b r n

@[simp]
theorem tmulLinearMap_apply (b : B) (n : N) :
    tmulLinearMap (k := k) he φ b n = tmul he (RingHomClass.toRingHom φ) b n := (rfl)

variable {κ : Type*} [Fintype κ]

variable (he φ) in
/-- The map `(nᵤ) ↦ ∑ᵤ xᵤ ⊗ nᵤ` into the induced module, for a finite family `(xᵤ)` of elements of
`Be`, linear over the base ring. -/
def sumTmul (x : κ → he.InductionBimodule (RingHomClass.toRingHom φ)) :
    (κ → N) →ₗ[k] he.Induction (RingHomClass.toRingHom φ) N :=
  ∑ u, tmulLinearMap he φ (x u).val ∘ₗ LinearMap.proj u

theorem sumTmul_apply (x : κ → he.InductionBimodule (RingHomClass.toRingHom φ)) (n : κ → N) :
    sumTmul (k := k) he φ x n = ∑ u, tmul he (RingHomClass.toRingHom φ) (x u).val (n u) := by
  simp [sumTmul]

/-- If `c xᵤ = xᵤ φ(fᵤ)` for every `u`, then `c` acts on `∑ᵤ xᵤ ⊗ nᵤ` by replacing the coordinate
`nᵤ` by `fᵤ nᵤ`. -/
theorem smul_sumTmul (x : κ → he.InductionBimodule (RingHomClass.toRingHom φ)) {c : B}
    {f : κ → A} (hcx : ∀ u, c * (x u).val = (x u).val * (φ (f u)).val) (n : κ → N) :
    c • sumTmul (k := k) he φ x n = sumTmul (k := k) he φ x fun u ↦ f u • n u := by
  simp only [sumTmul_apply, Finset.smul_sum, smul_tmul, hcx, tmul_smul, RingHom.coe_coe]

/-- If the `xᵤ` generate `Be` as a right `A`-module, every element of `Be ⊗_A N` is
`∑ᵤ xᵤ ⊗ nᵤ`. -/
theorem sumTmul_surjective (x : κ → he.InductionBimodule (RingHomClass.toRingHom φ))
    (hx : Submodule.span Aᵐᵒᵖ (Set.range x) = ⊤) :
    Function.Surjective (sumTmul (k := k) (N := N) he φ x) := by
  intro z
  induction z using induction_on with
  | add z w hz hw =>
    obtain ⟨n, rfl⟩ := hz
    obtain ⟨n', rfl⟩ := hw
    exact ⟨n + n', _root_.map_add _ _ _⟩
  | tmul b n =>
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (hx ▸ Submodule.mem_top : InductionBimodule.mk b ∈ Submodule.span Aᵐᵒᵖ (Set.range x))
    refine ⟨fun u ↦ (a u).unop • n, ?_⟩
    rw [sumTmul_apply, tmul_def, ← ha, TauCeti.BalancedTensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [tmul_def, InductionBimodule.mk_val, ← TauCeti.BalancedTensorProduct.balance, op_unop]

/-- If the `xᵤ` form a basis of `Be` as a right `A`-module, the coordinates `nᵤ` of an element
`∑ᵤ xᵤ ⊗ nᵤ` of `Be ⊗_A N` are unique. -/
theorem sumTmul_injective
    (b : Module.Basis κ Aᵐᵒᵖ (he.InductionBimodule (RingHomClass.toRingHom φ))) :
    Function.Injective (sumTmul (k := k) (N := N) he φ b) := by
  classical
  intro n n' h
  have key (n : κ → N) (u : κ) :
      b.balancedTensorProductEquiv (k := ℤ) (sumTmul (k := k) he φ b n) u = n u := by
    simp only [sumTmul_apply, tmul_def, InductionBimodule.mk_val, map_sum,
      Module.Basis.balancedTensorProductEquiv_basis_tmul, FunLike.coe_sum, Finsupp.coe_single,
      Finset.univ_sum_single]
  funext u
  rw [← key n u, h, key]

/-- **Induction preserves finiteness over the base ring** when `Be` is a finite right
`A`-module: if `N` is finite over `k`, so is `Be ⊗_A N`. -/
theorem finite_baseModule [Module.Finite Aᵐᵒᵖ (he.InductionBimodule (RingHomClass.toRingHom φ))]
    [Module.Finite k N] : Module.Finite k (he.Induction (RingHomClass.toRingHom φ) N) := by
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := Aᵐᵒᵖ)
    (M := he.InductionBimodule (RingHomClass.toRingHom φ))
  exact Module.Finite.of_surjective _ (sumTmul_surjective (k := k) x hx)

end IsIdempotentElem.Induction
