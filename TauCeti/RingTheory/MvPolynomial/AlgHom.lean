/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.Algebra.GroupAction.AlgHom
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Linear forms of algebra maps

Let `b` be a basis of a `K`-algebra `E` indexed by a finite type `ι`, and let `L` be a commutative
`K`-algebra. Each `K`-algebra map `σ : E →ₐ[K] L` gives the linear form `∑ j, C (σ (b j)) * X j`
in `MvPolynomial ι L`. Its value at the coordinates of `x : E` is `σ x`. A `K`-algebra
automorphism `g` of `L` sends the form of `σ` to the form of `g • σ`. Over a domain `L`, the forms
are irreducible and pairwise not associated.

## Main results

* `Module.Basis.eval_repr_sum_C_mul_X`: the form of `σ` takes the value `σ x` at the coordinates
  of `x`.
* `Module.Basis.map_sum_C_mul_X_smul`: a `K`-algebra automorphism `g` of `L` sends the form of `σ`
  to the form of `g • σ`.
* `Module.Basis.map_prod_pow_eq_self_of_forall_eq`: if `a` is constant, then every `K`-algebra
  automorphism of `L` fixes `∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ`.
* `Module.Basis.irreducible_sum_C_mul_X`: over a domain `L`, the form of `σ` is irreducible.
* `Module.Basis.sum_C_mul_X_dvd_iff`: over a domain `L`, the form of `σ` divides the form of `τ`
  only if `σ = τ`.
-/

public section

open MvPolynomial

namespace Module.Basis

variable {ι K E L : Type*} [Fintype ι]

section CommSemiring

variable [CommSemiring K] [Semiring E] [Algebra K E] [CommSemiring L] [Algebra K L]

/-- The linear form `∑ j, C (σ (b j)) * X j` takes the value `σ x` at the coordinates of `x`
in the basis `b`. -/
theorem eval_repr_sum_C_mul_X (b : Basis ι K E) (σ : E →ₐ[K] L) (x : E) :
    eval (fun j ↦ algebraMap K L (b.repr x j)) (∑ j, C (σ (b j)) * X j) = σ x := by
  conv_rhs => rw [← b.sum_repr x]
  simp [Algebra.smul_def, mul_comm]

/-- The linear form `∑ j, C (σ (b j)) * X j` is not zero. -/
theorem sum_C_mul_X_ne_zero [Nontrivial L] (b : Basis ι K E) (σ : E →ₐ[K] L) :
    (∑ j, C (σ (b j)) * X j : MvPolynomial ι L) ≠ 0 := fun h ↦ by
  simpa [h] using b.eval_repr_sum_C_mul_X σ 1

/-- A `K`-algebra automorphism `g` of `L` sends the linear form of `σ` to the linear form of
`g • σ`. -/
theorem map_sum_C_mul_X_smul (b : Basis ι K E) (σ : E →ₐ[K] L) (g : L ≃ₐ[K] L) :
    map (g : L →+* L) (∑ j, C (σ (b j)) * X j) = ∑ j, C ((g • σ) (b j)) * X j := by
  simp [AlgEquiv.smul_algHom_apply]

/-- If `a` is constant, then every `K`-algebra automorphism `g` of `L` fixes
`∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ`. -/
theorem map_prod_pow_eq_self_of_forall_eq [Fintype (E →ₐ[K] L)] (b : Basis ι K E)
    {a : (E →ₐ[K] L) → ℕ} (ha : ∀ σ τ, a σ = a τ) (g : L ≃ₐ[K] L) :
    map (g : L →+* L) (∏ σ : E →ₐ[K] L, (∑ j, C (σ (b j)) * X j) ^ a σ) =
      ∏ σ : E →ₐ[K] L, (∑ j, C (σ (b j)) * X j) ^ a σ := by
  simp only [map_prod, map_pow, b.map_sum_C_mul_X_smul]
  rw [← Equiv.prod_comp (MulAction.toPerm g) fun τ ↦ (∑ j, C (τ (b j)) * X j) ^ a τ]
  exact Finset.prod_congr rfl fun τ _ ↦ by simp [ha (g • τ) τ]

end CommSemiring

section Domain

variable [CommSemiring K] [Semiring E] [Algebra K E] [CommRing L] [IsDomain L] [Algebra K L]

/-- The linear form `∑ j, C (σ (b j)) * X j` is irreducible. -/
theorem irreducible_sum_C_mul_X (b : Basis ι K E) (σ : E →ₐ[K] L) :
    Irreducible (∑ j, C (σ (b j)) * X j : MvPolynomial ι L) := by
  have hne := b.sum_C_mul_X_ne_zero σ
  refine irreducible_of_totalDegree_eq_one ?_ fun r hr ↦ ?_
  · exact (IsHomogeneous.sum _ _ _ fun j _ ↦
      (isHomogeneous_C _ _).mul (isHomogeneous_X L j)).totalDegree hne
  · refine isUnit_of_dvd_one ?_
    simpa only [eval_C, eval_repr_sum_C_mul_X, map_one] using
      map_dvd (eval fun j ↦ algebraMap K L (b.repr 1 j)) ((C_dvd_iff_dvd_coeff r _).mpr hr)

/-- The linear form of `σ` divides the linear form of `τ` if and only if `σ = τ`. -/
@[simp]
theorem sum_C_mul_X_dvd_iff (b : Basis ι K E) {σ τ : E →ₐ[K] L} :
    (∑ j, C (σ (b j)) * X j : MvPolynomial ι L) ∣ ∑ j, C (τ (b j)) * X j ↔ σ = τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dvd_rfl⟩
  obtain ⟨u, hu⟩ :=
    (b.irreducible_sum_C_mul_X σ).associated_of_dvd (b.irreducible_sum_C_mul_X τ) h
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have key (x : E) : σ x * r = τ x := by
    have := congrArg (eval fun j ↦ algebraMap K L (b.repr x j)) hu
    rwa [map_mul, eval_repr_sum_C_mul_X, eval_repr_sum_C_mul_X, hr, eval_C] at this
  have hr1 : r = 1 := by simpa using key 1
  exact AlgHom.ext fun x ↦ by simpa [hr1] using key x

end Domain

end Module.Basis
