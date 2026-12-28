/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.BaseChange
public import TauCeti.RepresentationTheory.Symmetric.Specht.TabloidForm
import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-!
# Self-duality of the Specht modules

Over a field `R`, the restricted tabloid form `B = TauCeti.spechtModuleForm μ` identifies `S^μ`
with its contragredient exactly when `Nat.Partition.spechtFormRadical` is zero.
`TauCeti.spechtModuleEquivDual` applies `TauCeti.Representation.IsInvariantForm.equivDual`:
the map `v ↦ B(v, ·)` intertwines the action on `S^μ` with `σ · φ = φ ∘ σ⁻¹` on the dual.

An ordered field supplies the hypothesis by `Nat.Partition.spechtFormRadical_eq_bot`. Over any
field in which `n!` is nonzero, use `TauCeti.spechtFormRadical_eq_bot_of_natCast_factorial_ne_zero`
from `Specht.FormRadical`. This sufficient condition is not necessary: for `μ = (2,1)` the Gram
matrix on the standard polytabloids has determinant `3`, so the form gives a duality in
characteristic two but not in characteristic three.

For a commutative `R`-algebra `K`, `LinearMap.BilinForm.isPerfPair_baseChange` and
`TauCeti.Representation.IsInvariantForm.baseChange` preserve perfection and invariance.
`TauCeti.Representation.IsInvariantForm.equivDualOfIsPerfPair` therefore gives
`TauCeti.spechtModuleBaseChangeEquivDual` on `K ⊗_R S^μ`. Its value on `a ⊗ v` and `b ⊗ w`
is `a * b * algebraMap R K (B(v, w))`. For `R = ℚ` and `K = ℂ` this is a complex-bilinear
self-duality of `TauCeti.spechtModuleℂ`, not a Hermitian identification.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4, where
  the tabloid form is restricted to `S^μ`, and Chapter 8, where the dual of a Specht module is
  compared with a Specht module.
-/

public section

namespace TauCeti

open scoped TensorProduct

variable {n : ℕ} {R : Type*} [Field R] {μ : n.Partition}

/-- **Specht self-duality.** Over a field, when the form radical is zero, `v ↦ B(v, ·)` identifies
`S^μ` with its contragredient. For an ordered field take `h := μ.spechtFormRadical_eq_bot`. -/
noncomputable def spechtModuleEquivDual (h : μ.spechtFormRadical (R := R) = ⊥) :
    _root_.Representation.Equiv (spechtModule (R := R) μ).ρ
      (_root_.Representation.dual (spechtModule (R := R) μ).ρ) :=
  (isInvariantForm_spechtModuleForm μ).equivDual
    (μ.nondegenerate_spechtModuleForm_iff_spechtFormRadical_eq_bot.mpr h)

/-- The Specht self-duality sends `v` to the functional `w ↦ B(v, w)`. -/
@[simp]
theorem spechtModuleEquivDual_apply (h : μ.spechtFormRadical (R := R) = ⊥)
    (v w : spechtModule (R := R) μ) :
    spechtModuleEquivDual h v w = spechtModuleForm μ v w :=
  Representation.IsInvariantForm.equivDual_apply _ _ v w

variable (K : Type*) [CommSemiring K] [Algebra R K]

/-- **Specht self-duality after extending scalars** from a field `R` to a commutative `R`-algebra
`K`. When the form radical over `R` is zero, the extended pairing identifies `K ⊗_R S^μ` with its
dual representation over `K`. -/
noncomputable def spechtModuleBaseChangeEquivDual (h : μ.spechtFormRadical (R := R) = ⊥) :
    _root_.Representation.Equiv (_root_.Representation.baseChange K (spechtModule (R := R) μ).ρ)
      (_root_.Representation.baseChange K (spechtModule (R := R) μ).ρ).dual :=
  have hB := μ.nondegenerate_spechtModuleForm_iff_spechtFormRadical_eq_bot.mpr h
  have : (spechtModuleForm (R := R) μ).IsPerfPair :=
    .of_injective hB.1.injective hB.2.flip_injective
  ((isInvariantForm_spechtModuleForm (R := R) μ).baseChange (A := K)).equivDualOfIsPerfPair

/-- The scalar-extended self-duality evaluates to the base change of the restricted tabloid form. -/
@[simp]
theorem spechtModuleBaseChangeEquivDual_apply (h : μ.spechtFormRadical (R := R) = ⊥)
    (x y : K ⊗[R] spechtModule (R := R) μ) :
    spechtModuleBaseChangeEquivDual K h x y = (spechtModuleForm (R := R) μ).baseChange K x y := by
  rw [spechtModuleBaseChangeEquivDual, Representation.IsInvariantForm.equivDualOfIsPerfPair_apply]

/-- On pure tensors the extended self-duality pairs `a ⊗ v` with `b ⊗ w` to
`a * b * algebraMap R K (B(v, w))`. The general evaluation lemma already simplifies the left
side, so this is an explicit rewrite lemma. -/
theorem spechtModuleBaseChangeEquivDual_tmul (h : μ.spechtFormRadical (R := R) = ⊥)
    (a b : K) (v w : spechtModule (R := R) μ) :
    spechtModuleBaseChangeEquivDual K h (a ⊗ₜ v) (b ⊗ₜ w) =
      a * b * algebraMap R K (spechtModuleForm μ v w) := by
  rw [spechtModuleBaseChangeEquivDual_apply, LinearMap.BilinForm.baseChange_eq_baseChangePairing,
    LinearMap.baseChangePairing_tmul_tmul]

end TauCeti
