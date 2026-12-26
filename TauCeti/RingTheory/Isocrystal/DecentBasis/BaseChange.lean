/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Newton slopes under extension of scalars and change of the parameter

Let `Φ` be a semilinear endomorphism of a vector space `V` over a field `L`, with Newton slopes
`s` with respect to `π ∈ L`. This file describes how the slopes change when the coefficient field
or the parameter `π` changes:

* extending the scalars to a field `L'` keeps the slopes with respect to the same `π`;
* if `π = u * ϖ ^ e`, then the slopes with respect to `ϖ` are `e * s`, provided that the
  factor `u` can be removed by rescaling a basis.

Together they give the slopes after a ramified extension of the coefficient field, where a
uniformizer `π` of the small field is a unit `u` times the `e`-th power of a uniformizer `ϖ` of
the large one.

The condition on `u` is that the equation `σ ^ n z = u * z` has a nonzero solution `z` for every
`n > 0`. It cannot be dropped: multiplication by `2` on `ℚ`, with `σ = id`, has the Newton slope
`1` with respect to `2 = 3⁻¹ * 6`, but it has no Newton slope with respect to `6`, since no
positive power of `2` is a power of `6`.

## Main results

* `LinearMap.HasNewtonSlopes.baseChange`: extension of scalars preserves Newton slopes.
* `LinearMap.HasNewtonSlopes.of_eq_mul_zpow`: the slopes with respect to `ϖ` for `π = u * ϖ ^ e`.
* `LinearMap.HasNewtonSlopes.of_eq_zpow`: the case `u = 1`, without a condition.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.3.
-/

public section

open Function Module TensorProduct

namespace LinearMap

variable {L V ι : Type*} [Field L] [AddCommGroup V] [Module L V] {σ : L →+* L}
  {Φ : V →ₛₗ[σ] V} {π : L} {s : ι → ℚ}

/-- **Extension of scalars preserves Newton slopes.** Let `L'` be a field extension of `L`. If a
semilinear endomorphism `Ψ` of `L' ⊗[L] V` extends `Φ`, that is `Ψ (1 ⊗ x) = 1 ⊗ Φ x`, then Newton
slopes of `Φ` with respect to `π` are Newton slopes of `Ψ` with respect to the image of `π`. -/
theorem HasNewtonSlopes.baseChange {L' : Type*} [Field L'] [Algebra L L'] {τ : L' →+* L'}
    (h : Φ.HasNewtonSlopes π s) {Ψ : L' ⊗[L] V →ₛₗ[τ] L' ⊗[L] V}
    (hΨ : ∀ x, Ψ (1 ⊗ₜ x) = 1 ⊗ₜ Φ x) :
    Ψ.HasNewtonSlopes (algebraMap L L' π) s := by
  obtain ⟨b, r, a, hr, ha, hb⟩ := hasNewtonSlopes_iff.1 h
  have hsemi : Semiconj (fun x : V => (1 : L') ⊗ₜ[L] x) Φ Ψ := fun x => (hΨ x).symm
  refine hasNewtonSlopes_iff.2 ⟨Algebra.TensorProduct.basis L' b, r, a, hr, ha, fun i => ?_⟩
  have hiter : Ψ^[r] (1 ⊗ₜ b i) = 1 ⊗ₜ Φ^[r] (b i) := (hsemi.iterate_right r (b i)).symm
  rw [Algebra.TensorProduct.basis_apply, hiter, hb, tmul_smul, ← map_zpow₀ (algebraMap L L'),
    algebraMap_smul]

/-- **Newton slopes under a change of the parameter.** Suppose that `π = u * ϖ ^ e` and that, for
every `n > 0`, the equation `σ ^ n z = u * z` has a nonzero solution `z`. If `Φ` has Newton slopes
`s i` with respect to `π`, then it has Newton slopes `e * s i` with respect to `ϖ`.

The solutions `z` rescale the basis so that the factor `u` disappears. When `L` is the completion
of the maximal unramified extension of a local field, with algebraically closed residue field, and
`σ` is its Frobenius, every unit `u` of the ring of integers has this property. This fact is not
proved here. -/
theorem HasNewtonSlopes.of_eq_mul_zpow (h : Φ.HasNewtonSlopes π s) {u ϖ : L} {e : ℤ}
    (hπ : π = u * ϖ ^ e) (hu : ∀ n : ℕ, 0 < n → ∃ z : L, z ≠ 0 ∧ σ^[n] z = u * z) :
    Φ.HasNewtonSlopes ϖ fun i => e * s i := by
  obtain ⟨b, r, a, hr, ha, hb⟩ := hasNewtonSlopes_iff.1 h
  obtain ⟨z, hz, hσz⟩ := hu r hr
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hz (σ.injective.iterate r (by rw [hσz, zero_mul, iterate_map_zero]))
  refine hasNewtonSlopes_iff.2 ⟨b.isUnitSMul (w := fun i => z ^ (-a i))
    fun i => (zpow_ne_zero _ hz).isUnit, r, fun i => e * a i, hr,
    fun i => by push_cast; rw [ha]; ring, fun i => ?_⟩
  have hσ : σ^[r] (z ^ (-a i)) = (u * z) ^ (-a i) := by
    rw [← RingHom.coe_pow, map_zpow₀, RingHom.coe_pow, hσz]
  simp only [Basis.isUnitSMul_apply]
  rw [TauCeti.iterate_map_smulₛₗ, hσ, hb, smul_smul, smul_smul, hπ, mul_zpow, mul_zpow,
    ← zpow_mul]
  congr 1
  linear_combination (z ^ (-a i) * ϖ ^ (e * a i)) *
    zpow_neg_mul_zpow_self (a i) hu0

/-- If `π = ϖ ^ e` and `Φ` has Newton slopes `s i` with respect to `π`, then it has Newton slopes
`e * s i` with respect to `ϖ`. -/
theorem HasNewtonSlopes.of_eq_zpow (h : Φ.HasNewtonSlopes π s) {ϖ : L} {e : ℤ}
    (hπ : π = ϖ ^ e) : Φ.HasNewtonSlopes ϖ fun i => e * s i :=
  h.of_eq_mul_zpow (hπ.trans (one_mul _).symm) fun n _ =>
    ⟨1, one_ne_zero, by rw [iterate_map_one, one_mul]⟩

end LinearMap
