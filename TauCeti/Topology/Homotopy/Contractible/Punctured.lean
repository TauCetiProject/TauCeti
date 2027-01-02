/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Algebra.Module.Basic

/-!
# Contractible punctured vector spaces

Let `V` be a real topological vector space, `S` a continuous linear map of `V` with no eigenvalue
in `(-∞, 0]`, and `e` a vector outside the range of `S`. Then the nonzero vectors of `V` form a
contractible space. The contraction is the concatenation of two straight-line homotopies:

* `x ↦ (1 - t) x + t S x` joins the identity to `x ↦ S x`. It never vanishes away from the origin:
  a zero with `t > 0` would make `-(1 - t) / t ≤ 0` an eigenvalue of `S`, and `t = 0` gives `x`.
* `x ↦ (1 - t) S x + t e` joins `x ↦ S x` to the constant `e`. It never vanishes away from the
  origin: a zero with `t > 0` would put `e` in the range of `S`, and at `t = 0` the vector `S x` is
  nonzero because `0` is not an eigenvalue.

## Main results

* `TauCeti.contractibleSpace_ne_zero_of_continuousLinearMap`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 1B.3, for the contraction of the infinite sphere by the shift.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V]

/-- **A criterion for a contractible punctured space.** If a continuous linear map `S` of a real
topological vector space `V` has no eigenvalue in `(-∞, 0]`, and some vector `e` is not in the
range of `S`, then the space of nonzero vectors of `V` is contractible. -/
theorem contractibleSpace_ne_zero_of_continuousLinearMap (S : V →L[ℝ] V)
    (hS : ∀ c : ℝ, c ≤ 0 → ∀ x, S x = c • x → x = 0) {e : V} (he : ∀ x, S x ≠ e) :
    ContractibleSpace {v : V // v ≠ 0} := by
  have hSx : ∀ x : {v : V // v ≠ 0}, S x.val ≠ 0 := fun x h ↦
    x.property (hS 0 le_rfl _ (by rw [h, zero_smul]))
  have h₁ : ∀ q : I × {v : V // v ≠ 0},
      (1 - (q.1 : ℝ)) • q.2.val + (q.1 : ℝ) • S q.2.val ≠ 0 := by
    rintro ⟨t, x⟩ h
    rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht | ht
    · exact x.property (by simpa [← ht] using h)
    have hc : -((1 - (t : ℝ)) / t) ≤ 0 :=
      neg_nonpos.2 (div_nonneg (sub_nonneg.2 (unitInterval.le_one t)) ht.le)
    exact x.property (hS _ hc _ (eq_neg_div_smul_of_smul_add_smul_eq_zero ht.ne' h))
  have h₂ : ∀ q : I × {v : V // v ≠ 0},
      (1 - (q.1 : ℝ)) • S q.2.val + (q.1 : ℝ) • e ≠ 0 := by
    rintro ⟨t, x⟩ h
    rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht | ht
    · exact hSx x (by simpa [← ht] using h)
    exact he (-((1 - (t : ℝ)) / t) • x.val)
      (by rw [map_smul, eq_neg_div_smul_of_smul_add_smul_eq_zero ht.ne' h])
  have he0 : e ≠ 0 := fun h ↦ he 0 (by rw [map_zero, h])
  let sh : C({v : V // v ≠ 0}, {v : V // v ≠ 0}) := ⟨fun x ↦ ⟨S x.val, hSx x⟩, by fun_prop⟩
  let H₁ : (ContinuousMap.id {v : V // v ≠ 0}).Homotopy sh :=
    { toFun q := ⟨_, h₁ q⟩
      continuous_toFun := by fun_prop
      map_zero_left x := Subtype.ext (by simp)
      map_one_left x := Subtype.ext (by simp [sh]) }
  let H₂ : sh.Homotopy (ContinuousMap.const _ ⟨e, he0⟩) :=
    { toFun q := ⟨_, h₂ q⟩
      continuous_toFun := by fun_prop
      map_zero_left x := Subtype.ext (by simp [sh])
      map_one_left x := Subtype.ext (by simp) }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨H₁.trans H₂⟩⟩

end TauCeti
