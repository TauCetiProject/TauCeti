/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic.LinearCombination

/-!
# Coordinate scalings without division by `q - 1`

Let `E` be a commutative algebra over a ring `D` with an element `q`. A *modified `q`-framing* of
`E` consists of coordinates `x_s ∈ E` and commuting automorphisms `γ_s`, where `γ_s` multiplies
`x_s` by `q` and fixes the other coordinates, such that `x_s` is a nonzerodivisor which divides
`γ_s f - f` for every `f`. The *modified `q`-derivatives*

`D_s f = (γ_s f - f) / x_s`

then satisfy `D_s (x_s ^ n) = (q ^ n - 1) x_s ^ (n - 1)`. In a `q`-framing (`TauCeti.QFraming`)
the difference `γ_s f - f` is divisible by `(q - 1) x_s`, and `D_s = (q - 1) ∇_s` for the
`q`-derivative `∇_s`. The weaker condition is the right one near the roots of unity other than `1`:
there `γ_s` is not the identity modulo `q - 1`, but the operators `D_s` still exist.

The operators `D_s` commute. Their Koszul complex is in
`TauCeti/RingTheory/QCalculus/Framing/Modified/Koszul.lean`.

## Main definitions and results

* `TauCeti.ModifiedQFraming`: modified `q`-framings.
* `TauCeti.ModifiedQFraming.qDeriv`: the modified `q`-derivatives `D_s`, with the twisted Leibniz
  rule `TauCeti.ModifiedQFraming.qDeriv_mul`.
* `TauCeti.ModifiedQFraming.qDeriv_comm`: the modified `q`-derivatives commute.

A `q`-framing has two underlying modified `q`-framings, with the coordinates `x_s`
(`TauCeti.QFraming.toModified`) and `(q - 1) x_s` (`TauCeti.QFraming.toModifiedSMul`). The
`q`-derivatives `∇_s` are defined as the modified `q`-derivatives of the second one.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Example 3.12, pp. 25–26.
-/

public section

noncomputable section

open scoped nonZeroDivisors

namespace TauCeti

/-- A **modified `q`-framing** of a commutative `D`-algebra `E`: coordinates `x_s` and commuting
`D`-algebra automorphisms `γ_s` with `γ_s x_s = q x_s` and `γ_s x_t = x_t` for `t ≠ s`, such that
`x_s` is a nonzerodivisor of `E` dividing `γ_s f - f` for every `f`. -/
@[ext]
structure ModifiedQFraming (ι : Type*) {D : Type*} (E : Type*) [CommRing D] [CommRing E]
    [Algebra D E] (q : D) where
  /-- The coordinates `x_s`. -/
  coord : ι → E
  /-- The automorphism `γ_s`, scaling the coordinate `x_s` by `q`. -/
  gamma : ι → E ≃ₐ[D] E
  /-- The automorphisms `γ_s` commute. -/
  gamma_comm (s t : ι) (f : E) : gamma s (gamma t f) = gamma t (gamma s f)
  /-- `γ_s` multiplies the coordinate `x_s` by `q`. -/
  gamma_coord_self (s : ι) : gamma s (coord s) = q • coord s
  /-- `γ_s` fixes the coordinates other than `x_s`. -/
  gamma_coord_of_ne {s t : ι} (h : t ≠ s) : gamma s (coord t) = coord t
  /-- The coordinate `x_s` is a nonzerodivisor. -/
  coord_mem_nonZeroDivisors (s : ι) : coord s ∈ E⁰
  /-- The coordinate `x_s` divides `γ_s f - f`. -/
  coord_dvd (s : ι) (f : E) : coord s ∣ gamma s f - f

namespace ModifiedQFraming

variable {ι D E : Type*} [CommRing D] [CommRing E] [Algebra D E] {q : D}
  (F : ModifiedQFraming ι E q)

attribute [simp] gamma_coord_self gamma_coord_of_ne

/-- Multiplication by the coordinate `x_s` can be cancelled. -/
theorem coord_mul_left_cancel {s : ι} {f g : E} (h : F.coord s * f = F.coord s * g) : f = g :=
  (mul_cancel_left_mem_nonZeroDivisors (F.coord_mem_nonZeroDivisors s)).1 h

/-- The **modified `q`-derivative** `D_s f = (γ_s f - f) / x_s` in the direction of the coordinate
`x_s`. It is characterized by `x_s D_s f = γ_s f - f`
(`TauCeti.ModifiedQFraming.qDeriv_eq_iff`). -/
def qDeriv (s : ι) : E →ₗ[D] E :=
  ((F.gamma s).toLinearMap - .id).codRestrictOfInjective (.mulLeft D (F.coord s))
    (fun _ _ ↦ F.coord_mul_left_cancel) fun f ↦ (F.coord_dvd s f).imp fun _ ↦ Eq.symm

/-- The defining equation `x_s D_s f = γ_s f - f` of the modified `q`-derivative. -/
theorem coord_mul_qDeriv (s : ι) (f : E) : F.coord s * F.qDeriv s f = F.gamma s f - f :=
  LinearMap.codRestrictOfInjective_comp_apply _ (.mulLeft D (F.coord s)) _ _ f

/-- The modified `q`-derivative is characterized by `x_s D_s f = γ_s f - f`. -/
theorem qDeriv_eq_iff {s : ι} {f g : E} : F.qDeriv s f = g ↔ F.coord s * g = F.gamma s f - f :=
  ⟨fun h ↦ h ▸ F.coord_mul_qDeriv s f,
    fun h ↦ F.coord_mul_left_cancel ((F.coord_mul_qDeriv s f).trans h.symm)⟩

/-- The modified `q`-derivatives vanish exactly on the elements fixed by the automorphism. -/
theorem qDeriv_eq_zero_iff {s : ι} {f : E} : F.qDeriv s f = 0 ↔ F.gamma s f = f := by
  rw [qDeriv_eq_iff, mul_zero, eq_comm, sub_eq_zero]

/-- The modified `q`-derivatives vanish on the coefficient ring. -/
@[simp]
theorem qDeriv_algebraMap (s : ι) (d : D) : F.qDeriv s (algebraMap D E d) = 0 :=
  F.qDeriv_eq_zero_iff.2 ((F.gamma s).commutes d)

/-- The modified `q`-derivatives vanish at `1`. -/
@[simp]
theorem qDeriv_one (s : ι) : F.qDeriv s 1 = 0 :=
  F.qDeriv_eq_zero_iff.2 (map_one _)

/-- `D_s x_t = 0` for `t ≠ s`. -/
@[simp]
theorem qDeriv_coord_of_ne {s t : ι} (h : t ≠ s) : F.qDeriv s (F.coord t) = 0 :=
  F.qDeriv_eq_zero_iff.2 (F.gamma_coord_of_ne h)

/-- **The twisted Leibniz rule** `D_s (f g) = D_s f * g + γ_s f * D_s g`. -/
theorem qDeriv_mul (s : ι) (f g : E) :
    F.qDeriv s (f * g) = F.qDeriv s f * g + F.gamma s f * F.qDeriv s g := by
  rw [qDeriv_eq_iff, map_mul]
  linear_combination g * F.coord_mul_qDeriv s f + F.gamma s f * F.coord_mul_qDeriv s g

/-- `D_s (x_s ^ n) = (q ^ n - 1) x_s ^ (n - 1)`. There is no denominator `q - 1`. -/
@[simp]
theorem qDeriv_coord_pow (s : ι) (n : ℕ) :
    F.qDeriv s (F.coord s ^ n) = (q ^ n - 1) • F.coord s ^ (n - 1) := by
  rw [qDeriv_eq_iff]
  cases n with
  | zero => simp
  | succ n =>
    rw [map_pow, gamma_coord_self, smul_pow, mul_smul_comm, Nat.add_sub_cancel, ← pow_succ',
      sub_smul, one_smul]

/-- `D_s x_s = q - 1`. -/
@[simp]
theorem qDeriv_coord_self (s : ι) : F.qDeriv s (F.coord s) = algebraMap D E (q - 1) := by
  simpa [Algebra.algebraMap_eq_smul_one] using F.qDeriv_coord_pow s 1

/-- For `t ≠ s`, the operator `D_s` commutes with the automorphism `γ_t`. -/
theorem qDeriv_gamma_of_ne {s t : ι} (h : t ≠ s) (f : E) :
    F.qDeriv s (F.gamma t f) = F.gamma t (F.qDeriv s f) := by
  rw [qDeriv_eq_iff, F.gamma_comm s t, ← map_sub, ← coord_mul_qDeriv, map_mul,
    F.gamma_coord_of_ne h.symm]

/-- The modified `q`-derivatives commute. -/
theorem qDeriv_comm (s t : ι) (f : E) : F.qDeriv s (F.qDeriv t f) = F.qDeriv t (F.qDeriv s f) := by
  obtain rfl | h := eq_or_ne t s
  · rfl
  -- `γ_s` fixes `x_t`, so `x_t D_s D_t f = D_s (γ_t f - f)`.
  refine Eq.symm (F.qDeriv_eq_iff.2 ?_)
  rw [← F.qDeriv_gamma_of_ne h, ← map_sub, ← coord_mul_qDeriv, qDeriv_mul, F.qDeriv_coord_of_ne h,
    F.gamma_coord_of_ne h, zero_mul, zero_add]

/-- The modified `q`-derivatives are a commuting family of endomorphisms. -/
theorem pairwise_commute_qDeriv : Pairwise fun s t ↦ Commute (F.qDeriv s) (F.qDeriv t) :=
  fun s t _ ↦ LinearMap.ext (F.qDeriv_comm s t)

/-- The operators `γ_s - 1` are a commuting family of endomorphisms. -/
theorem pairwise_commute_gamma_sub_one : Pairwise fun s t ↦
    Commute ((F.gamma s).toLinearMap - 1 : Module.End D E) ((F.gamma t).toLinearMap - 1) :=
  fun s t _ ↦ ((show Commute (F.gamma s).toLinearMap (F.gamma t).toLinearMap from
    LinearMap.ext (F.gamma_comm s t)).sub_left (.one_left _)).sub_right (.one_right _)

end ModifiedQFraming

end TauCeti
