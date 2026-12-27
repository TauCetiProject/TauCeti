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
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# `q`-framings and their `q`-derivatives

Let `D` be a commutative ring with an element `q`, and let `E` be a commutative `D`-algebra. A
**`q`-framing** of `E` (`TauCeti.QFraming`) is a family of coordinates `x_s ∈ E` with commuting
`D`-algebra automorphisms `γ_s` of `E` such that `γ_s` multiplies `x_s` by `q` and fixes the other
coordinates, `(q - 1) x_s` is a nonzerodivisor, and `(q - 1) x_s` divides `γ_s f - f` for every `f`.

The quotients `∇_s f = (γ_s f - f) / ((q - 1) x_s)` are then well defined
(`TauCeti.QFraming.qDeriv`). These **`q`-derivatives** are `D`-linear, commute, satisfy the twisted
Leibniz rule `∇_s (f g) = ∇_s f * g + γ_s f * ∇_s g`, and send `x_s ^ n` to `[n]_q x_s ^ (n - 1)`,
where `[n]_q = 1 + q + ⋯ + q ^ (n - 1)`. They deform partial derivatives: the `q`-de Rham complex of
a framed algebra is the Koszul complex of the operators `∇_s`, and `q`-connections are modules with
operators satisfying a Leibniz rule over the `∇_s`.

The nonzerodivisor condition excludes `q = 1` unless `E` is trivial or there are no coordinates.

## Main definitions

* `TauCeti.QFraming ι E q`: a `q`-framing of `E` with coordinates indexed by `ι`.
* `TauCeti.QFraming.qDeriv`: the `q`-derivatives of a `q`-framing.

## Main results

* `TauCeti.QFraming.smul_coord_mul_qDeriv`, `TauCeti.QFraming.qDeriv_eq_iff`: the characterization
  `(q - 1) x_s ∇_s f = γ_s f - f`.
* `TauCeti.QFraming.qDeriv_mul`: the twisted Leibniz rule.
* `TauCeti.QFraming.qDeriv_comm`: the `q`-derivatives commute.
* `TauCeti.QFraming.map_qDeriv`: the `q`-derivatives are natural.
* `TauCeti.QFraming.qDeriv_coord_pow`: `∇_s (x_s ^ n) = [n]_q x_s ^ (n - 1)`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Construction 16.19.
* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, §3 and §7.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti

/-- A **`q`-framing** of a commutative `D`-algebra `E`: coordinates `x_s` and commuting `D`-algebra
automorphisms `γ_s` with `γ_s x_s = q x_s` and `γ_s x_t = x_t` for `t ≠ s`, such that
`(q - 1) x_s` is a nonzerodivisor of `E` dividing `γ_s f - f` for every `f`. -/
@[ext]
structure QFraming (ι : Type*) {D : Type*} (E : Type*) [CommRing D] [CommRing E] [Algebra D E]
    (q : D) where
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
  /-- `(q - 1) x_s` is a nonzerodivisor. -/
  smul_coord_mem_nonZeroDivisors (s : ι) : (q - 1) • coord s ∈ E⁰
  /-- `(q - 1) x_s` divides `γ_s f - f`. -/
  smul_coord_dvd (s : ι) (f : E) : (q - 1) • coord s ∣ gamma s f - f

namespace QFraming

variable {ι D E : Type*} [CommRing D] [CommRing E] [Algebra D E] {q : D} (F : QFraming ι E q)

attribute [simp] gamma_coord_self gamma_coord_of_ne

/-- The inverse of `γ_s` divides the coordinate `x_s` by `q`. -/
@[simp]
theorem smul_gamma_symm_coord_self (s : ι) : q • (F.gamma s).symm (F.coord s) = F.coord s := by
  rw [← map_smul, ← gamma_coord_self, AlgEquiv.symm_apply_apply]

/-- The inverse of `γ_s` fixes the coordinates other than `x_s`. -/
@[simp]
theorem gamma_symm_coord_of_ne {s t : ι} (h : t ≠ s) :
    (F.gamma s).symm (F.coord t) = F.coord t := by
  rw [AlgEquiv.symm_apply_eq, F.gamma_coord_of_ne h]

/-- Multiplication by `(q - 1) x_s` can be cancelled. -/
theorem smul_coord_mul_left_cancel {s : ι} {f g : E}
    (h : (q - 1) • F.coord s * f = (q - 1) • F.coord s * g) : f = g :=
  (mul_cancel_left_mem_nonZeroDivisors (F.smul_coord_mem_nonZeroDivisors s)).1 h

/-- The **`q`-derivative** `∇_s f = (γ_s f - f) / ((q - 1) x_s)` in the direction of the coordinate
`x_s` of a `q`-framing. It is characterized by `(q - 1) x_s ∇_s f = γ_s f - f`
(`TauCeti.QFraming.qDeriv_eq_iff`). -/
noncomputable def qDeriv (s : ι) : E →ₗ[D] E :=
  ((F.gamma s).toLinearMap - .id).codRestrictOfInjective (.mulLeft D ((q - 1) • F.coord s))
    (fun _ _ ↦ F.smul_coord_mul_left_cancel) fun f ↦ (F.smul_coord_dvd s f).imp fun _ ↦ Eq.symm

/-- The defining equation `(q - 1) x_s ∇_s f = γ_s f - f` of the `q`-derivative. -/
theorem smul_coord_mul_qDeriv (s : ι) (f : E) :
    (q - 1) • F.coord s * F.qDeriv s f = F.gamma s f - f :=
  LinearMap.codRestrictOfInjective_comp_apply _ (.mulLeft D ((q - 1) • F.coord s)) _ _ f

/-- The `q`-derivative is characterized by `(q - 1) x_s ∇_s f = γ_s f - f`. -/
theorem qDeriv_eq_iff {s : ι} {f g : E} :
    F.qDeriv s f = g ↔ (q - 1) • F.coord s * g = F.gamma s f - f :=
  ⟨fun h ↦ h ▸ F.smul_coord_mul_qDeriv s f,
    fun h ↦ F.smul_coord_mul_left_cancel ((F.smul_coord_mul_qDeriv s f).trans h.symm)⟩

/-- `γ_s = id + (q - 1) x_s ∇_s`. -/
theorem gamma_eq_add (s : ι) (f : E) :
    F.gamma s f = f + (q - 1) • F.coord s * F.qDeriv s f := by
  rw [smul_coord_mul_qDeriv, add_sub_cancel]

/-- The `q`-derivatives vanish exactly on the elements fixed by the automorphism. -/
theorem qDeriv_eq_zero_iff {s : ι} {f : E} : F.qDeriv s f = 0 ↔ F.gamma s f = f := by
  rw [qDeriv_eq_iff, mul_zero, eq_comm, sub_eq_zero]

/-- The `q`-derivatives vanish on the coefficient ring. -/
@[simp]
theorem qDeriv_algebraMap (s : ι) (d : D) : F.qDeriv s (algebraMap D E d) = 0 :=
  F.qDeriv_eq_zero_iff.2 ((F.gamma s).commutes d)

/-- The `q`-derivatives vanish at `1`. -/
@[simp]
theorem qDeriv_one (s : ι) : F.qDeriv s 1 = 0 :=
  F.qDeriv_eq_zero_iff.2 (map_one _)

/-- `∇_s x_t = 0` for `t ≠ s`. -/
@[simp]
theorem qDeriv_coord_of_ne {s t : ι} (h : t ≠ s) : F.qDeriv s (F.coord t) = 0 :=
  F.qDeriv_eq_zero_iff.2 (F.gamma_coord_of_ne h)

/-- **The twisted Leibniz rule** `∇_s (f g) = ∇_s f * g + γ_s f * ∇_s g`. -/
theorem qDeriv_mul (s : ι) (f g : E) :
    F.qDeriv s (f * g) = F.qDeriv s f * g + F.gamma s f * F.qDeriv s g := by
  rw [qDeriv_eq_iff, map_mul]
  linear_combination g * F.smul_coord_mul_qDeriv s f +
    F.gamma s f * F.smul_coord_mul_qDeriv s g

/-- `∇_s (x_s ^ n) = [n]_q x_s ^ (n - 1)`, where `[n]_q = 1 + q + ⋯ + q ^ (n - 1)`. -/
@[simp]
theorem qDeriv_coord_pow (s : ι) (n : ℕ) :
    F.qDeriv s (F.coord s ^ n) = (∑ i ∈ Finset.range n, q ^ i) • F.coord s ^ (n - 1) := by
  rw [qDeriv_eq_iff]
  cases n with
  | zero => simp
  | succ n =>
    rw [map_pow, gamma_coord_self, smul_pow, smul_mul_smul_comm, mul_geom_sum, ← pow_succ',
      Nat.add_sub_cancel, sub_smul, one_smul]

/-- `∇_s x_s = 1`. -/
@[simp]
theorem qDeriv_coord_self (s : ι) : F.qDeriv s (F.coord s) = 1 := by
  simpa using F.qDeriv_coord_pow s 1

/-- For `t ≠ s`, the `q`-derivative `∇_s` commutes with the automorphism `γ_t`. -/
theorem qDeriv_gamma_of_ne {s t : ι} (h : t ≠ s) (f : E) :
    F.qDeriv s (F.gamma t f) = F.gamma t (F.qDeriv s f) := by
  rw [qDeriv_eq_iff, F.gamma_comm s t, ← map_sub, ← smul_coord_mul_qDeriv, map_mul, map_smul,
    F.gamma_coord_of_ne h.symm]

/-- The `q`-derivatives commute. -/
theorem qDeriv_comm (s t : ι) (f : E) :
    F.qDeriv s (F.qDeriv t f) = F.qDeriv t (F.qDeriv s f) := by
  obtain rfl | h := eq_or_ne t s
  · rfl
  -- `γ_s` fixes `(q - 1) x_t`, so `(q - 1) x_t ∇_s ∇_t f = ∇_s (γ_t f - f)`.
  refine Eq.symm (F.qDeriv_eq_iff.2 ?_)
  rw [← F.qDeriv_gamma_of_ne h, ← map_sub, ← smul_coord_mul_qDeriv, qDeriv_mul, map_smul,
    map_smul, F.qDeriv_coord_of_ne h, F.gamma_coord_of_ne h, smul_zero, zero_mul, zero_add]

/-- The `q`-derivatives are a commuting family of endomorphisms, so that they have a Koszul
complex. -/
theorem pairwise_commute_qDeriv : Pairwise fun s t ↦ Commute (F.qDeriv s) (F.qDeriv t) :=
  fun s t _ ↦ LinearMap.ext (F.qDeriv_comm s t)

/-- **The `q`-derivatives are natural**: a linear map `φ` compatible with multiplication by the
coordinates `x_s` and `x'_t` and with the automorphisms `γ_s` and `γ'_t` of two `q`-framings is
compatible with the `q`-derivatives `∇_s` and `∇'_t`. -/
theorem map_qDeriv {κ E' : Type*} [CommRing E'] [Algebra D E'] (F' : QFraming κ E' q)
    (φ : E →ₗ[D] E') {s : ι} {t : κ} (hcoord : ∀ f, φ (F.coord s * f) = F'.coord t * φ f)
    (hgamma : ∀ f, φ (F.gamma s f) = F'.gamma t (φ f)) (f : E) :
    φ (F.qDeriv s f) = F'.qDeriv t (φ f) :=
  Eq.symm <| F'.qDeriv_eq_iff.2 <| by
    rw [smul_mul_assoc, ← hcoord, ← map_smul, ← smul_mul_assoc, smul_coord_mul_qDeriv, map_sub,
      hgamma]

end QFraming

end TauCeti
