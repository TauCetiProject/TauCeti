/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.Modified
import Mathlib.Algebra.Ring.GeomSum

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

A `q`-framing is a modified `q`-framing (`TauCeti.ModifiedQFraming`) for its coordinates `x_s`, and
also for the elements `(q - 1) x_s`. The operators `∇_s` are the modified `q`-derivatives of the
second one, from which they inherit their properties.

The nonzerodivisor condition excludes `q = 1` unless `E` is trivial or there are no coordinates.

## Main definitions

* `TauCeti.QFraming ι E q`: a `q`-framing of `E` with coordinates indexed by `ι`.
* `TauCeti.QFraming.toModified`, `TauCeti.QFraming.toModifiedSMul`: the modified `q`-framings with
  the coordinates `x_s` and `(q - 1) x_s`.
* `TauCeti.QFraming.qDeriv`: the `q`-derivatives of a `q`-framing.

## Main results

* `TauCeti.QFraming.smul_coord_mul_qDeriv`, `TauCeti.QFraming.qDeriv_eq_iff`: the characterization
  `(q - 1) x_s ∇_s f = γ_s f - f`.
* `TauCeti.QFraming.isSMulRegular_sub_one`: if there is a coordinate, `q - 1` is a nonzerodivisor
  on `E`.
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

/-- The modified `q`-framing with the coordinates `(q - 1) x_s` and the automorphisms `γ_s`. Its
modified `q`-derivatives are the `q`-derivatives `∇_s` (`TauCeti.QFraming.toModifiedSMul_qDeriv`).
-/
def toModifiedSMul : ModifiedQFraming ι E q where
  coord s := (q - 1) • F.coord s
  gamma := F.gamma
  gamma_comm := F.gamma_comm
  gamma_coord_self s := by rw [map_smul, gamma_coord_self, smul_comm]
  gamma_coord_of_ne h := by rw [map_smul, F.gamma_coord_of_ne h]
  coord_mem_nonZeroDivisors := F.smul_coord_mem_nonZeroDivisors
  coord_dvd := F.smul_coord_dvd

/-- The coordinates are multiplied by `q - 1`. -/
@[simp]
theorem toModifiedSMul_coord (s : ι) : F.toModifiedSMul.coord s = (q - 1) • F.coord s :=
  (rfl)

/-- The automorphisms are unchanged. -/
@[simp]
theorem toModifiedSMul_gamma (s : ι) : F.toModifiedSMul.gamma s = F.gamma s :=
  (rfl)

/-- Multiplication by `(q - 1) x_s` can be cancelled. -/
theorem smul_coord_mul_left_cancel {s : ι} {f g : E}
    (h : (q - 1) • F.coord s * f = (q - 1) • F.coord s * g) : f = g :=
  F.toModifiedSMul.coord_mul_left_cancel (by rwa [toModifiedSMul_coord])

include F in
/-- If there is a coordinate, `q - 1` is a nonzerodivisor on `E`. Without coordinates a `q`-framing
carries no information on `q`. -/
theorem isSMulRegular_sub_one [Nonempty ι] : IsSMulRegular E (q - 1) := fun f g h ↦ by
  obtain ⟨s⟩ := ‹Nonempty ι›
  refine F.smul_coord_mul_left_cancel (s := s) ?_
  rw [smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm]
  exact congrArg (F.coord s * ·) h

/-- The **`q`-derivative** `∇_s f = (γ_s f - f) / ((q - 1) x_s)` in the direction of the coordinate
`x_s` of a `q`-framing. It is characterized by `(q - 1) x_s ∇_s f = γ_s f - f`
(`TauCeti.QFraming.qDeriv_eq_iff`). -/
noncomputable def qDeriv (s : ι) : E →ₗ[D] E :=
  F.toModifiedSMul.qDeriv s

/-- The `q`-derivatives are the modified `q`-derivatives for the coordinates `(q - 1) x_s`. -/
@[simp]
theorem toModifiedSMul_qDeriv (s : ι) : F.toModifiedSMul.qDeriv s = F.qDeriv s :=
  (rfl)

/-- The defining equation `(q - 1) x_s ∇_s f = γ_s f - f` of the `q`-derivative. -/
theorem smul_coord_mul_qDeriv (s : ι) (f : E) :
    (q - 1) • F.coord s * F.qDeriv s f = F.gamma s f - f := by
  simpa using F.toModifiedSMul.coord_mul_qDeriv s f

/-- The `q`-derivative is characterized by `(q - 1) x_s ∇_s f = γ_s f - f`. -/
theorem qDeriv_eq_iff {s : ι} {f g : E} :
    F.qDeriv s f = g ↔ (q - 1) • F.coord s * g = F.gamma s f - f := by
  simpa using F.toModifiedSMul.qDeriv_eq_iff (s := s) (f := f) (g := g)

/-- `γ_s = id + (q - 1) x_s ∇_s`. -/
theorem gamma_eq_add (s : ι) (f : E) :
    F.gamma s f = f + (q - 1) • F.coord s * F.qDeriv s f := by
  rw [smul_coord_mul_qDeriv, add_sub_cancel]

/-- The `q`-derivatives vanish exactly on the elements fixed by the automorphism. -/
theorem qDeriv_eq_zero_iff {s : ι} {f : E} : F.qDeriv s f = 0 ↔ F.gamma s f = f := by
  simpa using F.toModifiedSMul.qDeriv_eq_zero_iff (s := s) (f := f)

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
  simpa using F.toModifiedSMul.qDeriv_mul s f g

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
  simpa using F.toModifiedSMul.qDeriv_gamma_of_ne h f

/-- The `q`-derivatives commute. -/
theorem qDeriv_comm (s t : ι) (f : E) :
    F.qDeriv s (F.qDeriv t f) = F.qDeriv t (F.qDeriv s f) := by
  simpa using F.toModifiedSMul.qDeriv_comm s t f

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

/-! ### The modified `q`-framing with the same coordinates -/

/-- The modified `q`-framing underlying a `q`-framing, with the same coordinates and
automorphisms. -/
def toModified : ModifiedQFraming ι E q where
  __ := F
  coord_mem_nonZeroDivisors s := by
    have h := F.smul_coord_mem_nonZeroDivisors s
    rw [Algebra.smul_def] at h
    exact (mul_mem_nonZeroDivisors.1 h).2
  coord_dvd s f := (Dvd.intro_left _ (Algebra.smul_def _ _).symm).trans (F.smul_coord_dvd s f)

/-- The coordinates are unchanged. -/
@[simp]
theorem toModified_coord (s : ι) : F.toModified.coord s = F.coord s :=
  (rfl)

/-- The automorphisms are unchanged. -/
@[simp]
theorem toModified_gamma (s : ι) : F.toModified.gamma s = F.gamma s :=
  (rfl)

/-- The modified `q`-derivatives of a `q`-framing are `q - 1` times its `q`-derivatives. -/
@[simp]
theorem toModified_qDeriv (s : ι) : F.toModified.qDeriv s = (q - 1) • F.qDeriv s :=
  LinearMap.ext fun f ↦ F.toModified.qDeriv_eq_iff.2 <| by
    rw [toModified_coord, toModified_gamma, LinearMap.smul_apply, mul_smul_comm, ← smul_mul_assoc,
      smul_coord_mul_qDeriv]

end QFraming

end TauCeti
