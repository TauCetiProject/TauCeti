/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.RingTheory.GradedAlgebra.Lefschetz.Basic
import TauCeti.Analysis.Matrix.Hermitian.Signature.BilinearForm

/-!
# Hodge–Riemann relations along a nonsingular family

In a commutative real algebra with multiplicative homogeneous pieces, let the
degree-one class vary over a preconnected set.

* `IsPreconnected.posDef_restrict_lefschetzPrimitive_of_two_mul_le` propagates primitive
  positivity on the finite-dimensional piece `A q` with `2 * q ≤ r`. Only the preceding
  degree, if any, needs a perfect complementary pairing. The signed forms need to be
  pointwise continuous and nondegenerate only in these degrees and only strictly
  below the middle. For `q = 0`, every degree-zero vector must be primitive at the start.
* `IsPreconnected.posDef_restrict_lefschetzPrimitive` applies this in every degree
  under perfect complementary pairings and pointwise continuity and nondegeneracy
  below the middle. The Hodge–Riemann relations then propagate from one class where
  every degree-zero vector is primitive.

When `2 * q = r`, the signed form is independent of the class, but the primitive
space can still vary. In positive degrees,
`TauCeti.Lefschetz.posDef_restrict_primitive_succ_iff` tests primitive positivity
using the signatures on two consecutive fixed pieces, even in the middle degree.

## References

* K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*,
  §§7–8. We isolate the constant-signature argument for a nonsingular family.
  Constructing such a family in a matroidal flip requires additional limit arguments.
-/

public section

open TauCeti.Lefschetz

namespace IsPreconnected

variable {X R : Type*} [TopologicalSpace X]
    [CommSemiring R] [Algebra ℝ R] {A : ℕ → Submodule ℝ R} [SetLike.GradedMul A]
    {ℓ : X → A 1} {deg : R →ₗ[ℝ] ℝ} {r : ℕ} {s : Set X} (hs : IsPreconnected s)

include hs

/-- For `2 * q ≤ r` with `A q` finite-dimensional, primitive positivity in degree `q`
propagates from `x ∈ s` throughout a preconnected set `s`. In degree `q` and its predecessor,
assume pointwise continuity and nondegeneracy of the signed forms whenever the degree
is strictly below the middle. For `q > 0`, assume the complementary pairing in the
preceding degree is perfect. For `q = 0`, assume every degree-zero vector is primitive
at `x`. -/
theorem posDef_restrict_lefschetzPrimitive_of_two_mul_le {q : ℕ} [Module.Finite ℝ (A q)]
    (hq : 2 * q ≤ r)
    (hpd : ∀ p, p + 1 = q →
      (((LinearMap.mul ℝ R).compr₂ deg).domRestrict₁₂ (A (r - p)) (A p)).IsPerfPair)
    (hc : ∀ p, p = q ∨ p + 1 = q → 2 * p < r →
      ∀ u v, ContinuousOn (fun t ↦ form (ℓ t) deg r p u v) s)
    (hn : ∀ t ∈ s, ∀ p, p = q ∨ p + 1 = q → 2 * p < r → (form (ℓ t) deg r p).Nondegenerate)
    {x : X} (hx : x ∈ s)
    (ht : q = 0 → primitive (ℓ x) r 0 = ⊤)
    (h : ((form (ℓ x) deg r q).toQuadraticMap.restrict (primitive (ℓ x) r q)).PosDef) :
    ∀ y ∈ s, ((form (ℓ y) deg r q).toQuadraticMap.restrict (primitive (ℓ y) r q)).PosDef := by
  let : CommRing R := (algebraMap ℝ R).commSemiringToCommRing
  intro y hy
  have hsig (p : ℕ) (hpq : p = q ∨ p + 1 = q) :
      (sigPos (form (ℓ y) deg r p).toQuadraticMap : ℤ) -
        sigNeg (form (ℓ y) deg r p).toQuadraticMap =
      (sigPos (form (ℓ x) deg r p).toQuadraticMap : ℤ) -
        sigNeg (form (ℓ x) deg r p).toQuadraticMap := by
    have hp : 2 * p ≤ r := by omega
    rcases hp.lt_or_eq with hlt | heq
    · exact hs.sigPos_sub_sigNeg_eq (B := fun t ↦ form (ℓ t) deg r p) (hc p hpq hlt)
        (fun t _ ↦ isSymm_form (ℓ t) deg r p) (fun t hts ↦ hn t hts p hpq hlt) hy hx
    · rw [form_eq_of_two_mul_eq heq (ℓ y) (ℓ x)]
  cases q with
  | zero =>
    -- At the start positivity holds on the whole piece, hence at the other end too.
    rw [ht rfl, QuadraticMap.posDef_restrict_top,
      QuadraticForm.posDef_iff_sigPos_sub_sigNeg_eq_finrank, ← hsig 0 (.inl rfl),
      ← QuadraticForm.posDef_iff_sigPos_sub_sigNeg_eq_finrank] at h
    exact h.restrict _
  | succ q =>
    have hp : 2 * q < r := by omega
    have hl (t : X) (hts : t ∈ s) :=
      (powMul_bijective_iff_nondegenerate hp.le (hpd q rfl)).mpr (hn t hts q (.inr rfl) hp)
    rw [posDef_restrict_primitive_succ_iff hq (hl y hy), hsig _ (.inl rfl), hsig q (.inr rfl)]
    exact (posDef_restrict_primitive_succ_iff hq (hl x hx)).mp h

variable
    (hpd : ∀ q, 2 * q ≤ r →
      (((LinearMap.mul ℝ R).compr₂ deg).domRestrict₁₂ (A (r - q)) (A q)).IsPerfPair)
    (hc : ∀ q, 2 * q < r → ∀ u v, ContinuousOn (fun t ↦ form (ℓ t) deg r q u v) s)
    (hn : ∀ t ∈ s, ∀ q, 2 * q < r → (form (ℓ t) deg r q).Nondegenerate)
    {x : X} (hx : x ∈ s)

include hpd hc hn hx

/-- In a commutative real algebra with multiplicative homogeneous pieces, suppose the
complementary degree pairings are perfect and the signed forms in degrees `2 * q < r`
are pointwise continuous and nondegenerate on a preconnected set `s`.
If `x ∈ s`, every degree-zero vector is primitive at `x`, and the Hodge–Riemann relations
hold there, they hold throughout `s` in every degree `2 * q ≤ r`. -/
theorem posDef_restrict_lefschetzPrimitive (ht : primitive (ℓ x) r 0 = ⊤)
    (h : ∀ q, 2 * q ≤ r →
      ((form (ℓ x) deg r q).toQuadraticMap.restrict (primitive (ℓ x) r q)).PosDef)
    (y : X) (hy : y ∈ s) (q : ℕ) (hq : 2 * q ≤ r) :
    ((form (ℓ y) deg r q).toQuadraticMap.restrict (primitive (ℓ y) r q)).PosDef :=
  have := (hpd q hq).finiteDimensional_right
  hs.posDef_restrict_lefschetzPrimitive_of_two_mul_le hq (fun p hp ↦ hpd p (by omega))
    (fun p _ ↦ hc p) (fun t hts p _ ↦ hn t hts p) hx (fun _ ↦ ht) (h q hq) y hy

end IsPreconnected
