/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.ExpLog
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.LogDet

/-!
# Traces of powers and `det (1 - A)` in Novikov series

Let `K` be a commutative `ℚ`-algebra, for instance `ℚ`, and `H` an additive commutative monoid
with a period homomorphism `N : H →+ ℝ`. For a square matrix `A` of Novikov series whose entries
lie in the positive ideal, for instance monomials `e^h` with `N h > 0` and their combinations,
`det (1 - A)` is a principal unit of the nonnegative subring (`Matrix.det_one_sub_sub_one_mem`),
and

`log det (1 - A) = -∑ₖ tr (Aᵏ) / k`,  that is,  `exp (∑ₖ tr (Aᵏ) / k) = det (1 - A)⁻¹`.

This is the trace/determinant identity for zeta functions of linear maps, in the Novikov ring.
Applied to the action `φ_*` of a map `φ` on each rational homology group `Hᵢ(S; ℚ)`, with
`A = t φ_*` for a monomial `t` of positive period, it identifies the exponential of the series
`∑ₖ L(φᵏ) tᵏ / k` of alternating traces `L(φᵏ) = ∑ᵢ (-1) ^ i tr (φ_*ᵏ | Hᵢ(S; ℚ))` with the
alternating product `∏ᵢ det (1 - t φ_* | Hᵢ(S; ℚ)) ^ (-(-1) ^ i)`. Matrices whose entries are
general Novikov series, such as the action of a lift of `φ` to a covering space with its deck
transformations recorded by monomials, give the identities refined by the homology of the cover.
The Lefschetz fixed point theorem, which makes `L(φᵏ)` a count of fixed points, is not part of
this file.

The identities are the trace–determinant identity `Matrix.hasSum_log_det_one_sub` for matrices
with topologically nilpotent entries, applied in the nonnegative subring, whose positive ideal
consists of topologically nilpotent elements.

## Main results

* `TauCeti.NovikovSeries.exp_tsum_trace_mul_det_one_sub`: for `A` with entries in the positive
  ideal, `exp (∑ₖ tr (Aᵏ⁺¹) / (k + 1)) * det (1 - A) = 1` in the Novikov series.
* `TauCeti.NovikovSeries.aeval_charpolyRev_sub_one_mem_posIdeal`: for `a` in the positive ideal
  and a matrix `A` over `K`, `det (1 - a A) - 1` lies in the positive ideal.
* `TauCeti.NovikovSeries.exp_tsum_trace_mul_aeval_charpolyRev`: for `a` in the positive ideal and
  a matrix `A` over `K`, `exp (∑ₖ tr (Aᵏ⁺¹) aᵏ⁺¹ / (k + 1)) * det (1 - a A) = 1` in the Novikov
  series.

## References

* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), 369–396.
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244.
-/

public section

noncomputable section

open Polynomial Filter

namespace TauCeti.NovikovSeries

variable {H K : Type*} [AddCommMonoid H] {N : H →+ ℝ} [CommRing K] [Algebra ℚ K]
  {n : Type*} [Fintype n] [DecidableEq n]

omit [Algebra ℚ K] in
/-- For `a` in the positive ideal, `det (1 - a A) - 1` lies in the positive ideal. -/
theorem aeval_charpolyRev_sub_one_mem_posIdeal {a : nonnegSubring K N}
    (ha : a ∈ posIdeal K N) (A : Matrix n n K) :
    aeval a A.charpolyRev - 1 ∈ posIdeal K N := by
  -- `det (1 - X A) = 1 + X q` for a polynomial `q`.
  obtain ⟨q, hq⟩ := X_dvd_iff.2 (by simp [coeff_zero_eq_eval_zero] :
    (A.charpolyRev - 1).coeff 0 = 0)
  have h : A.charpolyRev = 1 + X * q := by rw [← hq]; ring
  rw [h, _root_.map_add, _root_.map_one, _root_.map_mul, aeval_X, add_sub_cancel_left]
  exact (posIdeal K N).mul_mem_right _ ha

/-- **The trace/determinant identity.** For a square matrix `A` over a commutative `ℚ`-algebra
`K` and a series `a` of the positive ideal, `exp (∑ₖ tr (Aᵏ⁺¹) aᵏ⁺¹ / (k + 1))` is the
inverse of `det (1 - a A)` in the Novikov series. -/
theorem exp_tsum_trace_mul_aeval_charpolyRev {a : nonnegSubring K N} (ha : a ∈ posIdeal K N)
    (A : Matrix n n K) :
    NormedSpace.exp (∑' k : ℕ, ((k + 1 : ℕ) : ℚ)⁻¹ •
        ((A ^ (k + 1)).trace • (a : NovikovSeries K H N) ^ (k + 1))) *
      aeval (a : NovikovSeries K H N) A.charpolyRev = 1 := by
  set u := aeval a A.charpolyRev
  have hu1 := aeval_charpolyRev_sub_one_mem_posIdeal ha A
  have hu := isTopologicallyNilpotent_of_mem_posIdeal' hu1
  have hlog : -NormedSpace.log u ∈ posIdeal K N := neg_mem (hu.log_mem hu1)
  have hlog' := isTopologicallyNilpotent_of_mem_posIdeal' hlog
  -- The trace series is the image of `-log u` in the Novikov series.
  have hsum : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)⁻¹ •
      ((A ^ (k + 1)).trace • (a : NovikovSeries K H N) ^ (k + 1)))
      (-NormedSpace.log u : nonnegSubring K N) := by
    convert ((isTopologicallyNilpotent_of_mem_posIdeal' ha).hasSum_log_aeval_charpolyRev A).neg.map
      (nonnegSubring K N).subtype continuous_subtypeVal using 1
    · funext k
      simp
    · simp [u]
  -- In the nonnegative subring, `exp (-log u) * u = exp (-log u) * exp (log u) = 1`.
  have hinv : NormedSpace.exp (-NormedSpace.log u) * u = 1 := by
    calc NormedSpace.exp (-NormedSpace.log u) * u
        = NormedSpace.exp (-NormedSpace.log u) * NormedSpace.exp (NormedSpace.log u) := by
          rw [hu.exp_log]
      _ = 1 := by rw [← hlog'.exp_add hu.log, neg_add_cancel, NormedSpace.exp_zero]
  rw [hsum.tsum_eq, ← coe_exp_nonnegSubring _, ← coe_aeval_nonnegSubring, ← Subring.coe_mul,
    hinv, Subring.coe_one]

/-- **The trace/determinant identity for matrices of Novikov series.** For a square matrix `A`
of Novikov series whose entries lie in the positive ideal, `exp (∑ₖ tr (Aᵏ⁺¹) / (k + 1))` is the
inverse of `det (1 - A)` in the Novikov series. -/
theorem exp_tsum_trace_mul_det_one_sub {A : Matrix n n (nonnegSubring K N)}
    (hA : ∀ i j, A i j ∈ posIdeal K N) :
    NormedSpace.exp (∑' k : ℕ, ((k + 1 : ℕ) : ℚ)⁻¹ •
        ((A.map ((↑) : nonnegSubring K N → NovikovSeries K H N)) ^ (k + 1)).trace) *
      (1 - A.map ((↑) : nonnegSubring K N → NovikovSeries K H N)).det = 1 := by
  have hA' (i j : n) := isTopologicallyNilpotent_of_mem_posIdeal' (hA i j)
  let ψ := (nonnegSubring K N).subtype
  have hsum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace := by
    simpa using (Matrix.hasSum_log_det_one_sub hA').neg.summable
  -- Push the identity in the nonnegative subring forward to the Novikov series.
  have h := congrArg ψ (Matrix.exp_tsum_trace_mul_det_one_sub hA')
  rw [_root_.map_mul, _root_.map_one, Subring.coe_subtype, coe_exp_nonnegSubring,
    ← Subring.coe_subtype, hsum.map_tsum ψ continuous_subtypeVal, RingHom.map_det] at h
  convert h using 4
  · funext k
    rw [map_rat_smul, ← AddMonoidHom.coe_ofClass, AddMonoidHom.map_trace,
      AddMonoidHom.coe_ofClass, Matrix.map_pow]
    rfl
  · rw [_root_.map_sub, _root_.map_one]
    rfl

end TauCeti.NovikovSeries
