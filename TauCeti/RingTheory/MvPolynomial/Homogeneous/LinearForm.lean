/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Homogenization by a linear form

Let `F` be a linear form, that is, a homogeneous polynomial of degree `1`. Multiplying each
homogeneous component of degree `d` of a polynomial `p` by `F ^ (N - d)` gives a form of degree
`N`, congruent to `p` modulo `F - 1` when `p` has total degree at most `N`
(`TauCeti.exists_isHomogeneous_sub_one_dvd_sub`). For `F = X c` this is homogenization in the
affine chart `X c = 1`.

## References

* Ported from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), file
  `src/Lib/General/Algebra/MultivariatePolynomials.lean`
  (`New.exists_isHomogeneous_sub_one_dvd_sub`).
-/

public section

open MvPolynomial

namespace TauCeti

/-- Homogenization by a linear form `F`: a polynomial `p` of total degree at most `N` is congruent
modulo `F - 1` to a form of degree `N`. -/
theorem exists_isHomogeneous_sub_one_dvd_sub {σ R : Type*} [CommRing R] {N : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous 1) (p : MvPolynomial σ R)
    (hp : p.totalDegree ≤ N) :
    ∃ G : MvPolynomial σ R, G.IsHomogeneous N ∧ F - 1 ∣ G - p := by
  refine ⟨p.homogenizeWith F N, isHomogeneous_homogenizeWith hF, ?_⟩
  -- modulo `F - 1`, `F` becomes `1`, and the homogenization becomes `p` again
  have hF1 : Ideal.Quotient.mkₐ R (Ideal.span {F - 1}) F = 1 := by
    rw [← map_one (Ideal.Quotient.mkₐ R (Ideal.span {F - 1})), Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk R]
  exact apply_homogenizeWith_eq_of_map_eq_one _ hF1 hp

end TauCeti
