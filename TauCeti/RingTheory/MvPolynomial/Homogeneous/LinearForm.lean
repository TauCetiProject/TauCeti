/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Ring.GeomSum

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
  -- Multiply the homogeneous component of degree `d` of `p` by `F ^ (N - d)` and add up.
  let G : MvPolynomial σ R :=
    ∑ d ∈ .range (p.totalDegree + 1), F ^ (N - d) * homogeneousComponent d p
  refine ⟨G, IsHomogeneous.sum _ _ N fun d hd ↦ ?_, ?_⟩
  · have h_le : d ≤ N := (Finset.mem_range_succ_iff.1 hd).trans hp
    simpa [h_le] using (hF.pow (N - d)).mul (p.homogeneousComponent_isHomogeneous d)
  · have h_sub : G - p =
        ∑ d ∈ .range (p.totalDegree + 1), (F ^ (N - d) - 1) * homogeneousComponent d p := by
      simp only [G, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
    rw [h_sub]
    exact Finset.dvd_sum fun d _ ↦ (sub_one_dvd_pow_sub_one F (N - d)).mul_right _

end TauCeti
