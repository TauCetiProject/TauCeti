/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.CupLength
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Ring

/-!
# The cup length of complex projective space

Over every nontrivial commutative ring `K`, the cohomology ring of `CPⁿ` is the truncated
polynomial ring `K[c] / (cⁿ⁺¹)` with `c` of degree `2` (Hatcher, Theorem 3.12;
`TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`). So the power `cⁿ` is a nonzero
product of `n` classes of positive degree. Conversely, the cohomology of `CPⁿ` vanishes in degree
`1` and above degree `2 n`, so a nonzero product of positive-degree classes has at most `n` factors
(`TauCeti.lsCupLength_le_of_subsingleton_of_subsingleton_one`). Hence the cup length of `CPⁿ` over
`K` is exactly `n`, and the cup-length lower bound gives that `CPⁿ` needs at least `n + 1`
categorical open sets. A moment function with `n + 1` critical points shows that the bound is
attained (`TauCeti.lsCategoryCount_univ_projectivization_complex`). Unlike for real projective
space, the coefficients do not matter here.

## Main results

* `TauCeti.lsCupLength_complexProjectiveSpace` and
  `TauCeti.lsCupLength_projectivization_complex`: the cup length of `CPⁿ`, and of the
  projectivization `ℙ ℂ (Fin (n + 1) → ℂ)`, over a nontrivial commutative ring is `n`.
* `TauCeti.add_one_le_lsCategoryCount_univ_complexProjectiveSpace`: the
  Lusternik–Schnirelmann count of `CPⁿ` is at least `n + 1`.

## References

* O. Cornea, G. Lupton, J. Oprea and D. Tanré, *Lusternik–Schnirelmann Category*, Mathematical
  Surveys and Monographs 103, American Mathematical Society, 2003, Chapter 1.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Theorem 3.12, the cohomology rings of complex projective spaces.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped LinearAlgebra.Projectivization

namespace TauCeti

open ComplexProjectiveSpace

variable {n : ℕ} {K : Type} [CommRing K] [Nontrivial K]

/-- **The cup length of complex projective space is its complex dimension**: over a nontrivial
commutative ring `K`, the cup length of `CPⁿ` is `n`. The `n`-th power of a generator of
`H²(CPⁿ; K)` is nonzero, and the cohomology of `CPⁿ` vanishes in degree `1` and above degree
`2 n`. -/
@[simp]
theorem lsCupLength_complexProjectiveSpace :
    lsCupLength (ComplexProjectiveSpace n) K = n := by
  refine le_antisymm (lsCupLength_le_of_subsingleton_of_subsingleton_one
    (fun _ hp ↦ ModuleCat.isZero_iff_subsingleton.1 (isZero_singularCohomology_of_lt _ _ hp))
    (ModuleCat.isZero_iff_subsingleton.1 (isZero_singularCohomology_of_odd _ _ odd_one))) ?_
  obtain ⟨c, hc⟩ := exists_span_singleton_eq_top (K := K) (n := n) 1
  -- `cⁿ` is a basis of `H²ⁿ(CPⁿ; K) ≅ K`, so it is nonzero.
  refine natCast_le_lsCupLength_of_singularCohomologyPow_ne_zero two_ne_zero c (mul_comm n 2)
    fun h ↦ one_ne_zero (smul_left_injective_singularCohomologyPow hc le_rfl ?_)
  simp only [h, smul_zero]

/-- **The cup length of the projectivization of `ℂⁿ⁺¹`**: over a nontrivial commutative ring, the
cup length of `ℙ ℂ (Fin (n + 1) → ℂ)` is `n`. -/
@[simp]
theorem lsCupLength_projectivization_complex :
    lsCupLength (ℙ ℂ (Fin (n + 1) → ℂ)) K = n := by
  rw [← (homeomorphProjectivization n).toHomotopyEquiv.lsCupLength_eq,
    lsCupLength_complexProjectiveSpace]

/-- **Complex projective space needs `n + 1` categorical open sets.** The Lusternik–Schnirelmann
count of `CPⁿ` is at least `n + 1`, by the cup-length bound over `ℤ`. -/
theorem add_one_le_lsCategoryCount_univ_complexProjectiveSpace :
    (n + 1 : ℕ∞) ≤ lsCategoryCount (ComplexProjectiveSpace n) Set.univ := by
  have := lsCupLength_add_one_le_lsCategoryCount_univ (X := ComplexProjectiveSpace n) (R := ℤ)
  rwa [lsCupLength_complexProjectiveSpace] at this

end TauCeti
