/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.RepresentationTheory.ModularData.Defs
import Mathlib.Tactic.Ring

/-!
# Comparing raw and categorical balancing conventions

The raw convention uses the two external twists directly and inverts the summation-index twist;
the categorical convention inverts the external twists and uses the summation-index twist
directly. When the dimensions and fusion coefficients agree and
the twists' complex conjugates equal their inverses, the two balancing
identities differ by complex conjugation.  This is a conditional comparison
and makes no categorical realization claim.

The raw identity follows Ng–Rowell–Wen, Proposition II.1(10): the external twists appear directly
and the summation-index twist is inverted. The categorical identity follows Etingof–Gelaki–
Nikshych–Ostrik, Proposition 8.13.8: the external twists are inverted and the summation-index
twist appears directly. Thus the two references use opposite twist conventions.

## References

* S.-H. Ng, E. C. Rowell, X.-G. Wen, *Classification of modular data up to rank 12*,
  [arXiv:2308.09670v2](https://arxiv.org/abs/2308.09670v2), Proposition II.1(10).
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories* (2015),
  Proposition 8.13.8.
-/

public section

open scoped BigOperators

namespace TauCeti.NumericalModularData

variable {ι : Type*} [Fintype ι]

/-- The trace-of-double-braiding balancing identity in the categorical convention. -/
def CategoricalBalancing (S : ι → ι → ℂ) (twists : ι → ℂ)
    (dimensions : ι → ℝ) (fusion : ι → ι → ι → ℕ) : Prop :=
  ∀ i j, S i j = (twists i)⁻¹ * (twists j)⁻¹ *
    ∑ k, (fusion i j k : ℂ) * twists k * (dimensions k : ℂ)

/-- Unfolding `CategoricalBalancing` into its defining identity. -/
theorem categoricalBalancing_iff {S : ι → ι → ℂ} {twists : ι → ℂ} {dimensions : ι → ℝ}
    {fusion : ι → ι → ι → ℕ} :
    CategoricalBalancing S twists dimensions fusion ↔ ∀ i j, S i j =
      (twists i)⁻¹ * (twists j)⁻¹ * ∑ k, (fusion i j k : ℂ) * twists k * (dimensions k : ℂ) :=
  Iff.rfl

/-- If `SRaw` satisfies raw balancing and `SCategorical` satisfies categorical balancing with the
same real dimensions, fusion coefficients, and twists whose conjugates are their inverses, then
`SRaw i j = star (SCategorical i j)` for every `i` and `j`. -/
theorem eq_star_of_rawBalancing_of_categoricalBalancing
    {SRaw SCategorical : ι → ι → ℂ} {twists : ι → ℂ}
    {dimensions : ι → ℝ} {fusion : ι → ι → ι → ℕ}
    (htwists : ∀ i, star (twists i) = (twists i)⁻¹)
    (hraw : RawBalancing SRaw twists dimensions fusion)
    (hcategorical : CategoricalBalancing SCategorical twists dimensions fusion) :
    ∀ i j, SRaw i j = star (SCategorical i j) := by
  intro i j
  have hstar (k : ι) : (starRingEnd ℂ) (twists k) = (twists k)⁻¹ := by
    rw [← Complex.star_def]
    exact htwists k
  rw [rawBalancing_iff.mp hraw i j, categoricalBalancing_iff.mp hcategorical i j]
  simp only [star_mul, star_inv₀, Complex.star_def, map_sum, map_mul, map_natCast,
    Complex.conj_ofReal, hstar, inv_inv]
  ring

end TauCeti.NumericalModularData
