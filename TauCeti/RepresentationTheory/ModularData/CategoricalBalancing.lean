/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Comparing raw and categorical balancing conventions

The raw convention uses twists directly, whereas the categorical convention
uses their inverses.  When the dimensions and fusion coefficients agree and
the twists' complex conjugates equal their inverses, the two balancing
identities differ by complex conjugation.  This is a conditional comparison
and makes no categorical realization claim.
-/

public section

open scoped BigOperators

namespace NumericalModularData

variable {ι : Type*} [Fintype ι]

/-- The inverse-twist balancing identity in the raw numerical convention. -/
def RawBalancing (S : ι → ι → ℂ) (twists : ι → ℂ) (dimensions : ι → ℝ)
    (fusion : ι → ι → ι → ℕ) : Prop :=
  ∀ i j, S i j = twists i * twists j *
    ∑ k, (fusion i j k : ℂ) * (twists k)⁻¹ * (dimensions k : ℂ)

/-- The trace-of-double-braiding balancing identity in the categorical convention. -/
def CategoricalBalancing (S : ι → ι → ℂ) (twists : ι → ℂ)
    (dimensions : ι → ℝ) (fusion : ι → ι → ι → ℕ) : Prop :=
  ∀ i j, S i j = (twists i)⁻¹ * (twists j)⁻¹ *
    ∑ k, (fusion i j k : ℂ) * twists k * (dimensions k : ℂ)

/-- Raw inverse-twist balancing is the complex conjugate of categorical
balancing when the two conventions use the same real dimensions, fusion
coefficients, and twists whose conjugates are their inverses. -/
theorem eq_star_of_rawBalancing_of_categoricalBalancing
    (SRaw SCategorical : ι → ι → ℂ) (twists : ι → ℂ)
    (dimensions : ι → ℝ) (fusion : ι → ι → ι → ℕ)
    (htwists : ∀ i, star (twists i) = (twists i)⁻¹)
    (hraw : RawBalancing SRaw twists dimensions fusion)
    (hcategorical : CategoricalBalancing SCategorical twists dimensions fusion) :
    ∀ i j, SRaw i j = star (SCategorical i j) := by
  intro i j
  have hstar (k : ι) : (starRingEnd ℂ) (twists k) = (twists k)⁻¹ :=
    htwists k
  rw [hraw i j, hcategorical i j]
  simp only [star_mul, star_inv₀, Complex.star_def, map_sum,
    map_mul, map_natCast, Complex.conj_ofReal, hstar, inv_inv, mul_comm, mul_left_comm]

end NumericalModularData
