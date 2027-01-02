/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Integral
public import TauCeti.RepresentationTheory.HeckeAlgebra.Satake.Basic
import TauCeti.GroupTheory.Coset.Basic

/-!
# The Satake transform as an integral

Let `G` be a topological group, `K` an open subgroup, `N ≤ B` subgroups of `G` such that `N ∩ K` is
compact, and `μ` a Haar measure on `N` with values in a commutative semiring `A` which gives `N ∩ K`
volume one. The coefficients of the Satake transform of weight `δ : B →* A` are then the integrals

`δ(b) ∫_N f(b n) dμ(n)`,

for `f` in the Hecke algebra of `K`. No square root of the residue cardinality and no property of
the coefficients is used beyond the existence of `μ`.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.restrictTranslate`: the test function `n ↦ f (x n)` on `N`.

## Main results

* `Subgroup.HeckeFunctionAlgebra.coeff_satakeTransform_eq_integral`: the integral formula.

## References

* P. Cartier, *Representations of `p`-adic groups: a survey*, Automorphic forms, representations and
  `L`-functions (Corvallis 1977), Part 1, §IV.
-/

public section

noncomputable section

open TauCeti

namespace Subgroup.HeckeFunctionAlgebra

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommSemiring A]
  {K : OpenSubgroup G} {N : Subgroup G}
  (hKN : IsCompact (K.comap N.subtype continuous_subtypeVal : Set N))

/-- The test function `n ↦ f (x n)` on a subgroup `N` of `G`, for a Hecke function `f` at an open
subgroup `K` of `G` such that `N ∩ K` is compact, and `x : G`. -/
def restrictTranslate (f : (K : Subgroup G).HeckeFunctionAlgebra A) (x : G) :
    LocallyConstant.compactlySupported A N A :=
  Submodule.inclusion (LocallyConstant.compactlySupportedRightInvariant_le_compactlySupported _)
    ((LocallyConstant.compactlySupportedRightInvariantEquiv (R := A)
      (K.comap N.subtype continuous_subtypeVal) hKN).symm
        (Finsupp.ofSupportFinite _ (f.finite_support_mul_out_subgroupOf (B := N) x)))

@[simp]
theorem restrictTranslate_apply (f : (K : Subgroup G).HeckeFunctionAlgebra A) (x : G) (n : N) :
    (f.restrictTranslate hKN x : LocallyConstant N A) n = f (x * n) := by
  rw [restrictTranslate, Submodule.coe_inclusion,
    LocallyConstant.compactlySupportedRightInvariantEquiv_symm_apply]
  exact QuotientGroup.apply_out_mk (H := (K : Subgroup G).subgroupOf N)
    (f := fun n : N ↦ f (x * n)) (fun n k hk ↦ by
      rw [Subgroup.coe_mul, ← mul_assoc]
      exact f.isHeckeFunction.mul_right _ hk) n

variable {Λ : Type*} [CommMonoid Λ] {B : Subgroup G}

/-- **The Satake transform as an integral.** Let `N ≤ B` be a subgroup on which `ν` and `δ` are
trivial, such that the kernel of `ν` is contained in `N K`. If the Haar measure `μ` on `N` gives
`N ∩ K` volume one, then the coefficient at `ν b` of the Satake transform of `f` is
`δ(b) ∫_N f(b n) dμ(n)`. -/
theorem coeff_satakeTransform_eq_integral
    (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ (K : Subgroup G), g = b * k)
    (ν : B →* Λ) (hν : ∀ b : B, (b : G) ∈ (K : Subgroup G) → ν b = 1)
    (δ : B →* A) (hδ : ∀ b : B, (b : G) ∈ (K : Subgroup G) → δ b = 1) (hNB : N ≤ B)
    (hνN : ∀ n : N, ν (inclusion hNB n) = 1) (hδN : ∀ n : N, δ (inclusion hNB n) = 1)
    (hker : ∀ b : B, ν b = 1 → ∃ n ∈ N, ∃ k ∈ (K : Subgroup G), (b : G) = n * k)
    (μ : HaarMeasureWithValues A N)
    (hμ : μ ((K.comap N.subtype continuous_subtypeVal).toCompactOpens hKN) = 1)
    (f : (K : Subgroup G).HeckeFunctionAlgebra A) (b : B) :
    (satakeTransform hBK ν hν δ hδ f).coeff (ν b) =
      δ b * μ.integral (f.restrictTranslate hKN b) := by
  rw [coeff_satakeTransform hBK ν hν δ hδ hNB hνN hδN hker,
    μ.integral_eq_smul_finsum_of_mul_right_invariant _ hKN _ fun u hu y ↦ ?_, hμ, one_smul]
  · simp only [restrictTranslate_apply]
    rfl
  · rw [restrictTranslate_apply, restrictTranslate_apply, Subgroup.coe_mul, ← mul_assoc]
    exact f.isHeckeFunction.mul_right _ hu

end Subgroup.HeckeFunctionAlgebra
