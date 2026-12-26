/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.NormDiagonal
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Prod

/-!
# Restriction along the Arthur diagonal

Given a positive norm on the Langlands group `L` pulled back from the Weil group, the
L-parameter associated to an Arthur parameter `ψ` is its restriction to the graph of the
norm diagonal. We work with the underlying continuous homomorphisms, for any target group.

The opposite diagonal gives a conjugate homomorphism. A single element conjugates all
values, namely the image of the Weyl representative in the Arthur factor. When this factor
acts trivially, restriction is inverse to extension along the first projection.

## References

* J. Arthur, *Unipotent automorphic representations*, §4.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*,
  (2.2.9)–(2.2.10).
-/

public section

noncomputable section

open scoped MatrixGroups

namespace ContinuousMonoidHom

open TauCeti.Langlands

variable {L G : Type*} [Monoid L] [TopologicalSpace L] [TopologicalSpace G]
  (norm : L →ₜ* Units.posSubgroup ℝ)

section Monoid

variable [Monoid G]

/-- Restriction of a continuous homomorphism along the Arthur diagonal
`x ↦ (x, d(x))`, where `d` uses the positive square root of the norm. -/
def arthurRestriction (ψ : L × SL(2, ℂ) →ₜ* G) : L →ₜ* G :=
  ψ.comp norm.normEmbedding

/-- The associated homomorphism evaluates the Arthur factor at the norm diagonal. -/
@[simp]
theorem arthurRestriction_apply (ψ : L × SL(2, ℂ) →ₜ* G) (x : L) :
    arthurRestriction norm ψ x = ψ (x, normDiagonal (norm x)) := by
  exact congrArg ψ (Prod.ext (normEmbedding_fst norm x) (normEmbedding_snd norm x))

/-- Restriction recovers a parameter extended trivially across the Arthur factor. -/
@[simp]
theorem arthurRestriction_comp_fst (φ : L →ₜ* G) :
    arthurRestriction norm (φ.comp (fst L SL(2, ℂ))) = φ := by
  ext x
  rw [arthurRestriction_apply, coe_comp, Function.comp_apply, fst_toFun]

/-- Restriction commutes with a change of target, in particular with conjugation
by any continuous inner automorphism. -/
theorem arthurRestriction_comp {H : Type*} [Monoid H] [TopologicalSpace H]
    (f : G →ₜ* H) (ψ : L × SL(2, ℂ) →ₜ* G) :
    arthurRestriction norm (f.comp ψ) = f.comp (arthurRestriction norm ψ) := by
  ext x
  simp only [arthurRestriction_apply, coe_comp, Function.comp_apply]

/-- When the Arthur factor acts trivially, diagonal restriction is just restriction
along the first inclusion, independently of the norm. -/
theorem arthurRestriction_eq_comp_inl (ψ : L × SL(2, ℂ) →ₜ* G)
    (h : ∀ s : SL(2, ℂ), ψ (1, s) = 1) :
    arthurRestriction norm ψ = ψ.comp (inl L SL(2, ℂ)) := by
  simpa only [arthurRestriction_comp_fst] using
    congrArg (arthurRestriction norm) ((comp_inl_comp_fst_eq_iff ψ).mpr h).symm

/-- Extending the associated homomorphism trivially recovers the original precisely when
the Arthur factor acts trivially. -/
theorem comp_fst_arthurRestriction_eq_iff (ψ : L × SL(2, ℂ) →ₜ* G) :
    (arthurRestriction norm ψ).comp (fst L SL(2, ℂ)) = ψ ↔ ∀ s : SL(2, ℂ), ψ (1, s) = 1 := by
  constructor
  · intro h s
    rw [← h, coe_comp, Function.comp_apply, fst_toFun, map_one]
  · intro h
    rw [arthurRestriction_eq_comp_inl norm ψ h]
    exact (comp_inl_comp_fst_eq_iff ψ).mpr h

end Monoid

/-- Reversing the two weights in the Arthur diagonal conjugates the associated parameter by
the image of the Weyl representative in the Arthur factor, independently of `x`. -/
theorem modularGroup_S_conj_arthurRestriction_apply [Group G]
    (ψ : L × SL(2, ℂ) →ₜ* G) (x : L) :
    ψ (1, (ModularGroup.S : SL(2, ℂ))) * arthurRestriction norm ψ x *
      (ψ (1, (ModularGroup.S : SL(2, ℂ))))⁻¹ = ψ (x, (normDiagonal (norm x))⁻¹) := by
  have hi (s : SL(2, ℂ)) : (ψ (1, s))⁻¹ = ψ (1, s⁻¹) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, Prod.mk_mul_mk, one_mul, mul_inv_cancel, Prod.mk_one_one, map_one]
  rw [arthurRestriction_apply, hi, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk,
    one_mul, mul_one, modularGroup_S_conj_normDiagonal]

end ContinuousMonoidHom
