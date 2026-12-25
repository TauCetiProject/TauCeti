/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.NormDiagonal
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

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

namespace TauCeti.Langlands

/-- The Weyl representative exchanges the two diagonal entries of the norm diagonal. -/
theorem modularGroup_S_conj_normDiagonal (r : Units.posSubgroup ℝ) :
    (ModularGroup.S : SL(2, ℂ)) * normDiagonal r * (ModularGroup.S : SL(2, ℂ))⁻¹ =
      (normDiagonal r)⁻¹ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_S_mul_mul_S_inv, ← map_inv, normDiagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end TauCeti.Langlands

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
  rw [arthurRestriction_apply]
  rfl

/-- Extending the associated homomorphism trivially recovers the original precisely when
the Arthur factor acts trivially. -/
theorem arthurRestriction_comp_fst_eq_iff (ψ : L × SL(2, ℂ) →ₜ* G) :
    (arthurRestriction norm ψ).comp (fst L SL(2, ℂ)) = ψ ↔ ∀ s : SL(2, ℂ), ψ (1, s) = 1 := by
  constructor
  · intro h s
    rw [← h]
    exact map_one (arthurRestriction norm ψ)
  · intro h
    ext ⟨x, s⟩
    have he (t : SL(2, ℂ)) : ψ (x, t) = ψ (x, 1) := by
      rw [show (x, t) = (x, 1) * (1, t) by simp, map_mul, h, mul_one]
    change arthurRestriction norm ψ x = _
    rw [arthurRestriction_apply]
    exact (he (normDiagonal (norm x))).trans (he s).symm

/-- Continuous homomorphisms on the Langlands group correspond to those on its product
with the Arthur group that kill the Arthur factor. The inverse is diagonal restriction. -/
def trivialArthurEquiv :
    (L →ₜ* G) ≃ {ψ : L × SL(2, ℂ) →ₜ* G // ∀ s : SL(2, ℂ), ψ (1, s) = 1} where
  toFun φ := ⟨φ.comp (fst L SL(2, ℂ)), fun _ ↦ map_one φ⟩
  invFun ψ := arthurRestriction norm ψ.val
  left_inv := arthurRestriction_comp_fst norm
  right_inv ψ := Subtype.ext ((arthurRestriction_comp_fst_eq_iff norm ψ.val).mpr ψ.property)

end Monoid

/-- Reversing the two weights in the Arthur diagonal conjugates the associated parameter by
the image of the Weyl representative in the Arthur factor, independently of `x`. -/
theorem arthurRestriction_conj [Group G] (ψ : L × SL(2, ℂ) →ₜ* G) (x : L) :
    ψ (1, (ModularGroup.S : SL(2, ℂ))) * arthurRestriction norm ψ x *
      (ψ (1, (ModularGroup.S : SL(2, ℂ))))⁻¹ = ψ (x, (normDiagonal (norm x))⁻¹) := by
  have hi (s : SL(2, ℂ)) : (ψ (1, s))⁻¹ = ψ (1, s⁻¹) :=
    (map_inv (ψ.comp (inr L SL(2, ℂ))) s).symm
  rw [arthurRestriction_apply, hi, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk,
    one_mul, mul_one, modularGroup_S_conj_normDiagonal]

end ContinuousMonoidHom
