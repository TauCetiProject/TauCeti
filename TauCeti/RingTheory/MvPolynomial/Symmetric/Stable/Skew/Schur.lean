/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Basic

/-!
# Skew Schur functions

For Young diagrams `μ` and `λ` of any sizes, the **skew Schur function** `s_(λ/μ)` in the ring
`Λ_R` of symmetric functions over a commutative ring `R` is `s_μ^⊥ s_λ`, the image of the Schur
function `s_λ` under the adjoint of multiplication by `s_μ`
(`TauCeti.SymmetricFunction.skewSchur`). Equivalently it is characterized by
`⟨s_(λ/μ), f⟩ = ⟨s_λ, s_μ f⟩` for every `f`. Since the comultiplication is adjoint to the
multiplication, the skew Schur functions are the coefficients of the coproduct of a Schur function
in the Schur basis:

`Δ s_λ = ∑_(μ ≤ λ) s_μ ⊗ s_(λ/μ)`.

The skew Schur function `s_(λ/μ)` is the generating function of the semistandard tableaux of the
skew shape `λ/μ`: its specialization to `d` variables is the skew Schur polynomial
`TauCeti.skewSchurPoly`, the sum of the weight monomials of the skew tableaux with entries
below `d`. In particular `s_(λ/μ) = 0` unless `μ ≤ λ`, `s_(λ/λ) = 1`, and `s_(λ/∅) = s_λ`. The
skew Schur function is homogeneous of degree `|λ| - |μ|`.

The proof reads coefficients through the Hall inner product. The coefficient of `x^a` in the
specialization of `f` to `d + 1` variables is `⟨h_a, f⟩` for `h_a = ∏ᵢ h_(aᵢ)`
(`TauCeti.SymmetricFunction.hallInner_prod_of_stableHsymm`), and splitting off the last factor of
`h_a` turns it into the coefficient of the remaining exponents in the specialization of
`h_(a_d)^⊥ f` to `d` variables (`TauCeti.SymmetricFunction.coeff_specialization_succ`). For the
skew Schur functions, `h_k^⊥` commutes with `s_μ^⊥` and acts on `s_λ` by the **adjoint Pieri rule**
`h_k^⊥ s_λ = ∑ s_ν`, the sum over the diagrams `ν` with `λ/ν` a horizontal strip of `k` cells
(`TauCeti.SymmetricFunction.skew_of_stableHsymm_of_stableSchur`), the adjoint form of the Pieri
rule. On the tableau side, erasing the largest letter of a skew tableau gives the same recursion
(`TauCeti.coeff_skewSchurPoly_succ`), so the two agree by induction on the number of variables.

## Main definitions

* `TauCeti.SymmetricFunction.skewSchur R μ λ`: the skew Schur function `s_(λ/μ) = s_μ^⊥ s_λ`.

## Main results

* `TauCeti.SymmetricFunction.hallInner_skewSchur`: `⟨s_(λ/μ), f⟩ = ⟨s_λ, s_μ f⟩`.
* `TauCeti.SymmetricFunction.skew_of_stableHsymm_of_stableSchur`: the adjoint Pieri rule
  `h_k^⊥ s_λ = ∑ s_ν` over horizontal strips `λ/ν` of `k` cells.
* `TauCeti.SymmetricFunction.coeff_specialization_succ`: reading the last variable of a
  specialization through `h_k^⊥`.
* `TauCeti.SymmetricFunction.specialization_skewSchur`: the specialization of `s_(λ/μ)` to `d`
  variables is the skew Schur polynomial.
* `TauCeti.SymmetricFunction.skewSchur_eq_zero_of_not_le`,
  `TauCeti.SymmetricFunction.skewSchur_self`, `TauCeti.SymmetricFunction.skewSchur_bot`,
  `TauCeti.SymmetricFunction.skewSchur_apply_eq_zero`:
  vanishing, the empty skew shape, straight shapes, and homogeneity.
* `TauCeti.SymmetricFunction.comul_of_stableSchur_shapePartition`: **the coproduct formula**
  `Δ s_λ = ∑_(μ ≤ λ) s_μ ⊗ s_(λ/μ)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5: skew Schur functions, their tableau expansion, and Example 25 on the coproduct.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, Section 2.3 (skew Schur functions)
  and Section 2.8 (skewing operators).
-/

public section

open DirectSum TensorProduct MvPolynomial

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

variable (R) in
/-- **The skew Schur function** `s_(λ/μ) = s_μ^⊥ s_λ` of the inner diagram `μ` and the outer
diagram `λ`: the image of the Schur function of `λ` under the adjoint of multiplication by the
Schur function of `μ`. It is the generating function of the semistandard tableaux of shape `λ/μ`
(`TauCeti.SymmetricFunction.specialization_skewSchur`), and vanishes unless `μ ≤ λ`. -/
noncomputable def skewSchur (inner outer : YoungDiagram) : SymmetricFunction R :=
  skew R (of _ inner.card (stableSchur R (shapePartition inner)))
    (of _ outer.card (stableSchur R (shapePartition outer)))

/-- The skew Schur function `s_(λ/μ)` is `s_μ^⊥ s_λ`. -/
theorem skewSchur_def (inner outer : YoungDiagram) :
    skewSchur R inner outer =
      skew R (of _ inner.card (stableSchur R (shapePartition inner)))
        (of _ outer.card (stableSchur R (shapePartition outer))) :=
  (rfl)

/-- **The skew Schur function is adjoint to multiplication by a Schur function**:
`⟨s_(λ/μ), f⟩ = ⟨s_λ, s_μ f⟩`. -/
theorem hallInner_skewSchur (inner outer : YoungDiagram) (f : SymmetricFunction R) :
    hallInner R (skewSchur R inner outer) f =
      hallInner R (of _ outer.card (stableSchur R (shapePartition outer)))
        (of _ inner.card (stableSchur R (shapePartition inner)) * f) :=
  hallInner_skew _ _ _

/-- **The skew Schur function `s_(λ/μ)` is homogeneous of degree `|λ| - |μ|`**: its component of
degree `k` vanishes unless `k + |μ| = |λ|`. In particular `s_(λ/μ) = 0` when `|λ| < |μ|`. -/
theorem skewSchur_apply_eq_zero {inner outer : YoungDiagram} {k : ℕ}
    (h : k + inner.card ≠ outer.card) : skewSchur R inner outer k = 0 :=
  skew_of_of_apply_eq_zero _ _ h

/-- **The adjoint Pieri rule**: `h_k^⊥ s_λ = ∑ s_ν`, the sum over the diagrams `ν` of size
`|λ| - k` such that `λ/ν` is a horizontal strip. These are exactly the `ν` for which `s_λ` occurs
in `h_k s_ν` by the Pieri rule. -/
theorem skew_of_stableHsymm_of_stableSchur (k : ℕ) (outer : YoungDiagram) :
    skew R (of _ k (stableHsymm R k)) (of _ outer.card (stableSchur R (shapePartition outer))) =
      ∑ ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer with ν.card + k = outer.card,
        of _ ν.card (stableSchur R (shapePartition ν)) := by
  classical
  refine ext_hallInner_of_stableSchur_shapePartition fun ν => ?_
  -- Both sides pair with `s_ν` to `1` exactly when `λ/ν` is a horizontal strip of `k` cells.
  have hpair {m : ℕ} (ρ : m.Partition) :
      hallInner R (of _ outer.card (stableSchur R (shapePartition outer)))
        (of _ m (stableSchur R ρ)) = if outer = YoungDiagram.ofPartition ρ then 1 else 0 := by
    rw [← of_stableSchur_shapePartition_ofPartition ρ, hallInner_of_stableSchur_shapePartition]
  rw [hallInner_skew, of_stableHsymm_mul_of_stableSchur, map_sum, map_sum, LinearMap.sum_apply]
  simp only [hpair, hallInner_of_stableSchur_shapePartition, ofPartition_shapePartition,
    Finset.sum_ite_eq', Finset.mem_filter, YoungDiagram.mem_interlacingShapes]
  by_cases hcard : ν.card + k = outer.card
  · have hρ (ρ : (ν.card + k).Partition) :
        outer = YoungDiagram.ofPartition ρ ↔ outer.toPartition hcard.symm = ρ := by
      rw [← YoungDiagram.ofPartition_injective.eq_iff, YoungDiagram.ofPartition_toPartition,
        eq_comm]
    simp only [hρ, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      YoungDiagram.ofPartition_toPartition, hcard, and_true]
    exact if_congr ⟨fun h => ⟨h, YoungDiagram.colLen_le_of_le h.le 0⟩, fun h => h.1⟩ rfl rfl
  · have hρ (ρ : (ν.card + k).Partition) : outer ≠ YoungDiagram.ofPartition ρ := fun h =>
      hcard (by rw [h, YoungDiagram.card_ofPartition])
    simp [hρ, hcard]

/-- **Reading off the last variable through `h_k^⊥`**: the coefficient of `x^a` in the
specialization of `x` to `d + 1` variables is the coefficient of `x^a` with the last exponent `k`
dropped in the specialization of `h_k^⊥ x` to `d` variables. Equivalently,
`x(y₀, …, y_(d-1), t) = ∑_k (h_k^⊥ x)(y₀, …, y_(d-1)) tᵏ`. -/
theorem coeff_specialization_succ {d : ℕ} (x : SymmetricFunction R) (a : Fin (d + 1) →₀ ℕ) :
    (specialization R (d + 1) x).coeff a =
      (specialization R d
        (skew R (of _ (a (Fin.last d)) (stableHsymm R (a (Fin.last d)))) x)).coeff
          (Finsupp.equivFunOnFinite.symm fun i => a i.castSucc) := by
  rw [← hallInner_prod_of_stableHsymm, ← hallInner_prod_of_stableHsymm, Fin.prod_univ_castSucc,
    hallInner_comm, hallInner_comm _ (skew R _ x), hallInner_skew, mul_comm]
  refine congrArg (fun p => hallInner R x (_ * p)) (Finset.prod_congr rfl fun i _ => ?_)
  rw [Finsupp.coe_equivFunOnFinite_symm]

/-- **The skew Schur function is the generating function of skew tableaux**: its specialization to
`d` variables is the skew Schur polynomial, the sum of the weight monomials of the semistandard
tableaux of shape `λ/μ` with entries below `d`. -/
@[simp]
theorem specialization_skewSchur (d : ℕ) (inner outer : YoungDiagram) :
    specialization R d (skewSchur R inner outer) = skewSchurPoly d R inner outer := by
  classical
  induction d generalizing outer with
  | zero =>
    ext a
    rw [← hallInner_prod_of_stableHsymm, Finset.univ_eq_empty, Finset.prod_empty, hallInner_comm,
      hallInner_skewSchur, mul_one, hallInner_of_stableSchur_shapePartition, skewSchurPoly_zero,
      Subsingleton.elim a 0]
    simp only [eq_comm (a := outer)]
    split_ifs <;> simp
  | succ d ih =>
    ext a
    -- Skewing by `h_(a d)` commutes with skewing by `s_μ` and acts on `s_λ` by the adjoint Pieri
    -- rule; the skew tableaux satisfy the same recursion.
    rw [coeff_specialization_succ, skewSchur_def, ← mul_apply_eq_comp,
      ← (commute_skew _ _).eq, mul_apply_eq_comp, skew_of_stableHsymm_of_stableSchur, map_sum,
      map_sum, coeff_sum, coeff_skewSchurPoly_succ]
    exact Finset.sum_congr rfl fun ν _ => by rw [← skewSchur_def, ih]

/-- **A skew Schur function vanishes unless the inner diagram lies in the outer one.** -/
theorem skewSchur_eq_zero_of_not_le {inner outer : YoungDiagram} (h : ¬ inner ≤ outer) :
    skewSchur R inner outer = 0 :=
  ext_specialization fun d => by rw [specialization_skewSchur, skewSchurPoly_eq_zero_of_not_le h,
    map_zero]

/-- **The skew Schur function of an empty skew shape is `1`**: `s_(λ/λ) = 1`. -/
@[simp]
theorem skewSchur_self (μ : YoungDiagram) : skewSchur R μ μ = 1 :=
  ext_specialization fun d => by rw [specialization_skewSchur, skewSchurPoly_self, map_one]

/-- **The skew Schur function of a straight shape is the Schur function**: `s_(λ/∅) = s_λ`. -/
@[simp]
theorem skewSchur_bot (outer : YoungDiagram) :
    skewSchur R ⊥ outer = of _ outer.card (stableSchur R (shapePartition outer)) :=
  ext_specialization fun d => by
    rw [specialization_skewSchur, skewSchurPoly_bot, specialization_of,
      coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition]

/-- **The coproduct in the Schur basis**: writing `Δ x = ∑_α s_α ⊗ y_α` with the Schur functions
`s_α` in the first factor, the coefficient `y_α` is `s_α^⊥ x`. -/
theorem equivFinsuppOfBasisLeft_comul (x : SymmetricFunction R) (α : Σ n : ℕ, n.Partition) :
    equivFinsuppOfBasisLeft (schurBasis R) (Coalgebra.comul x) α = skew R (schurBasis R α) x := by
  have hcoord : (schurBasis R).coord α = hallInner R (schurBasis R α) :=
    LinearMap.ext fun y => by
      rw [Module.Basis.coord_apply, hallInner_def, Module.Basis.toDual_apply_right]
  rw [equivFinsuppOfBasisLeft_apply, hcoord, skew_apply]

/-- **The coproduct formula for Schur functions**: `Δ s_λ = ∑_(μ ≤ λ) s_μ ⊗ s_(λ/μ)`, the sum
over the diagrams `μ` contained in `λ`. -/
theorem comul_of_stableSchur_shapePartition (outer : YoungDiagram) :
    Coalgebra.comul (R := R) (of _ outer.card (stableSchur R (shapePartition outer)) :
        SymmetricFunction R) =
      ∑ μ ∈ (YoungDiagram.finite_Iic outer).toFinset,
        of _ μ.card (stableSchur R (shapePartition μ)) ⊗ₜ[R] skewSchur R μ outer := by
  set x : SymmetricFunction R := of _ outer.card (stableSchur R (shapePartition outer))
  have hbasis (α : Σ n : ℕ, n.Partition) : schurBasis R α =
      of _ (YoungDiagram.ofPartition α.2).card
        (stableSchur R (shapePartition (YoungDiagram.ofPartition α.2))) := by
    rw [schurBasis_apply, of_stableSchur_shapePartition_ofPartition]
  have hcoeff (α : Σ n : ℕ, n.Partition) :
      equivFinsuppOfBasisLeft (schurBasis R) (Coalgebra.comul x) α =
        skewSchur R (YoungDiagram.ofPartition α.2) outer := by
    rw [equivFinsuppOfBasisLeft_comul, hbasis, skewSchur_def]
  -- Expand `Δ s_λ` in the Schur basis of the first factor, and index the terms by diagrams.
  conv_lhs => rw [← (equivFinsuppOfBasisLeft (schurBasis R)).symm_apply_apply (Coalgebra.comul x),
    equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum]
  refine Finset.sum_bij_ne_zero (fun α _ _ => YoungDiagram.ofPartition α.2) (fun α hα _ => ?_)
    (fun α _ _ β _ _ h => ?_) (fun μ _ hμ => ?_) (fun α _ _ => by rw [hbasis, hcoeff])
  · rw [Finsupp.mem_support_iff, hcoeff] at hα
    rw [Set.Finite.mem_toFinset, Set.mem_Iic]
    by_contra hle
    exact hα (skewSchur_eq_zero_of_not_le hle)
  · obtain ⟨n, p⟩ := α
    obtain ⟨m, q⟩ := β
    have hnm : n = m := by
      rw [← YoungDiagram.card_ofPartition p, ← YoungDiagram.card_ofPartition q]
      exact congrArg YoungDiagram.card h
    subst hnm
    have hpq : p = q := YoungDiagram.ofPartition_injective h
    rw [hpq]
  · refine ⟨⟨μ.card, shapePartition μ⟩, ?_, ?_, ofPartition_shapePartition μ⟩
    · rw [Finsupp.mem_support_iff, hcoeff, ofPartition_shapePartition]
      rintro h
      exact hμ (by rw [h, tmul_zero])
    · rw [schurBasis_apply, hcoeff, ofPartition_shapePartition]
      exact hμ

end TauCeti.SymmetricFunction
