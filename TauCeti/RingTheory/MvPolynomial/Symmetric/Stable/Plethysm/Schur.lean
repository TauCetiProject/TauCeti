/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Convolution
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Map

/-!
# Plethysm of a Schur function with a sum

Let `B` be an `R`-algebra with a pre-λ structure. The plethysm of a Schur function with a sum of two
elements of `B` expands with the Littlewood–Richardson coefficients,

`s_λ[g + h] = ∑_(μ, ν) c^λ_(μν) s_μ[g] s_ν[h]`,

and likewise `s_(λ/μ)[g + h] = ∑_(μ ≤ ν ≤ λ) s_(ν/μ)[g] s_(λ/ν)[h]` for skew Schur functions.

For `B = Λ_R` with `R` an ordered commutative ring, call an element of `Λ_R` Schur-positive when its
coordinates in the Schur basis are nonnegative. The Littlewood–Richardson coefficients are natural
numbers and products of Schur-positive elements are Schur-positive, so if all the `s_λ[g]` and all
the `s_λ[h]` are Schur-positive then so are all the `s_λ[g + h]`. Hence `f[g₁ + ⋯ + gᵣ]` is
Schur-positive for every Schur-positive `f` as soon as every `s_λ[gᵢ]` is. This reduces the Schur
positivity of the plethysm of two Schur-positive functions over `ℤ` to that of the plethysms
`s_λ[s_μ]` of two Schur functions. For the empty diagram `μ`, where `s_μ = 1`, the element `1` is a
line element for the standard structure over `ℤ`, and then `s_λ[1]` is `1` when `λ` has at most one
row and `0` otherwise.

## Main results

* `TauCeti.SymmetricFunction.plethysm_add_of_stableSchur`:
  `s_λ[g + h] = ∑_(μ, ν) c^λ_(μν) s_μ[g] s_ν[h]`.
* `TauCeti.SymmetricFunction.plethysm_add_skewSchur`:
  `s_(λ/μ)[g + h] = ∑_(μ ≤ ν ≤ λ) s_(ν/μ)[g] s_(λ/ν)[h]`.
* `TauCeti.SymmetricFunction.plethysm_of_stableSchur_of_isLine`: for a line element `l` and a
  partition `λ` of `n`, `s_λ[l]` is `lⁿ` when `λ` has at most one part and `0` otherwise.
* `TauCeti.SymmetricFunction.schurBasis_repr_plethysm_add_nonneg`: if every `s_λ[g]` and every
  `s_λ[h]` is Schur-positive, then so is every `s_λ[g + h]`.
* `TauCeti.SymmetricFunction.schurBasis_repr_plethysm_sum_nonneg`: if every `s_λ[gᵢ]` is
  Schur-positive, then so is `f[∑ᵢ gᵢ]` for every Schur-positive `f`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Chapter 7, Appendix 2, Theorem A2.7.
* The Lean formalization AxiomMath/EnumerativeCombinatorics by Colin Defant, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0), in the directory
  `EnumerativeCombinatorics/SymmetricFunction`. The statement of `plethysm_add_of_stableSchur`
  corresponds to `plethysm_schurFun_add` in `Plethysm/SchurFunAdd.lean`. Both proofs start from the
  coproduct of a Schur function; the one there passes to the plethysm through a polynomial identity
  in the power sums, and the one here through the convolution product. The two positivity results
  follow the additive steps of `plethysm_schurFun_mem_schurNatSpan` and `plethysm_mem_schurNatSpan`
  in `Plethysm/SchurPositivity.lean`.
-/

public section

open Finset WithConv YoungDiagram

namespace TauCeti.SymmetricFunction

section Add

variable {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
  {Λ : PreLambdaStructure B}

/-- **The plethysm of a Schur function with a sum**: for a partition `λ` of `n`,
`s_λ[g + h] = ∑_(μ, ν) c^λ_(μν) s_μ[g] s_ν[h]`, the sum running over the pairs of partitions `μ` of
`i` and `ν` of `j` with `i + j = n`, with the Littlewood–Richardson coefficient
`c^λ_(μν) = Nat.card (LRTableau μ λ ν)`. -/
theorem plethysm_add_of_stableSchur (g h : B) {n : ℕ} (κ : n.Partition) :
    plethysm R Λ (g + h) (DirectSum.of _ n (stableSchur R κ)) =
      ∑ p ∈ antidiagonal n, ∑ μ : p.1.Partition, ∑ ν : p.2.Partition,
        Nat.card (LRTableau (ofPartition μ) (ofPartition κ) (ofPartition ν)) •
          (plethysm R Λ g (DirectSum.of _ p.1 (stableSchur R μ)) *
            plethysm R Λ h (DirectSum.of _ p.2 (stableSchur R ν))) := by
  rw [← ofConv_toConv (plethysm R Λ (g + h)), toConv_plethysm_add, convMul_apply_of_stableSchur]

/-- **The plethysm of a skew Schur function with a sum**:
`s_(λ/μ)[g + h] = ∑_(μ ≤ ν ≤ λ) s_(ν/μ)[g] s_(λ/ν)[h]`. For `μ = ∅` this is
`s_λ[g + h] = ∑_(ν ≤ λ) s_ν[g] s_(λ/ν)[h]`. -/
theorem plethysm_add_skewSchur (g h : B) (inner outer : YoungDiagram) :
    plethysm R Λ (g + h) (skewSchur R inner outer) =
      ∑ ν ∈ Icc inner outer,
        plethysm R Λ g (skewSchur R inner ν) * plethysm R Λ h (skewSchur R ν outer) := by
  rw [← ofConv_toConv (plethysm R Λ (g + h)), toConv_plethysm_add, convMul_apply_skewSchur]

/-- **The plethysm of a Schur function with a line element** `l`: for a partition `λ` of `n`,
`s_λ[l]` is `lⁿ` when `λ` has at most one part, and `0` otherwise. In particular, when `1` is a line
element, `s_λ[1]` is `1` or `0`. -/
theorem plethysm_of_stableSchur_of_isLine {l : B} (hl : Λ.IsLine l) {n : ℕ} (κ : n.Partition) :
    plethysm R Λ l (DirectSum.of _ n (stableSchur R κ)) =
      if κ.parts.card ≤ 1 then l ^ n else 0 := by
  rw [plethysm_of_isLine hl, eval_single_of_stableSchur]

end Add

section Nonneg

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
  {Λ : PreLambdaStructure (SymmetricFunction R)}

/-- **Schur positivity of plethysm passes to sums**: if the plethysms `s_λ[g]` and `s_λ[h]` have
nonnegative Schur coordinates for every partition `λ`, then so have the plethysms `s_λ[g + h]`. -/
theorem schurBasis_repr_plethysm_add_nonneg {g h : SymmetricFunction R}
    (hg : ∀ κ μ, 0 ≤ (schurBasis R).repr (plethysm R Λ g (schurBasis R κ)) μ)
    (hh : ∀ κ μ, 0 ≤ (schurBasis R).repr (plethysm R Λ h (schurBasis R κ)) μ)
    (κ μ : Σ n : ℕ, n.Partition) :
    0 ≤ (schurBasis R).repr (plethysm R Λ (g + h) (schurBasis R κ)) μ := by
  rw [schurBasis_apply, plethysm_add_of_stableSchur]
  simp only [map_sum, map_nsmul, _root_.sum_apply, _root_.smul_apply]
  refine sum_nonneg fun p _ => sum_nonneg fun α _ => sum_nonneg fun β _ => nsmul_nonneg ?_ _
  rw [← schurBasis_apply ⟨p.1, α⟩, ← schurBasis_apply ⟨p.2, β⟩]
  exact schurBasis_repr_mul_nonneg (hg _) (hh _) μ

/-- **Schur positivity of plethysm with a finite sum**: if the plethysms `s_λ[gᵢ]` have nonnegative
Schur coordinates for every partition `λ` and every `i ∈ s`, then `f[∑ᵢ gᵢ]` has nonnegative Schur
coordinates for every `f` with nonnegative Schur coordinates. -/
theorem schurBasis_repr_plethysm_sum_nonneg {ι : Type*} {s : Finset ι} {g : ι → SymmetricFunction R}
    (hg : ∀ i ∈ s, ∀ κ μ, 0 ≤ (schurBasis R).repr (plethysm R Λ (g i) (schurBasis R κ)) μ)
    {f : SymmetricFunction R} (hf : ∀ μ, 0 ≤ (schurBasis R).repr f μ) (μ : Σ n : ℕ, n.Partition) :
    0 ≤ (schurBasis R).repr (plethysm R Λ (∑ i ∈ s, g i) f) μ := by
  refine (schurBasis R).repr_map_nonneg (schurBasis R) (plethysm R Λ (∑ i ∈ s, g i))
    (sum_induction g (fun x => ∀ κ μ, 0 ≤ (schurBasis R).repr (plethysm R Λ x (schurBasis R κ)) μ)
      (fun _ _ => schurBasis_repr_plethysm_add_nonneg) (fun κ μ => ?_) hg) hf μ
  -- `s_λ[0] = ε(s_λ)` is `1` for the empty partition and `0` for every other one
  obtain ⟨n, κ⟩ := κ
  rw [plethysm_zero_apply, schurBasis_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [stableSchur_eq_stableSymmetricOne, of_stableSymmetricOne, Bialgebra.counit_one, map_one,
      ← of_stableSchur_shapePartition_bot, ← schurBasis_apply ⟨_, _⟩]
    exact (schurBasis R).repr_self_nonneg _ μ
  · rw [counit_of_ne_zero R hn, map_zero, map_zero, _root_.zero_apply]

end Nonneg

end TauCeti.SymmetricFunction
