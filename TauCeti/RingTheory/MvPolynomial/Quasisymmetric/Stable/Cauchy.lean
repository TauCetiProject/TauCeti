/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Descent
public import TauCeti.Data.List.MaxUnionLength
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Ribbon
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Basic
import TauCeti.Combinatorics.Young.Schensted.GreeneTheorem
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Complement

/-!
# The Cauchy element in the quasisymmetric functions

Let `ι : Λ_R → QSym_R` be the inclusion of the symmetric functions over a commutative ring `R` into
the quasisymmetric functions, and `C_n = ∑_(λ ⊢ n) s_λ ⊗ s_λ` the Cauchy element of degree `n`. In
the fundamental quasisymmetric functions `F_α` it is a sum over the permutations of `n` letters:

`(ι ⊗ ι)(C_n) = ∑_σ F_(comp(σ⁻¹)) ⊗ F_(comp(σ))`,

where `comp(σ)` is the descent composition of `σ`, the composition of `n` whose interior partial
sums are the `i + 1` for the descents `i` of `σ`. This is the Robinson--Schensted correspondence
`σ ↦ (P(σ), Q(σ))`, under which the descents of `σ⁻¹` and of `σ` are those of `P(σ)` and of `Q(σ)`,
read through Gessel's expansion `ι(s_λ) = ∑_T F_(comp(T))` over the standard tableaux `T` of shape
`λ`. It holds shape by shape: `ι(s_λ) ⊗ ι(s_λ)` is the part of the sum over the `σ` whose tableaux
have shape `λ`. For the dual Cauchy element `C′_n = ∑_(λ ⊢ n) s_λ ⊗ s_(λᵗ)` the second factor is
replaced by `F_(comp(σ)ᶜ)`, for the complementary composition.

By Greene's theorem the first row and the first column of the shape of `σ` are as long as the
longest increasing and decreasing subsequences of `σ`. So `ι ⊗ ι` sends the part of `C_n` with the
shapes `λ` whose first row has length `p` and whose first column has length `q` to the part of the
sum with the `σ` whose longest increasing and decreasing subsequences have lengths `p` and `q`.
These lengths are `(List.ofFn σ).maxUnionLength (· ≤ ·) 1` and
`(List.ofFn σ).maxUnionLength (· > ·) 1` (see `List.le_maxUnionLength_one_iff`): the letters of `σ`
are distinct, so its weakly increasing subsequences are strictly increasing.

Collecting the permutations by `comp(σ⁻¹) = α` leaves the ribbon Schur function `r_α` in the second
factor:

`(ι ⊗ id)(C_n) = ∑_α F_α ⊗ r_α` and `(ι ⊗ ι)(C_n) = ∑_(α, β) ⟨r_α, r_β⟩ F_α ⊗ F_β`,

the sums over the compositions of `n`, with `⟨r_α, r_β⟩` the Hall inner product.

For example `(ι ⊗ ι)(C_2) = F_(2) ⊗ F_(2) + F_(1,1) ⊗ F_(1,1)`, from the identity and the
transposition.

The Cauchy elements are elements of the tensor square of the symmetric functions of degree `n`. The
statements below place them in `Λ_R ⊗ Λ_R` and are equalities in `QSym_R ⊗ QSym_R` and in
`QSym_R ⊗ Λ_R`.

## Main results

* `Nat.Partition.toQuasisymmetricFunction_of_stableSchur_tmul_self`: `ι(s_μ) ⊗ ι(s_μ)` as a sum over
  the permutations whose Robinson--Schensted tableaux have shape `μ`.
* `TauCeti.map_toQuasisymmetricFunction_sum_of_stableSchur_tmul_self_eq_sum_perm_wordShape`: the
  image under `ι ⊗ ι` of the sum of `s_μ ⊗ s_μ` over the shapes with a given property, as a sum over
  permutations.
* `TauCeti.map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_perm`,
  `TauCeti.map_toQuasisymmetricFunction_map_lof_stableDualCauchy_eq_sum_perm`: `(ι ⊗ ι)(C_n)` and
  `(ι ⊗ ι)(C′_n)` as sums over the permutations of `n` letters.
* `TauCeti.map_toQuasisymmetricFunction_id_map_lof_stableCauchy`: `(ι ⊗ id)(C_n) = ∑_α F_α ⊗ r_α`.
* `TauCeti.map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_hallInner_ribbonSchur`:
  `(ι ⊗ ι)(C_n) = ∑_(α, β) ⟨r_α, r_β⟩ F_α ⊗ F_β`.
* `Nat.sum_toQuasisymmetricFunction_of_stableSchur_tmul_self_maxUnionLength`: the Cauchy
  expansion restricted to permutations with given longest increasing and decreasing
  subsequence lengths.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.23: Theorem 7.23.2 (the sums over
  permutations), Corollary 7.23.5 (the expansion with ribbon Schur functions), Corollary 7.23.7
  (the expansion with their inner products) and Proposition 7.23.20 (the refinement by the lengths
  of longest increasing and decreasing subsequences).
* C. Defant, *Enumerative Combinatorics* (AxiomMath/EnumerativeCombinatorics, Apache-2.0), at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, where the same identities are proved for formal power
  series in two alphabets. All names are in the namespace `EnumerativeCombinatorics`. In
  `EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/RSKDescent.lean`:
  `sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym`, whose proof is followed here shape by shape,
  and `sum_schurFun_mul_schurFun_conjugate_eq_sum_fundamentalQSym`. In
  `EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/BorderStripSchur.lean`:
  `sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym_mul_skewSchurFun_borderStrip` and
  `sum_schurFun_mul_schurFun_eq_sum_hallInner_borderStrip`, the last one over `ℚ`. In
  `EnumerativeCombinatorics/YoungTableau/Schensted.lean`:
  `sum_card_descentSet_fundamentalQSym_eq_sum_schurFun`, the refinement with the permutations
  collected by their two descent sets.
-/

public section

open Finset TensorProduct

namespace TauCeti

open SymmetricFunction

section CommSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- **The tensor square of a Schur function in the fundamental quasisymmetric functions**: for a
partition `μ` of `n`, `ι(s_μ) ⊗ ι(s_μ)` is the sum of `F_α ⊗ F_β` over the permutations `σ` of
`Fin n` whose Robinson--Schensted tableaux have shape `μ`, for the descent compositions `α` of
`σ⁻¹` and `β` of `σ`. -/
theorem _root_.Nat.Partition.toQuasisymmetricFunction_of_stableSchur_tmul_self (μ : n.Partition) :
    toQuasisymmetricFunction R (DirectSum.of _ n (stableSchur R μ)) ⊗ₜ[R]
        toQuasisymmetricFunction R (DirectSum.of _ n (stableSchur R μ)) =
      ∑ σ : Equiv.Perm (Fin n) with (rsk n σ).1 = μ,
        DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet ⇑σ⁻¹)))
          ⊗ₜ[R]
          DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet σ))) := by
  rw [μ.sum_perm_rsk_fst_eq_descentSet_inv_descentSet fun S T =>
      DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
          (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n S)) ⊗ₜ[R]
        DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
          (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n T))]
  simp only [μ.toQuasisymmetricFunction_of_stableSchur, tmul_sum, sum_tmul]
  exact sum_comm

/-- **Partial sums of the Cauchy element in the fundamental quasisymmetric functions**: for a
property `p` of Young diagrams, `ι ⊗ ι` sends the sum of `s_μ ⊗ s_μ` over the partitions `μ` of `n`
whose diagram has the property `p` to the sum of `F_α ⊗ F_β` over the permutations `σ` of `Fin n`
whose insertion tableau has a shape with the property `p`, for the descent compositions `α` of `σ⁻¹`
and `β` of `σ`. -/
theorem map_toQuasisymmetricFunction_sum_of_stableSchur_tmul_self_eq_sum_perm_wordShape
    (p : YoungDiagram → Prop) [DecidablePred p] :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (∑ μ : n.Partition with p (YoungDiagram.ofPartition μ),
          DirectSum.of (fun i => stableSymmetricSubmodule R i) n (stableSchur R μ) ⊗ₜ[R]
            DirectSum.of (fun i => stableSymmetricSubmodule R i) n (stableSchur R μ)) =
      ∑ σ ∈ {σ : Equiv.Perm (Fin n) | p (List.ofFn σ).wordShape},
        DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet ⇑σ⁻¹)))
          ⊗ₜ[R]
          DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet σ))) := by
  simp only [map_sum, Algebra.TensorProduct.map_tmul,
    Nat.Partition.toQuasisymmetricFunction_of_stableSchur_tmul_self, sum_fiberwise_eq_sum_filter,
    mem_filter_univ, Equiv.Perm.ofPartition_rsk_apply]

/-- **The Cauchy expansion refined by longest subsequences**: for lengths `p` and `q`, the image
under `ι ⊗ ι` of `∑ s_λ ⊗ s_λ` over the partitions `λ` of `n` with first row `p` and first column
`q` is the sum of `F_(comp σ⁻¹) ⊗ F_(comp σ)` over permutations `σ` of `Fin n` whose longest
increasing and decreasing subsequences have those lengths. Here `comp σ` is the composition of
`n` with descent set `Des(σ)`. The coefficients lie in a commutative semiring `R`. Since the letters
of a permutation are distinct, the weakly increasing filter measures the strictly increasing
length. -/
theorem _root_.Nat.sum_toQuasisymmetricFunction_of_stableSchur_tmul_self_maxUnionLength
    (n p q : ℕ) :
    ∑ μ : n.Partition with
        (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
          (YoungDiagram.ofPartition μ).colLen 0 = q,
      toQuasisymmetricFunction R (DirectSum.of _ n (stableSchur R μ)) ⊗ₜ[R]
        toQuasisymmetricFunction R (DirectSum.of _ n (stableSchur R μ)) =
      ∑ σ : Equiv.Perm (Fin n) with
          (List.ofFn (σ : Equiv.Perm (Fin n))).maxUnionLength (· ≤ ·) 1 = p ∧
            (List.ofFn ⇑σ).maxUnionLength (· > ·) 1 = q,
        DirectSum.of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet ⇑σ⁻¹))) ⊗ₜ[R]
          DirectSum.of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet σ))) := by
  simpa only [map_sum, Algebra.TensorProduct.map_tmul, List.maxUnionLength_le_eq_sum_rowLen,
    List.maxUnionLength_gt_eq_sum_colLen, sum_range_one] using
    map_toQuasisymmetricFunction_sum_of_stableSchur_tmul_self_eq_sum_perm_wordShape (R := R)
      (n := n) fun μ => μ.rowLen 0 = p ∧ μ.colLen 0 = q

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The Cauchy element in the fundamental quasisymmetric functions**: `(ι ⊗ ι)(C_n)` is the sum of
`F_α ⊗ F_β` over the permutations `σ` of `Fin n`, for the descent compositions `α` of `σ⁻¹` and `β`
of `σ`. -/
theorem map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_perm :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      ∑ σ : Equiv.Perm (Fin n),
        DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet ⇑σ⁻¹)))
          ⊗ₜ[R]
          DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet σ))) := by
  simpa only [map_lof_stableCauchy, filter_true] using
    map_toQuasisymmetricFunction_sum_of_stableSchur_tmul_self_eq_sum_perm_wordShape (R := R)
      (n := n) fun _ => True

/-- **The dual Cauchy element in the fundamental quasisymmetric functions**: `(ι ⊗ ι)(C′_n)` is the
sum of `F_α ⊗ F_(βᶜ)` over the permutations `σ` of `Fin n`, for the descent composition `α` of `σ⁻¹`
and the complement `βᶜ` of the descent composition `β` of `σ`. -/
theorem map_toQuasisymmetricFunction_map_lof_stableDualCauchy_eq_sum_perm :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableDualCauchy R n)) =
      ∑ σ : Equiv.Perm (Fin n),
        DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet ⇑σ⁻¹)))
          ⊗ₜ[R]
          DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R
              (Composition.ofDescentSet n (descentSet σ)).complement) := by
  -- Apply `id ⊗ κ` to the expansion of `(ι ⊗ ι)(C_n)`, for the complementation `κ` of `QSym_R`. It
  -- satisfies `κ ∘ ι = ι ∘ ω` and sends `F_α` to `F_(αᶜ)`.
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id R (QuasisymmetricFunction R))
    (QuasisymmetricFunction.complement R).toAlgHom)
    (map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_perm (R := R) (n := n))
  rw [← map_omega_map_lof_stableCauchy]
  simpa [map_lof_stableCauchy, -toQuasisymmetricFunction_of] using h

/-- **The Cauchy element pairs the fundamental quasisymmetric functions with the ribbon Schur
functions**: `(ι ⊗ id)(C_n) = ∑_α F_α ⊗ r_α`, the sum over the compositions `α` of `n`. -/
theorem map_toQuasisymmetricFunction_id_map_lof_stableCauchy :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (AlgHom.id R (SymmetricFunction R))
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      ∑ α : Composition n,
        DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
          (stableFundamentalQuasisymmetric R α) ⊗ₜ[R] ribbonSchur R α := by
  -- Expand `ι(s_μ) = ∑_α ⟨s_μ, r_α⟩ F_α`; the second factor of `F_α` is then the expansion
  -- `∑_μ ⟨s_μ, r_α⟩ s_μ` of `r_α` in the Schur basis.
  simp only [map_lof_stableCauchy, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    toQuasisymmetricFunction_of_eq_sum_hallInner_smul, sum_tmul, smul_tmul]
  rw [sum_comm]
  simp_rw [← tmul_sum, hallInner_of_stableSchur_left, ← DirectSum.of_smul, ← map_sum,
    ← stableSchurBasis_apply, Module.Basis.sum_repr, of_ribbonSchur_apply]

/-- **The coordinates of the Cauchy element in the fundamental quasisymmetric functions**:
`(ι ⊗ ι)(C_n) = ∑_(α, β) ⟨r_α, r_β⟩ F_α ⊗ F_β`, the sum over the compositions `α` and `β` of `n`. -/
theorem map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_hallInner_ribbonSchur :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      ∑ α : Composition n, ∑ β : Composition n,
        SymmetricFunction.hallInner R (ribbonSchur R α) (ribbonSchur R β) •
          (DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
              (stableFundamentalQuasisymmetric R α) ⊗ₜ[R]
            DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
              (stableFundamentalQuasisymmetric R β)) := by
  -- Apply `id ⊗ ι` to the expansion of `(ι ⊗ id)(C_n)`.
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id R (QuasisymmetricFunction R))
    (toQuasisymmetricFunction R))
    (map_toQuasisymmetricFunction_id_map_lof_stableCauchy (R := R) (n := n))
  simpa only [map_lof_stableCauchy, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Composition.toQuasisymmetricFunction_ribbonSchur_eq_sum_hallInner_smul, tmul_sum,
    tmul_smul] using h

end CommRing

end TauCeti
