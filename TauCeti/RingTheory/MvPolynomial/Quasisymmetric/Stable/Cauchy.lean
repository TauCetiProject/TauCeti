/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.LongestSubsequence.Perm
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Complement
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Ribbon
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Schur
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Basic

/-!
# Quasisymmetric expansions of the Cauchy elements

Let `C_n = ∑_{λ ⊢ n} s_λ ⊗ s_λ` and `C'_n = ∑_{λ ⊢ n} s_λ ⊗ s_(λᵗ)` be the Cauchy element and the
dual Cauchy element of degree `n`, placed in `Λ_R ⊗ Λ_R`, and let `ι : Λ_R → QSym_R` be the
inclusion of the symmetric functions into the quasisymmetric functions. Gessel's expansion writes
`ι(s_λ)` as the sum of the fundamental quasisymmetric functions of the descent compositions of the
standard tableaux of shape `λ`. Combined with the Robinson–Schensted correspondence, this gives

`(ι ⊗ ι)(C_n) = ∑_σ F_(comp σ⁻¹) ⊗ F_(comp σ)`,

the sum running over the permutations of `n` letters. The dual element is the image of `C_n` under
`id ⊗ ω`, and the complementation `κ` of `QSym_R` restricts to `ω`, so

`(ι ⊗ ι)(C'_n) = ∑_σ F_(comp σ⁻¹) ⊗ F_((comp σ)ᶜ)`.

The expansion of `C_n` refines by the Robinson–Schensted shape `μ`, giving
`ι(s_μ) ⊗ ι(s_μ)`, and hence by the lengths of the longest increasing and decreasing
subsequences, which are the first row and the first column of that shape.

The fundamental coordinates of a symmetric function are its Hall inner products with the ribbon
Schur functions. In `Stable/Ribbon.lean`,
`Nat.Partition.hallInner_of_stableSchur_ribbonSchur` interprets `⟨s_λ, r_α⟩` as a tableau count,
and `Composition.toQuasisymmetricFunction_ribbonSchur` expands `ι(r_α)` over permutations.
The ribbon expansions of the Cauchy element are

`(ι ⊗ id)(C_n) = ∑_α F_α ⊗ r_α`, and
`(ι ⊗ ι)(C_n) = ∑_{α, β} ⟨r_α, r_β⟩ F_α ⊗ F_β`.

For example, `(ι ⊗ ι)(C_2) = F_(2) ⊗ F_(2) + F_(1,1) ⊗ F_(1,1)`, from the identity and the
transposition.

## Main results

* `Nat.map_toQuasisymmetricFunction_map_lof_stableCauchy`:
  `(ι ⊗ ι)(C_n)` as a sum over permutations.
* `Nat.map_toQuasisymmetricFunction_map_lof_stableDualCauchy`:
  the corresponding expansion of `C'_n`.
* `Nat.Partition.toQuasisymmetricFunction_of_stableSchur_tmul_self`:
  `ι(s_μ) ⊗ ι(s_μ)` as a sum over the permutations of Robinson–Schensted shape `μ`.
* `Nat.sum_toQuasisymmetricFunction_of_stableSchur_tmul_self_longestLength`:
  the expansion of `C_n` refined by longest increasing and decreasing subsequences.
* `Nat.map_toQuasisymmetricFunction_id_map_lof_stableCauchy` and
  `Nat.map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_hallInner`:
  the mixed and fully quasisymmetric ribbon expansions of `C_n`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.23, Theorem 7.23.2, Corollaries 7.23.4,
  7.23.5 and 7.23.7, and Proposition 7.23.20.
-/

public section

open Finset TensorProduct DirectSum

namespace TauCeti

namespace SymmetricFunction

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **The quasisymmetric expansion for one shape**: for a partition `μ` of `n`,
`ι(s_μ) ⊗ ι(s_μ)` is the sum of `F_(comp σ⁻¹) ⊗ F_(comp σ)` over the permutations `σ` whose
Robinson–Schensted tableaux have shape `μ`. -/
theorem _root_.Nat.Partition.toQuasisymmetricFunction_of_stableSchur_tmul_self
    {n : ℕ} (μ : n.Partition) :
    toQuasisymmetricFunction R (of _ n (stableSchur R μ)) ⊗ₜ[R]
        toQuasisymmetricFunction R (of _ n (stableSchur R μ)) =
      ∑ σ : Equiv.Perm (Fin n) with (rsk n σ).1 = μ,
        of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet ⇑σ⁻¹))) ⊗ₜ[R]
          of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet σ))) := by
  classical
  rw [sum_filter,
    sum_perm_descentSet_inv_descentSet n fun ν A B =>
      if ν = μ then
        of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n A)) ⊗ₜ[R]
          of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n B))
      else 0,
    sum_eq_single μ (by simp +contextual) (by simp)]
  simp only [↓reduceIte]
  rw [Nat.Partition.toQuasisymmetricFunction_of_stableSchur, TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **The quasisymmetric expansion of the Cauchy element**: `(ι ⊗ ι)(C_n)` is the sum, over the
permutations `σ` of `Fin n`, of `F_(comp σ⁻¹) ⊗ F_(comp σ)`. -/
theorem _root_.Nat.map_toQuasisymmetricFunction_map_lof_stableCauchy (n : ℕ) :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      ∑ σ : Equiv.Perm (Fin n),
        of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet ⇑σ⁻¹))) ⊗ₜ[R]
          of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet σ))) := by
  classical
  rw [map_lof_stableCauchy, map_sum]
  simp_rw [Algebra.TensorProduct.map_tmul,
    Nat.Partition.toQuasisymmetricFunction_of_stableSchur_tmul_self]
  exact sum_fiberwise univ (fun σ : Equiv.Perm (Fin n) => (rsk n σ).1) _

/-- Applying `id ⊗ κ` to `(ι ⊗ ι)(C_n)` gives `(ι ⊗ ι)(C'_n)`, since `κ` restricts to `ω` and
`C'_n = (id ⊗ ω)(C_n)`. -/
theorem _root_.Nat.map_complement_map_toQuasisymmetricFunction_map_lof_stableCauchy (n : ℕ) :
    Algebra.TensorProduct.map (AlgHom.id R (QuasisymmetricFunction R))
        (QuasisymmetricFunction.complement R).toAlgHom
        (Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
          (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n))) =
      Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableDualCauchy R n)) := by
  have hmaps :
      (Algebra.TensorProduct.map (AlgHom.id R (QuasisymmetricFunction R))
          (QuasisymmetricFunction.complement R).toAlgHom).comp
        (Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)) =
      (Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)).comp
        (Algebra.TensorProduct.map (AlgHom.id R (SymmetricFunction R))
          (omega R).toAlgHom) :=
    Algebra.TensorProduct.ext' fun x y => by
      simp [QuasisymmetricFunction.complement_toQuasisymmetricFunction]
  rw [← map_omega_map_lof_stableCauchy, ← AlgHom.comp_apply, hmaps, AlgHom.comp_apply]

/-- **The quasisymmetric expansion of the dual Cauchy element**: `(ι ⊗ ι)(C'_n)` is the sum, over
the permutations `σ` of `Fin n`, of `F_(comp σ⁻¹) ⊗ F_((comp σ)ᶜ)`. -/
theorem _root_.Nat.map_toQuasisymmetricFunction_map_lof_stableDualCauchy (n : ℕ) :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableDualCauchy R n)) =
      ∑ σ : Equiv.Perm (Fin n),
        of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet ⇑σ⁻¹))) ⊗ₜ[R]
          of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet σ)).complement) := by
  rw [← Nat.map_complement_map_toQuasisymmetricFunction_map_lof_stableCauchy,
    Nat.map_toQuasisymmetricFunction_map_lof_stableCauchy, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp [QuasisymmetricFunction.complement_of,
    stableQuasisymmetricComplement_stableFundamentalQuasisymmetric]

end CommRing

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **The Cauchy expansion refined by longest subsequences**: for lengths `p` and `q`, the image
under `ι ⊗ ι` of `∑ s_λ ⊗ s_λ` over the partitions `λ` of `n` with first row `p` and first column
`q` is the sum of `F_(comp σ⁻¹) ⊗ F_(comp σ)` over the permutations whose longest increasing and
decreasing subsequences have those lengths. -/
theorem _root_.Nat.sum_toQuasisymmetricFunction_of_stableSchur_tmul_self_longestLength (n p q : ℕ) :
    ∑ μ : n.Partition with
        (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
          (YoungDiagram.ofPartition μ).colLen 0 = q,
      toQuasisymmetricFunction R (of _ n (stableSchur R μ)) ⊗ₜ[R]
        toQuasisymmetricFunction R (of _ n (stableSchur R μ)) =
      ∑ σ : Equiv.Perm (Fin n) with
          σ.longestIncreasingLength = p ∧ σ.longestDecreasingLength = q,
        of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet ⇑σ⁻¹))) ⊗ₜ[R]
          of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet σ))) := by
  classical
  simp only [Equiv.Perm.longestIncreasingLength_eq_rowLen_zero,
    Equiv.Perm.longestDecreasingLength_eq_colLen_zero]
  simp_rw [Nat.Partition.toQuasisymmetricFunction_of_stableSchur_tmul_self]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The mixed expansion `(ι ⊗ id)(C_n) = ∑_α F_α ⊗ r_α`. -/
theorem _root_.Nat.map_toQuasisymmetricFunction_id_map_lof_stableCauchy (n : ℕ) :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R)
        (AlgHom.id R (SymmetricFunction R))
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      ∑ α : Composition n,
        of _ n (stableFundamentalQuasisymmetric R α) ⊗ₜ[R] ribbonSchur R α := by
  rw [map_lof_stableCauchy, map_sum]
  simp_rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    toQuasisymmetricFunction_eq_sum_hallInner, TensorProduct.sum_tmul]
  simp_rw [TensorProduct.smul_tmul]
  rw [sum_comm]
  refine sum_congr rfl fun α _ => ?_
  rw [← TensorProduct.tmul_sum]
  congr 1
  rw [← of_ribbonSchur_apply α]
  exact (eq_sum_hallInner_smul_of_stableSchur _).symm

/-- **The ribbon expansion of the Cauchy element**:
`(ι ⊗ ι)(C_n) = ∑_{α, β} ⟨r_α, r_β⟩ F_α ⊗ F_β`. -/
theorem _root_.Nat.map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_hallInner (n : ℕ) :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      ∑ α : Composition n, ∑ β : Composition n,
        hallInner R (ribbonSchur R α) (ribbonSchur R β) •
          (of _ n (stableFundamentalQuasisymmetric R α) ⊗ₜ[R]
            of _ n (stableFundamentalQuasisymmetric R β)) := by
  have hmap : Algebra.TensorProduct.map (toQuasisymmetricFunction R)
      (toQuasisymmetricFunction R) =
      (Algebra.TensorProduct.map (AlgHom.id R (QuasisymmetricFunction R))
        (toQuasisymmetricFunction R)).comp
        (Algebra.TensorProduct.map (toQuasisymmetricFunction R)
          (AlgHom.id R (SymmetricFunction R))) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  rw [hmap, AlgHom.comp_apply, Nat.map_toQuasisymmetricFunction_id_map_lof_stableCauchy, map_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← of_ribbonSchur_apply α,
    toQuasisymmetricFunction_eq_sum_hallInner, TensorProduct.tmul_sum]
  simp_rw [TensorProduct.tmul_smul]

end CommRing

end SymmetricFunction

end TauCeti
