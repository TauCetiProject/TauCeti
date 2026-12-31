/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.LongestSubsequence
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Complement
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Ribbon
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Schur
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InverseDescent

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

The same identities refine by the lengths of the longest increasing and decreasing subsequences,
which are the first row and the first column of the Robinson–Schensted shape.

The fundamental coordinates of a symmetric function are its Hall inner products with the ribbon
Schur functions, and Gessel's expansion identifies `⟨s_λ, r_α⟩` with the number of standard
tableaux of shape `λ` and descent composition `α`. Consequently

`ι(r_α) = ∑_{σ : comp(σ⁻¹) = α} F_(comp σ)`,

`(ι ⊗ id)(C_n) = ∑_α F_α ⊗ r_α`, and
`(ι ⊗ ι)(C_n) = ∑_{α, β} ⟨r_α, r_β⟩ F_α ⊗ F_β`.

For example, `(ι ⊗ ι)(C_2) = F_(2) ⊗ F_(2) + F_(1,1) ⊗ F_(1,1)`, from the identity and the
transposition.

## Main results

* `TauCeti.SymmetricFunction.hallInner_of_stableSchur_ribbonSchur`: `⟨s_λ, r_α⟩` counts the
  standard tableaux of shape `λ` with descent composition `α`.
* `TauCeti.SymmetricFunction.map_toQuasisymmetricFunction_map_lof_stableCauchy`:
  `(ι ⊗ ι)(C_n)` as a sum over permutations.
* `TauCeti.SymmetricFunction.map_toQuasisymmetricFunction_map_lof_stableDualCauchy`:
  the corresponding expansion of `C'_n`.
* `TauCeti.SymmetricFunction.sum_toQuasisymmetricFunction_of_stableSchur_longest`: the expansion
  of `C_n` refined by longest increasing and decreasing subsequences.
* `TauCeti.SymmetricFunction.toQuasisymmetricFunction_ribbonSchur`: the fundamental expansion of
  a ribbon Schur function.
* `TauCeti.SymmetricFunction.map_toQuasisymmetricFunction_id_map_lof_stableCauchy` and
  `TauCeti.SymmetricFunction.map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_hallInner`:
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

variable {R : Type*} [CommRing R]

namespace SymmetricFunction

open Classical in
/-- **The Hall inner product `⟨s_λ, r_α⟩` counts standard tableaux by descent composition**: for a
partition `λ` of `n` and a composition `α` of `n`, it is the number of standard Young tableaux of
shape `λ` whose descent composition is `α`. -/
theorem hallInner_of_stableSchur_ribbonSchur {n : ℕ} (μ : n.Partition) (α : Composition n) :
    hallInner R (of _ n (stableSchur R μ)) (ribbonSchur R α) =
      (#{T : StandardYoungTableau (YoungDiagram.ofPartition μ) |
          Composition.ofDescentSet n T.descents = α} : R) := by
  rw [← fundamentalBasis_repr_toQuasisymmetricFunction,
    Nat.Partition.toQuasisymmetricFunction_of_stableSchur]
  simp [Finsupp.single_apply, sum_boole, eq_comm]

/-- Expanding `C_n` in the Schur basis and applying Gessel's expansion writes `(ι ⊗ ι)(C_n)` as a
sum over pairs of standard tableaux of the same shape. -/
theorem map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_tableau (n : ℕ) :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      ∑ μ : n.Partition,
        ∑ P : StandardYoungTableau (YoungDiagram.ofPartition μ),
          ∑ Q : StandardYoungTableau (YoungDiagram.ofPartition μ),
            of _ n (stableFundamentalQuasisymmetric R
                (Composition.ofDescentSet n P.descents)) ⊗ₜ[R]
              of _ n (stableFundamentalQuasisymmetric R
                (Composition.ofDescentSet n Q.descents)) := by
  rw [map_lof_stableCauchy, map_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [Algebra.TensorProduct.map_tmul, Nat.Partition.toQuasisymmetricFunction_of_stableSchur,
    TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum]

/-- **The quasisymmetric expansion of the Cauchy element**: `(ι ⊗ ι)(C_n)` is the sum, over the
permutations `σ` of `Fin n`, of `F_(comp σ⁻¹) ⊗ F_(comp σ)`. -/
theorem map_toQuasisymmetricFunction_map_lof_stableCauchy (n : ℕ) :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      ∑ σ : Equiv.Perm (Fin n),
        of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet ⇑σ⁻¹))) ⊗ₜ[R]
          of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet σ))) := by
  rw [map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_tableau]
  exact (sum_perm_descentSet_inv_descentSet n fun _ A B =>
    of (fun i => stableQuasisymmetricSubmodule R i) n
        (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n A)) ⊗ₜ[R]
      of (fun i => stableQuasisymmetricSubmodule R i) n
        (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n B))).symm

/-- Applying `id ⊗ κ` to `(ι ⊗ ι)(C_n)` gives `(ι ⊗ ι)(C'_n)`, since `κ` restricts to `ω` and
`C'_n = (id ⊗ ω)(C_n)`. -/
private theorem map_complement_map_toQuasisymmetricFunction_map_lof_stableCauchy (n : ℕ) :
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
theorem map_toQuasisymmetricFunction_map_lof_stableDualCauchy (n : ℕ) :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableDualCauchy R n)) =
      ∑ σ : Equiv.Perm (Fin n),
        of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet ⇑σ⁻¹))) ⊗ₜ[R]
          of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet σ)).complement) := by
  rw [← map_complement_map_toQuasisymmetricFunction_map_lof_stableCauchy,
    map_toQuasisymmetricFunction_map_lof_stableCauchy, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp [QuasisymmetricFunction.complement_of,
    stableQuasisymmetricComplement_stableFundamentalQuasisymmetric]

/-- The filtered Schur expansion of `C_n`, after Gessel's expansion, as a sum over pairs of
tableaux of the same shape. -/
private theorem sum_toQuasisymmetricFunction_of_stableSchur_filter (n p q : ℕ) :
    ∑ μ : n.Partition with
        (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
          (YoungDiagram.ofPartition μ).colLen 0 = q,
      toQuasisymmetricFunction R (of _ n (stableSchur R μ)) ⊗ₜ[R]
        toQuasisymmetricFunction R (of _ n (stableSchur R μ)) =
      ∑ μ : n.Partition,
        ∑ P : StandardYoungTableau (YoungDiagram.ofPartition μ),
          ∑ Q : StandardYoungTableau (YoungDiagram.ofPartition μ),
            if (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
                (YoungDiagram.ofPartition μ).colLen 0 = q then
              of _ n (stableFundamentalQuasisymmetric R
                  (Composition.ofDescentSet n P.descents)) ⊗ₜ[R]
                of _ n (stableFundamentalQuasisymmetric R
                  (Composition.ofDescentSet n Q.descents))
            else 0 := by
  rw [sum_filter]
  refine sum_congr rfl fun μ _ => ?_
  split_ifs with hμ
  · rw [Nat.Partition.toQuasisymmetricFunction_of_stableSchur, TensorProduct.sum_tmul]
    simp_rw [TensorProduct.tmul_sum]
  · simp

/-- **The Cauchy expansion refined by longest subsequences**: for lengths `p` and `q`, the image
under `ι ⊗ ι` of `∑ s_λ ⊗ s_λ` over the partitions `λ` of `n` with first row `p` and first column
`q` is the sum of `F_(comp σ⁻¹) ⊗ F_(comp σ)` over the permutations whose longest increasing and
decreasing subsequences have those lengths. -/
theorem sum_toQuasisymmetricFunction_of_stableSchur_longest (n p q : ℕ) :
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
  have hright :
      ∑ σ : Equiv.Perm (Fin n) with
          σ.longestIncreasingLength = p ∧ σ.longestDecreasingLength = q,
        of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet ⇑σ⁻¹))) ⊗ₜ[R]
          of _ n (stableFundamentalQuasisymmetric R
            (Composition.ofDescentSet n (descentSet σ))) =
        ∑ σ : Equiv.Perm (Fin n),
          if (YoungDiagram.ofPartition (rsk n σ).1).rowLen 0 = p ∧
              (YoungDiagram.ofPartition (rsk n σ).1).colLen 0 = q then
            of (fun i => stableQuasisymmetricSubmodule R i) n
                (stableFundamentalQuasisymmetric R
                  (Composition.ofDescentSet n (descentSet ⇑σ⁻¹))) ⊗ₜ[R]
              of (fun i => stableQuasisymmetricSubmodule R i) n
                (stableFundamentalQuasisymmetric R
                  (Composition.ofDescentSet n (descentSet σ)))
          else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    simp [Equiv.Perm.longestIncreasingLength_eq_rowLen_zero,
      Equiv.Perm.longestDecreasingLength_eq_colLen_zero]
  rw [sum_toQuasisymmetricFunction_of_stableSchur_filter, hright,
    sum_perm_descentSet_inv_descentSet n fun ν A B =>
      if (YoungDiagram.ofPartition ν).rowLen 0 = p ∧
          (YoungDiagram.ofPartition ν).colLen 0 = q then
        of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n A)) ⊗ₜ[R]
          of (fun i => stableQuasisymmetricSubmodule R i) n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n B))
      else 0]

/-- A symmetric function that vanishes outside degree `n` is its degree-`n` component. -/
private theorem eq_of_apply_of_forall_ne {n : ℕ} {f : SymmetricFunction R}
    (hf : ∀ k, k ≠ n → f k = 0) : f = of _ n (f n) := by
  ext k
  obtain rfl | hk := eq_or_ne k n
  · simp
  · rw [hf k hk, of_eq_of_ne _ _ _ hk]

/-- A homogeneous symmetric function of degree `n` is the sum of its Schur coordinates times the
Schur functions. -/
private theorem eq_sum_hallInner_smul_of_stableSchur {n : ℕ} {f : SymmetricFunction R}
    (hf : ∀ k, k ≠ n → f k = 0) :
    f = ∑ μ : n.Partition, hallInner R (of _ n (stableSchur R μ)) f • of _ n (stableSchur R μ) := by
  conv_lhs => rw [eq_of_apply_of_forall_ne hf, ← (stableSchurBasis R n).sum_repr (f n)]
  simp only [map_sum, of_smul, stableSchurBasis_apply]
  refine sum_congr rfl fun μ _ => ?_
  rw [hallInner_of_stableSchur_left]

/-- The image of a homogeneous symmetric function of degree `n` under `ι` expands in the
fundamental basis with coefficients the Hall inner products against the ribbon Schur functions. -/
private theorem toQuasisymmetricFunction_eq_sum_hallInner {n : ℕ} {f : SymmetricFunction R}
    (hf : ∀ k, k ≠ n → f k = 0) :
    toQuasisymmetricFunction R f =
      ∑ α : Composition n, hallInner R f (ribbonSchur R α) •
        of _ n (stableFundamentalQuasisymmetric R α) := by
  rw [eq_of_apply_of_forall_ne hf, toQuasisymmetricFunction_of,
    stableSymmetricToQuasisymmetric_eq_sum_hallInner_smul_stableFundamentalQuasisymmetric, map_sum]
  simp only [of_smul]

open Classical in
/-- **The fundamental expansion of a ribbon Schur function**: `ι(r_α)` is the sum of `F_(comp σ)`
over the permutations `σ` with `comp(σ⁻¹) = α`. -/
theorem toQuasisymmetricFunction_ribbonSchur {n : ℕ} (α : Composition n) :
    toQuasisymmetricFunction R (ribbonSchur R α) =
      ∑ σ ∈ univ.filter
          (fun σ : Equiv.Perm (Fin n) =>
            Composition.ofDescentSet n (descentSet ⇑σ⁻¹) = α),
        of _ n (stableFundamentalQuasisymmetric R
          (Composition.ofDescentSet n (descentSet σ))) := by
  rw [toQuasisymmetricFunction_eq_sum_hallInner fun k hk => ribbonSchur_apply_eq_zero α hk]
  have hcount (β : Composition n) :
      hallInner R (ribbonSchur R α) (ribbonSchur R β) =
        (#{σ : Equiv.Perm (Fin n) |
            Composition.ofDescentSet n (descentSet σ) = β ∧
              Composition.ofDescentSet n (descentSet ⇑σ⁻¹) = α} : R) := by
    rw [hallInner_comm, hallInner_ribbonSchur_eq_natCard_perm_descentSet_eq_and_inv_eq,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hcount, natCast_card_filter, Finset.sum_smul]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Equiv.Perm.inv_def]
  by_cases hα : Composition.ofDescentSet n (descentSet ⇑(Equiv.symm σ)) = α
  · simp only [hα, and_true, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ↓reduceIte]
  · simp [hα]

/-- The mixed expansion `(ι ⊗ id)(C_n) = ∑_α F_α ⊗ r_α`. -/
theorem map_toQuasisymmetricFunction_id_map_lof_stableCauchy (n : ℕ) :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R)
        (AlgHom.id R (SymmetricFunction R))
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      ∑ α : Composition n,
        of _ n (stableFundamentalQuasisymmetric R α) ⊗ₜ[R] ribbonSchur R α := by
  rw [map_lof_stableCauchy, map_sum]
  simp_rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    toQuasisymmetricFunction_eq_sum_hallInner fun _ hk => of_eq_of_ne _ _ _ hk,
    TensorProduct.sum_tmul]
  simp_rw [TensorProduct.smul_tmul]
  rw [sum_comm]
  refine sum_congr rfl fun α _ => ?_
  rw [← TensorProduct.tmul_sum]
  congr 1
  exact (eq_sum_hallInner_smul_of_stableSchur fun k hk => ribbonSchur_apply_eq_zero α hk).symm

/-- **The ribbon expansion of the Cauchy element**:
`(ι ⊗ ι)(C_n) = ∑_{α, β} ⟨r_α, r_β⟩ F_α ⊗ F_β`. -/
theorem map_toQuasisymmetricFunction_map_lof_stableCauchy_eq_sum_hallInner (n : ℕ) :
    Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      ∑ α : Composition n, ∑ β : Composition n,
        hallInner R (ribbonSchur R α) (ribbonSchur R β) •
          (of _ n (stableFundamentalQuasisymmetric R α) ⊗ₜ[R]
            of _ n (stableFundamentalQuasisymmetric R β)) := by
  have hmap :
      Algebra.TensorProduct.map (AlgHom.id R (QuasisymmetricFunction R))
          (toQuasisymmetricFunction R)
          (Algebra.TensorProduct.map (toQuasisymmetricFunction R)
            (AlgHom.id R (SymmetricFunction R))
            (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
              (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n))) =
        Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
          (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) := by
    have hmaps :
        (Algebra.TensorProduct.map (AlgHom.id R (QuasisymmetricFunction R))
            (toQuasisymmetricFunction R)).comp
          (Algebra.TensorProduct.map (toQuasisymmetricFunction R)
            (AlgHom.id R (SymmetricFunction R))) =
        Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R) :=
      Algebra.TensorProduct.ext' fun x y => by simp
    rw [← AlgHom.comp_apply, hmaps]
  rw [← hmap, map_toQuasisymmetricFunction_id_map_lof_stableCauchy, map_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    toQuasisymmetricFunction_eq_sum_hallInner fun k hk => ribbonSchur_apply_eq_zero α hk,
    TensorProduct.tmul_sum]
  simp_rw [TensorProduct.tmul_smul]

end SymmetricFunction

end TauCeti
