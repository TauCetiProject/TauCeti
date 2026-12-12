/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur

/-!
# The skew Cauchy identity

Write `C_k = ∑_(ν ⊢ k) s_ν ⊗ s_ν` for the Cauchy element of degree `k` and
`C′_k = ∑_(ν ⊢ k) s_ν ⊗ s_(νᵗ)` for the dual Cauchy element, both placed in `Λ_R ⊗ Λ_R`, and
`s_(λ/μ) = s_μ^⊥ s_λ` for the skew Schur functions. This file proves the **skew Cauchy identity**:
for Young diagrams `λ` and `μ` and natural numbers `a` and `b` with `a + |λ| = b + |μ|`,

`∑_ρ s_(ρ/λ) ⊗ s_(ρ/μ) = ∑_(k ≥ 0) ∑_τ C_k · (s_(μ/τ) ⊗ s_(λ/τ))`

in `Λᵃ ⊗ Λᵇ`, where `ρ` runs over the partitions of `a + |λ|`, `τ` over the partitions with
`|μ| - |τ| = a - k`, and the product is that of the algebra `Λ_R ⊗ Λ_R`. Its image under
`id ⊗ ω` is the **dual skew Cauchy identity**
`∑_ρ s_(ρ/λ) ⊗ s_(ρᵗ/μᵗ) = ∑_(k ≥ 0) ∑_τ C′_k · (s_(μ/τ) ⊗ s_(λᵗ/τᵗ))`. The statements below
are equalities in `Λ_R ⊗ Λ_R`, whose two sides lie in the image of `Λᵃ ⊗ Λᵇ`. In them `b` is not a
parameter: it is determined by `a`, and when `a + |λ| < |μ|` both sides vanish. The sum over `k`
and `τ` is indexed by the size `j = |τ|`, with `k = a + j - |μ|`; only `j ≤ |λ|` contributes,
since `s_(λ/τ) = 0` when `|λ| < |τ|`.

The identity rests on two facts about the Cauchy element, which hold because `f^⊥` is the adjoint
of multiplication by `f` and the Schur functions are orthonormal: skewing one tensor factor of
`C_n` by a function `f` of degree `r` multiplies the other factor by `f`,
`(id ⊗ f^⊥)(C_(r + n)) = (f ⊗ 1) C_n` and `(f^⊥ ⊗ id)(C_(r + n)) = (1 ⊗ f) C_n`. The left side of
the skew Cauchy identity is `(s_λ^⊥ ⊗ s_μ^⊥)(C_(a + |λ|))`, and the coproduct of `s_λ` relates
it to the right side through the Leibniz rule for `s_λ^⊥`.

## Main results

* `TauCeti.SymmetricFunction.lTensor_skew_map_lof_stableCauchy`,
  `TauCeti.SymmetricFunction.rTensor_skew_map_lof_stableCauchy`: for `f` of degree `r`,
  `(id ⊗ f^⊥)(C_(r + n)) = (f ⊗ 1) C_n` and `(f^⊥ ⊗ id)(C_(r + n)) = (1 ⊗ f) C_n`.
* `TauCeti.SymmetricFunction.sum_skewSchur_tmul_skewSchur`: **the skew Cauchy identity**.
* `TauCeti.SymmetricFunction.sum_skewSchur_tmul_skewSchur_transpose`: **the dual skew Cauchy
  identity**.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Example 26: the skew Cauchy identity.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Exercise 7.27.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, Exercise 2.5.11.
-/

public section

open DirectSum Finset TensorProduct YoungDiagram

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- **Skewing the second factor of the Cauchy element multiplies the first**: for `f` of degree
`r`, `(id ⊗ f^⊥)(C_(r + n)) = (f ⊗ 1)(C_n)` in `Λ_R ⊗ Λ_R`, where `C_n = ∑_(ρ ⊢ n) s_ρ ⊗ s_ρ` is
the Cauchy element. -/
theorem lTensor_skew_map_lof_stableCauchy {n r : ℕ} (f : stableSymmetricSubmodule R r) :
    (skew R (of _ r f)).lTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n))
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n)) (stableCauchy R (r + n))) =
      (LinearMap.mulLeft R (of _ r f : SymmetricFunction R)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) := by
  simp only [stableCauchy_def, map_sum, map_tmul, lof_eq_of, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, skew_of_apply_of_eq_sum f _ (add_comm n r),
    tmul_sum, tmul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [smul_tmul', ← sum_tmul]
  -- Expand `f s_σ`, of degree `r + n`, in the Schur basis of that degree.
  simp_rw [of_mul_of, hallInner_of_stableSchur_left, of_eq_same, ← DirectSum.of_smul, ← map_sum,
    ← stableSchurBasis_apply, Module.Basis.sum_repr]

/-- **Skewing the first factor of the Cauchy element multiplies the second**: for `f` of degree
`r`, `(f^⊥ ⊗ id)(C_(r + n)) = (1 ⊗ f)(C_n)` in `Λ_R ⊗ Λ_R`, where `C_n = ∑_(ρ ⊢ n) s_ρ ⊗ s_ρ` is
the Cauchy element. -/
theorem rTensor_skew_map_lof_stableCauchy {n r : ℕ} (f : stableSymmetricSubmodule R r) :
    (skew R (of _ r f)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n))
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n)) (stableCauchy R (r + n))) =
      (LinearMap.mulLeft R (of _ r f : SymmetricFunction R)).lTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) := by
  -- The Cauchy element is symmetric, so this is the previous statement read through the swap.
  have hcomm (m : ℕ) : TensorProduct.comm R _ _
      (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
        (lof R ℕ (fun i => stableSymmetricSubmodule R i) m) (stableCauchy R m)) =
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) m) (stableCauchy R m) := by
    rw [← TensorProduct.map_comm, comm_stableCauchy]
  rw [← hcomm (r + n), LinearMap.rTensor_comm, lTensor_skew_map_lof_stableCauchy,
    ← LinearMap.lTensor_comm, hcomm]

/-- Multiplying the first factor of `(f^⊥ ⊗ id)(C_b)` by `u`, for `f` of degree `r`: this is
`C_(b - r) · (u ⊗ f)` when `r ≤ b`, and `0` when `b < r`. -/
private theorem rTensor_mulLeft_rTensor_skew_map_lof_stableCauchy {b r : ℕ}
    (u : SymmetricFunction R) (f : stableSymmetricSubmodule R r) :
    (LinearMap.mulLeft R u).rTensor _ ((skew R (of _ r f)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) b)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) b) (stableCauchy R b))) =
      if r ≤ b then
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (b - r))
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) (b - r)) (stableCauchy R (b - r)) *
          (u ⊗ₜ[R] of _ r f)
      else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ : ∃ n, b = r + n := ⟨b - r, (Nat.add_sub_cancel' h).symm⟩
    rw [Nat.add_sub_cancel_left, rTensor_skew_map_lof_stableCauchy, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor]
    -- `(u · ⊗ f ·)` is multiplication by `u ⊗ f` in the algebra `Λ_R ⊗ Λ_R`.
    rw [← LinearMap.mulLeft_tmul, LinearMap.mulLeft_apply, mul_comm]
  · -- Each term `f^⊥ s_ρ ⊗ s_ρ` of `(f^⊥ ⊗ id)(C_b)` vanishes, since `f^⊥` lowers degrees by `r`.
    rw [stableCauchy_def, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    have : skew R (of _ r f) (of _ b (stableSchur R ρ)) = 0 :=
      DirectSum.ext fun k => skew_of_of_apply_eq_zero f _ (by omega)
    rw [map_tmul, LinearMap.rTensor_tmul, lof_eq_of, this, zero_tmul, map_zero]

/-- The left side of the skew Cauchy identity is `(s_λ^⊥ ⊗ s_μ^⊥)(C_(|μ| + b))`, which is
`(s_λ^⊥ ∘ s_μ ⊗ id)(C_b)`. -/
private theorem sum_skewSchur_tmul_skewSchur_eq_rTensor (inner₁ inner₂ : YoungDiagram) {a b : ℕ}
    (hb : a + inner₁.card = inner₂.card + b) :
    ∑ ρ : (a + inner₁.card).Partition,
        skewSchur R inner₁ (ofPartition ρ) ⊗ₜ[R] skewSchur R inner₂ (ofPartition ρ) =
      (skew R (of _ inner₁.card (stableSchur R (shapePartition inner₁))) ∘ₗ
          LinearMap.mulLeft R (of _ inner₂.card (stableSchur R (shapePartition inner₂)) :
            SymmetricFunction R)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) b)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) b) (stableCauchy R b)) := by
  rw [LinearMap.rTensor_comp_apply, ← lTensor_skew_map_lof_stableCauchy, ← hb,
    ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
  simp [stableCauchy_def, skewSchur_def, lof_eq_of]

/-- The Leibniz rule for skewing a product by a Schur function, in skew Schur functions:
`s_λ^⊥ ∘ s_μ = ∑_τ s_(μ/τ) ∘ s_(λ/τ)^⊥`, the sum running over the partitions `τ` of the `j ≤ |λ|`,
where `s_μ` and `s_(μ/τ)` stand for multiplication by them. It comes from the coproduct
`Δ s_λ = ∑_τ s_τ ⊗ s_τ^⊥ s_λ`. -/
private theorem skew_comp_mulLeft_eq_sum (inner₁ inner₂ : YoungDiagram) :
    skew R (of _ inner₁.card (stableSchur R (shapePartition inner₁))) ∘ₗ
        LinearMap.mulLeft R (of _ inner₂.card (stableSchur R (shapePartition inner₂)) :
          SymmetricFunction R) =
      ∑ j ∈ range (inner₁.card + 1), ∑ τ : j.Partition,
        LinearMap.mulLeft R (skewSchur R (ofPartition τ) inner₂) ∘ₗ
          skew R (skewSchur R (ofPartition τ) inner₁) := by
  have hskew (j : ℕ) (τ : j.Partition) (x : YoungDiagram) :
      skew R (schurBasis R ⟨j, τ⟩) (of _ x.card (stableSchur R (shapePartition x))) =
        skewSchur R (ofPartition τ) x := by
    rw [schurBasis_apply, skewSchur_def, of_stableSchur_shapePartition_ofPartition]
  -- Only the partitions `τ` with `|τ| ≤ |λ|` have `s_τ^⊥ s_λ ≠ 0`.
  let S : Finset (Σ n : ℕ, n.Partition) := (range (inner₁.card + 1)).sigma fun _ => univ
  have hS : ∀ τ ∉ S, skew R (schurBasis R τ)
      (of _ inner₁.card (stableSchur R (shapePartition inner₁))) = 0 := fun ⟨j, τ⟩ hτ => by
    rw [hskew, skewSchur_eq_zero_of_card_lt]
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true, not_lt] at hτ
    rw [card_ofPartition]
    omega
  rw [skew_comp_mulLeft
    { index := S
      left := schurBasis R
      right := fun τ => skew R (schurBasis R τ) _
      eq := (comul_eq_sum_tmul_skew _ hS).symm }, Finset.sum_sigma]
  simp only [hskew]

/-- **The skew Cauchy identity**: for Young diagrams `λ` and `μ` and a natural number `a`,

`∑_ρ s_(ρ/λ) ⊗ s_(ρ/μ) = ∑_τ C_k · (s_(μ/τ) ⊗ s_(λ/τ))`

in `Λ_R ⊗ Λ_R`, where `ρ` runs over the partitions of `a + |λ|`, `τ` over the partitions of the
numbers `j ≤ |λ|` with `|μ| ≤ a + j`, `k = a + j - |μ|`, and `C_k = ∑_(ν ⊢ k) s_ν ⊗ s_ν` is the
Cauchy element, multiplied in the algebra `Λ_R ⊗ Λ_R`. Both sides lie in `Λᵃ ⊗ Λᵇ` for
`b = a + |λ| - |μ|`, and both vanish when `a + |λ| < |μ|`. The partitions `τ` with `j > |λ|`
contribute nothing, since `s_(λ/τ) = 0` for them. For `λ = μ = ∅` the identity is the definition
of `C_a`. -/
theorem sum_skewSchur_tmul_skewSchur (inner₁ inner₂ : YoungDiagram) (a : ℕ) :
    ∑ ρ : (a + inner₁.card).Partition,
        skewSchur R inner₁ (ofPartition ρ) ⊗ₜ[R] skewSchur R inner₂ (ofPartition ρ) =
      ∑ j ∈ range (inner₁.card + 1) with inner₂.card ≤ a + j, ∑ τ : j.Partition,
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - inner₂.card))
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - inner₂.card))
            (stableCauchy R (a + j - inner₂.card)) *
          (skewSchur R (ofPartition τ) inner₂ ⊗ₜ[R] skewSchur R (ofPartition τ) inner₁) := by
  by_cases hμ : inner₂.card ≤ a + inner₁.card
  swap
  · -- Both sides vanish: `s_(ρ/μ) = 0` for `|ρ| < |μ|`, and the sum over `j` is empty.
    rw [Finset.sum_eq_zero fun ρ _ => by
      rw [skewSchur_eq_zero_of_card_lt (inner := inner₂) (by rw [card_ofPartition]; omega),
        tmul_zero]]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    rw [Finset.mem_filter, Finset.mem_range] at hj
    omega
  obtain ⟨b, hb⟩ : ∃ b, a + inner₁.card = inner₂.card + b := ⟨_, (Nat.add_sub_cancel' hμ).symm⟩
  rw [sum_skewSchur_tmul_skewSchur_eq_rTensor inner₁ inner₂ hb, skew_comp_mulLeft_eq_sum,
    Finset.sum_filter]
  simp only [← LinearMap.coe_rTensorHom, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  -- `s_(λ/τ)` has degree `r = |λ| - j`, and `r ≤ b` exactly when `|μ| ≤ a + j`.
  obtain ⟨r, hr⟩ : ∃ r, r + j = inner₁.card := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have hτ (τ : j.Partition) : r + (ofPartition τ).card = inner₁.card := by
    rw [card_ofPartition, hr]
  simp only [LinearMap.coe_rTensorHom, LinearMap.rTensor_comp_apply]
  split_ifs with hj'
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← of_skewSchur_apply (hτ τ), rTensor_mulLeft_rTensor_skew_map_lof_stableCauchy,
      ite_eq_left (by omega), show b - r = a + j - inner₂.card by omega]
  · refine Finset.sum_eq_zero fun τ _ => ?_
    rw [← of_skewSchur_apply (hτ τ), rTensor_mulLeft_rTensor_skew_map_lof_stableCauchy,
      ite_eq_right (by omega)]

/-- The image of the Cauchy element under `id ⊗ ω` is the dual Cauchy element, in `Λ_R ⊗ Λ_R`. -/
private theorem map_omega_map_lof_stableCauchy (k : ℕ) :
    Algebra.TensorProduct.map (AlgHom.id R (SymmetricFunction R)) (omega R).toAlgHom
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) k)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) k) (stableCauchy R k)) =
      TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) k)
        (lof R ℕ (fun i => stableSymmetricSubmodule R i) k) (stableDualCauchy R k) := by
  simp [stableCauchy_def, stableDualCauchy_def, lof_eq_of]

/-- **The dual skew Cauchy identity**: for Young diagrams `λ` and `μ` and a natural number `a`,

`∑_ρ s_(ρ/λ) ⊗ s_(ρᵗ/μᵗ) = ∑_τ C′_k · (s_(μ/τ) ⊗ s_(λᵗ/τᵗ))`

in `Λ_R ⊗ Λ_R`, where `ρ` runs over the partitions of `a + |λ|`, `τ` over the partitions of the
numbers `j ≤ |λ|` with `|μ| ≤ a + j`, `k = a + j - |μ|`, and `C′_k = ∑_(ν ⊢ k) s_ν ⊗ s_(νᵗ)` is
the dual Cauchy element, multiplied in the algebra `Λ_R ⊗ Λ_R`. It is the image of the skew Cauchy
identity `TauCeti.SymmetricFunction.sum_skewSchur_tmul_skewSchur` under `id ⊗ ω`. -/
theorem sum_skewSchur_tmul_skewSchur_transpose (inner₁ inner₂ : YoungDiagram) (a : ℕ) :
    ∑ ρ : (a + inner₁.card).Partition,
        skewSchur R inner₁ (ofPartition ρ) ⊗ₜ[R]
          skewSchur R inner₂.transpose (ofPartition ρ).transpose =
      ∑ j ∈ range (inner₁.card + 1) with inner₂.card ≤ a + j, ∑ τ : j.Partition,
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - inner₂.card))
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - inner₂.card))
            (stableDualCauchy R (a + j - inner₂.card)) *
          (skewSchur R (ofPartition τ) inner₂ ⊗ₜ[R]
            skewSchur R (ofPartition τ).transpose inner₁.transpose) := by
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom)
    (sum_skewSchur_tmul_skewSchur (R := R) inner₁ inner₂ a)
  simp only [map_sum, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom, omega_skewSchur, map_omega_map_lof_stableCauchy] at h
  exact h

end TauCeti.SymmetricFunction
