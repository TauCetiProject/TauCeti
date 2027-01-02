/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.CompactWeight.Orthogonal
import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule

/-!
# The irreducible finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-modules in compact weights

For `n : ℕ` the vectors of `TauCeti.CompactWeightModule (-n) μ` supported on the weights
`-n, -n + 2, …, n` form a Lie submodule `TauCeti.gl2FiniteModule n μ` of dimension `n + 1`, since
the coefficient `(-n + ℓ) / 2` of `X_c` vanishes at `ℓ = n` and the coefficient `(-n - ℓ) / 2` of
`Y_c` at `ℓ = -n`. It is stable under `O(2)`, and its twist by the character `det^δ` of `O(2)`,
`TauCeti.gl2FiniteGKModule n δ μ`, is an irreducible `(𝔤𝔩₂(ℂ), O(2))`-module with central scalar `μ`
and Casimir `n (n + 2) / 4`. The reflection `A = diag(1, -1)` acts on it by
`v_ℓ ↦ (-1) ^ δ v_{-ℓ}`.

These modules are the twists of the symmetric powers of the standard representation of `GL₂(ℝ)` by
characters of the determinant
(`TauCeti.exists_bijective_gl2FiniteGKModuleHom_gl2CoefficientGKModule`). They are all the
irreducible finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-modules with compact weights
(`TauCeti.GKModule.IsIrreducible.exists_bijective_gl2FiniteGKModuleHom`).

## Main definitions

* `TauCeti.gl2FiniteWeights n`: the weights `|ℓ| ≤ n`, `ℓ ≡ n mod 2`.
* `TauCeti.gl2FiniteModule n μ`: the `𝔤𝔩₂(ℂ)`-module of the vectors supported on them.
* `TauCeti.gl2FiniteGKModule n δ μ`: the `(𝔤𝔩₂(ℂ), O(2))`-module, twisted by `det^δ`.

## Main results

* `TauCeti.finrank_gl2FiniteModule`: its dimension is `n + 1`.
* `TauCeti.isIrreducible_gl2FiniteGKModule`: it is irreducible.
* `TauCeti.hasFiniteMultiplicities_gl2FiniteGKModule`,
  `TauCeti.isHarishChandraModule_gl2FiniteGKModule`: it is admissible, and a Harish-Chandra module.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
* The construction of the `(𝔤𝔩₂(ℂ), O(2))`-module follows the formal template of
  `TauCeti.RepresentationTheory.PrincipalSeries.GL2.GKModule`.
-/

public section

noncomputable section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open CompactWeightModule

variable {n : ℕ} {δ : ZMod 2} {μ : ℂ} {ℓ : ℤ}

/-! ### The weights -/

/-- The weights `-n, -n + 2, …, n` of `TauCeti.gl2FiniteModule n μ`: the `ℓ ≡ n mod 2` with
`|ℓ| ≤ n`. -/
def gl2FiniteWeights (n : ℕ) : Set ℤ := {ℓ | |ℓ| ≤ n ∧ ℓ % 2 = (n : ℤ) % 2}

/-- Membership in the weights of `TauCeti.gl2FiniteModule n μ`. -/
@[simp]
theorem mem_gl2FiniteWeights : ℓ ∈ gl2FiniteWeights n ↔ |ℓ| ≤ n ∧ ℓ % 2 = (n : ℤ) % 2 :=
  Iff.rfl

/-- The weights of `TauCeti.gl2FiniteModule n μ` are the `2i - n` with `0 ≤ i ≤ n`. -/
theorem mem_gl2FiniteWeights_iff_exists_fin :
    ℓ ∈ gl2FiniteWeights n ↔ ∃ i : Fin (n + 1), ℓ = 2 * i - n := by
  rw [mem_gl2FiniteWeights, abs_le]
  constructor
  · intro h
    exact ⟨⟨((ℓ + n) / 2).toNat, by omega⟩, by simp only; omega⟩
  · rintro ⟨i, rfl⟩
    have := i.is_le
    omega

/-- The weights of `TauCeti.gl2FiniteModule n μ` form a symmetric set. -/
theorem neg_mem_gl2FiniteWeights_iff : -ℓ ∈ gl2FiniteWeights n ↔ ℓ ∈ gl2FiniteWeights n := by
  simp only [mem_gl2FiniteWeights, abs_neg]
  omega

/-- If raising leaves the weights of `TauCeti.gl2FiniteModule n μ` at `ℓ`, then the coefficient
`(-n + ℓ) / 2` of `X_c` vanishes there. -/
theorem gl2FiniteWeights_raise :
    ∀ ℓ ∈ gl2FiniteWeights n, ℓ + 2 ∉ gl2FiniteWeights n → (-(n : ℂ)) + ℓ = 0 := fun ℓ hℓ h ↦ by
  have : ℓ = n := by
    simp only [mem_gl2FiniteWeights, abs_le] at hℓ h
    omega
  simp [this]

/-- If lowering leaves the weights of `TauCeti.gl2FiniteModule n μ` at `ℓ`, then the coefficient
`(-n - ℓ) / 2` of `Y_c` vanishes there. -/
theorem gl2FiniteWeights_lower :
    ∀ ℓ ∈ gl2FiniteWeights n, ℓ - 2 ∉ gl2FiniteWeights n → (-(n : ℂ)) - ℓ = 0 := fun ℓ hℓ h ↦ by
  have : ℓ = -n := by
    simp only [mem_gl2FiniteWeights, abs_le] at hℓ h
    omega
  simp [this]

/-- The weights of `TauCeti.gl2FiniteModule n μ` are the `n + 1` integers `n, n - 2, …, -n` of
`TauCeti.DiscreteSeries.doubledBlock (n + 1)`. -/
private theorem gl2FiniteWeights_eq_coe_doubledBlock (n : ℕ) :
    gl2FiniteWeights n = ↑(DiscreteSeries.doubledBlock (n + 1)) := by
  ext ℓ
  rw [mem_gl2FiniteWeights, Finset.mem_coe, DiscreteSeries.mem_doubledBlock, Int.even_iff]
  push_cast
  omega

/-! ### The `𝔤𝔩₂(ℂ)`-module -/

variable (n μ) in
/-- **The irreducible `𝔤𝔩₂(ℂ)`-module of dimension `n + 1`** and central scalar `μ`, on the compact
weights `-n, -n + 2, …, n`, with `H_c v_ℓ = ℓ v_ℓ`, `X_c v_ℓ = (-n + ℓ) / 2 v_{ℓ + 2}` and
`Y_c v_ℓ = (-n - ℓ) / 2 v_{ℓ - 2}`. -/
def gl2FiniteModule :
    LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule (-(n : ℂ)) μ) :=
  weightLieSubmodule (-(n : ℂ)) μ (gl2FiniteWeights n) gl2FiniteWeights_raise gl2FiniteWeights_lower

/-- Membership in `TauCeti.gl2FiniteModule n μ`: the coordinates are supported on its weights. -/
theorem mem_gl2FiniteModule_iff {v : CompactWeightModule (-(n : ℂ)) μ} :
    v ∈ gl2FiniteModule n μ ↔
      equivFinsupp (-(n : ℂ)) μ v ∈ Finsupp.supported ℂ ℂ (gl2FiniteWeights n) :=
  mem_weightLieSubmodule

/-- `v_ℓ` lies in `TauCeti.gl2FiniteModule n μ` for each of its weights `ℓ`. -/
theorem weightVector_mem_gl2FiniteModule (hℓ : ℓ ∈ gl2FiniteWeights n) :
    weightVector (-(n : ℂ)) μ ℓ ∈ gl2FiniteModule n μ :=
  weightVector_mem_weightLieSubmodule hℓ

/-- `v_ℓ` lies in `TauCeti.gl2FiniteModule n μ` exactly when `ℓ` is one of its weights. -/
@[simp]
theorem weightVector_mem_gl2FiniteModule_iff :
    weightVector (-(n : ℂ)) μ ℓ ∈ gl2FiniteModule n μ ↔ ℓ ∈ gl2FiniteWeights n :=
  weightVector_mem_weightLieSubmodule_iff

variable (n μ) in
/-- The coordinates of a vector of `TauCeti.gl2FiniteModule n μ` at its `n + 1` weights. -/
private def gl2FiniteModuleEquiv : gl2FiniteModule n μ ≃ₗ[ℂ] (gl2FiniteWeights n →₀ ℂ) :=
  (LinearEquiv.ofEq _ _ toSubmodule_weightLieSubmodule).trans <|
    ((equivFinsupp (-(n : ℂ)) μ).ofSubmodule'
      (Finsupp.supported ℂ ℂ (gl2FiniteWeights n))).trans (Finsupp.supportedEquivFinsupp _)

/-- `TauCeti.gl2FiniteModule n μ` is finite-dimensional. -/
instance finiteDimensional_gl2FiniteModule : FiniteDimensional ℂ (gl2FiniteModule n μ) :=
  have : Finite (gl2FiniteWeights n) := by
    rw [gl2FiniteWeights_eq_coe_doubledBlock]
    exact (Finset.finite_toSet _).to_subtype
  Module.Finite.equiv (gl2FiniteModuleEquiv n μ).symm

variable (n μ) in
/-- **`TauCeti.gl2FiniteModule n μ` has dimension `n + 1`.** -/
@[simp]
theorem finrank_gl2FiniteModule : Module.finrank ℂ (gl2FiniteModule n μ) = n + 1 := by
  rw [(gl2FiniteModuleEquiv n μ).finrank_eq, gl2FiniteWeights_eq_coe_doubledBlock,
    Module.finrank_finsupp_self]
  exact (Fintype.card_coe _).trans (DiscreteSeries.card_doubledBlock _)

/-- `TauCeti.gl2FiniteModule n μ` is nonzero, of dimension `n + 1`. -/
instance nontrivial_gl2FiniteModule : Nontrivial (gl2FiniteModule n μ) :=
  Module.nontrivial_of_finrank_pos (R := ℂ) (by simp)

/-- **The central scalar of `TauCeti.gl2FiniteModule n μ` is `μ`.** -/
theorem one_lie_gl2FiniteModule (v : gl2FiniteModule n μ) :
    ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v :=
  one_lie_lieSubmodule _ v

/-- **The Casimir operator of `TauCeti.gl2FiniteModule n μ` is `n (n + 2) / 4`.** -/
theorem gl2Casimir_gl2FiniteModule (v : gl2FiniteModule n μ) :
    gl2Casimir (gl2FiniteModule n μ) v = ((n : ℂ) * (n + 2) / 4) • v := by
  rw [gl2Casimir_lieSubmodule]
  congr 1
  ring

/-- **Irreducibility of `TauCeti.gl2FiniteModule n μ` as a `𝔤𝔩₂(ℂ)`-module.** The coefficients of
`X_c` and `Y_c` vanish only at the ends of its string of weights, so each weight vector generates
all of them. -/
theorem eq_bot_or_eq_gl2FiniteModule
    {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule (-(n : ℂ)) μ)}
    (hN : N ≤ gl2FiniteModule n μ) : N = ⊥ ∨ N = gl2FiniteModule n μ := by
  refine eq_bot_or_eq_of_forall_weightVector_mem (fun _ ↦ mem_gl2FiniteModule_iff) hN
    fun ℓ hℓ j hj h ↦ ?_
  rw [mem_gl2FiniteWeights, abs_le] at hℓ hj
  rcases le_total ℓ j with hle | hle
  · rw [show j = ℓ + 2 * (((j - ℓ) / 2).toNat : ℕ) by omega]
    refine weightVector_add_two_mul_mem (fun s hs h0 ↦ ?_) h
    have : -(n : ℤ) + (ℓ + 2 * s) = 0 := by exact_mod_cast h0
    omega
  · rw [show j = ℓ - 2 * (((ℓ - j) / 2).toNat : ℕ) by omega]
    refine weightVector_sub_two_mul_mem (fun s hs h0 ↦ ?_) h
    have : -(n : ℤ) - (ℓ - 2 * s) = 0 := by exact_mod_cast h0
    omega

/-! ### The `(𝔤𝔩₂(ℂ), O(2))`-module -/

variable (n μ) in
/-- `TauCeti.gl2FiniteModule n μ` as a `(𝔤𝔩₂(ℂ), O(2))`-submodule of the module of all compact
weights: `O(2)` preserves its symmetric set of weights. -/
def gl2FiniteGKSubmodule : GKSubmodule (CompactWeightModule.gkModule (-(n : ℂ)) μ) :=
  weightGKSubmodule (gl2FiniteModule n μ) mem_gl2FiniteModule_iff neg_mem_gl2FiniteWeights_iff

/-- The underlying Lie submodule of `TauCeti.gl2FiniteGKSubmodule n μ`. -/
@[simp]
theorem toLieSubmodule_gl2FiniteGKSubmodule (n : ℕ) (μ : ℂ) :
    (gl2FiniteGKSubmodule n μ).toLieSubmodule = gl2FiniteModule n μ :=
  (rfl)

variable (n δ μ) in
/-- **The irreducible finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-module** of dimension `n + 1`, central
scalar `μ` and sign `δ`: `TauCeti.gl2FiniteModule n μ`, on which `g ∈ O(2)` acts by
`(det g) ^ δ • TauCeti.CompactWeightModule.orthogonalRep (-n) μ g`. -/
def gl2FiniteGKModule : GKModule (orthogonalAd (Fin 2)) (gl2FiniteModule n μ) :=
  signTwist (gl2FiniteGKSubmodule n μ) δ

/-- `g ∈ O(2)` acts on `TauCeti.gl2FiniteGKModule n δ μ` by `(det g) ^ δ • g`, where `g` acts on the
compact weights by `TauCeti.CompactWeightModule.orthogonalRep`. -/
@[simp]
theorem gl2FiniteGKModule_ρ_apply_coe (g : orthogonalGroup (Fin 2) ℝ) (v : gl2FiniteModule n μ) :
    ((gl2FiniteGKModule n δ μ).ρ g v : CompactWeightModule (-(n : ℂ)) μ) =
      ((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep (-(n : ℂ)) μ g v :=
  signTwist_ρ_apply_coe (gl2FiniteGKSubmodule n μ) δ g v

/-- The reflection `A = diag(1, -1)` acts on `TauCeti.gl2FiniteGKModule n δ μ` by `(-1) ^ δ` times
`TauCeti.CompactWeightModule.reflection`. -/
theorem gl2FiniteGKModule_ρ_orthogonalDiagonalReflection_apply_coe (v : gl2FiniteModule n μ) :
    ((gl2FiniteGKModule n δ μ).ρ (orthogonalDiagonalReflection ℝ 1) v :
      CompactWeightModule (-(n : ℂ)) μ) = ((-1 : ℂ) ^ δ.val) • reflection (-(n : ℂ)) μ v :=
  signTwist_ρ_orthogonalDiagonalReflection_apply_coe (gl2FiniteGKSubmodule n μ) δ v

/-- **The reflection `A = diag(1, -1)` sends `v_ℓ` to `(-1) ^ δ v_{-ℓ}`** in
`TauCeti.gl2FiniteGKModule n δ μ`. -/
theorem gl2FiniteGKModule_ρ_orthogonalDiagonalReflection_weightVector
    (hℓ : ℓ ∈ gl2FiniteWeights n) :
    ((gl2FiniteGKModule n δ μ).ρ (orthogonalDiagonalReflection ℝ 1)
        ⟨weightVector (-(n : ℂ)) μ ℓ, weightVector_mem_gl2FiniteModule hℓ⟩ :
          CompactWeightModule (-(n : ℂ)) μ) =
      ((-1 : ℂ) ^ δ.val) • weightVector (-(n : ℂ)) μ (-ℓ) := by
  rw [gl2FiniteGKModule_ρ_orthogonalDiagonalReflection_apply_coe, reflection_weightVector]

variable (n δ μ) in
/-- **`TauCeti.gl2FiniteGKModule n δ μ` is irreducible.** -/
theorem isIrreducible_gl2FiniteGKModule : (gl2FiniteGKModule n δ μ).IsIrreducible := by
  refine isIrreducible_signTwist_iff.2 ?_
  have : Nontrivial (gl2FiniteGKSubmodule n μ).toLieSubmodule := by
    rw [toLieSubmodule_gl2FiniteGKSubmodule]
    infer_instance
  refine isIrreducible_submodule_of_reflection fun _ hN _ ↦ ?_
  rw [toLieSubmodule_gl2FiniteGKSubmodule] at hN ⊢
  exact eq_bot_or_eq_gl2FiniteModule hN

variable (n δ μ) in
/-- **`TauCeti.gl2FiniteGKModule n δ μ` is admissible**: its `O(2)`-action has finite
multiplicities, since it is finite-dimensional. -/
theorem hasFiniteMultiplicities_gl2FiniteGKModule :
    (gl2FiniteGKModule n δ μ).ρ.HasFiniteMultiplicities :=
  Representation.hasFiniteMultiplicities_of_finiteDimensional _

variable (n δ μ) in
/-- **`TauCeti.gl2FiniteGKModule n δ μ` is a Harish-Chandra module**: it is admissible and finitely
generated over `𝔤𝔩₂(ℂ)`, since it is finite-dimensional. -/
theorem isHarishChandraModule_gl2FiniteGKModule :
    (gl2FiniteGKModule n δ μ).IsHarishChandraModule :=
  GKModule.isHarishChandraModule_of_finiteDimensional _

end TauCeti
