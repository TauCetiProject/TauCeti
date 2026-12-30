/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.OmegaModels.Axioms
public import TauCeti.SecondOrderArithmetic.OmegaModels.Definability
public import TauCeti.SecondOrderArithmetic.OmegaModels.JumpIdeal
import TauCeti.Computability.Primrec.List

/-!
# `ω`-models of `RCA₀` and `ACA₀`

An `ω`-model `M : SecondOrder.Model ℕ` (with the standard arithmetic
`L2.instCompatibleArithNat`) is determined by its collection `M.sets` of subsets of `ℕ`. This
file characterizes the `ω`-models of the subsystems `RCA₀` and `ACA₀` by closure properties of
that collection:

* `M ⊨ RCA₀` if and only if `M.sets` is a Turing ideal [S, Remark I.7.5; DM, 5.5.3];
* `M ⊨ ACA₀` if and only if `M.sets` is a jump ideal [S, Remark I.3.4; DM, 5.6.3].

Since the computable sets `REC` form the least Turing ideal and the arithmetical sets `ARITH`
form the least jump ideal, `(ℕ, REC)` is the least `ω`-model of `RCA₀` and `(ℕ, ARITH)` is the
least `ω`-model of `ACA₀`. As `REC` is not closed under the Turing jump, `(ℕ, REC)` is a model of
`RCA₀` but not of `ACA₀`.

The proofs combine the semantic characterizations of the comprehension schemes with the
definability bridge between `L₂`-formulas and the relativized arithmetical hierarchy: a
`Δ⁰₁` (respectively arithmetical) formula with set parameters in `M.sets` defines a set that is
`Δ⁰₁` (respectively `Σ⁰ₖ` for some `k`) relative to a common Turing upper bound of the
parameters, and conversely `Δ⁰₁` comprehension already yields downward closure under Turing
reducibility, while `Σ⁰₁` comprehension yields closure under the jump.

## Main results

* `TauCeti.SecondOrderArithmetic.join_mem_sets_of_models_sigma0kCA_zero`: every `ω`-model of
  `Σ⁰₀` comprehension is closed under the parity join.
* `TauCeti.SecondOrderArithmetic.isTuringIdeal_sets_of_models_delta01CA`,
  `TauCeti.SecondOrderArithmetic.models_delta01CA_of_isTuringIdeal`, and
  `TauCeti.SecondOrderArithmetic.models_delta01CA_iff_isTuringIdeal`: an `ω`-model satisfies
  `Δ⁰₁` comprehension if and only if its sets form a Turing ideal.
* `TauCeti.SecondOrderArithmetic.isJumpIdeal_sets_of_models_sigma0kCA_one`,
  `TauCeti.SecondOrderArithmetic.models_arithCA_of_isJumpIdeal`,
  `TauCeti.SecondOrderArithmetic.models_arithCA_iff_isJumpIdeal`, and
  `TauCeti.SecondOrderArithmetic.models_arithCA_iff_models_sigma0kCA`: every `ω`-model of `Σ⁰₁`
  comprehension is a jump ideal, every jump ideal satisfies arithmetical comprehension, and for
  `k ≥ 1` an `ω`-model satisfies `arithCA` iff it satisfies `sigma0kCA k`.
* `TauCeti.SecondOrderArithmetic.models_RCA0_iff_isTuringIdeal` and
  `TauCeti.SecondOrderArithmetic.omegaModel_models_RCA0_iff`: the `ω`-models of `RCA₀` are
  exactly the Turing ideals.
* `TauCeti.SecondOrderArithmetic.recModel_models_RCA0`,
  `TauCeti.SecondOrderArithmetic.REC_subset_sets_of_models_RCA0`, and
  `TauCeti.SecondOrderArithmetic.isLeast_sets_models_RCA0`: `(ℕ, REC)` is the least
  `ω`-model of `RCA₀`.
* `TauCeti.SecondOrderArithmetic.models_ACA0_iff_isJumpIdeal`,
  `TauCeti.SecondOrderArithmetic.omegaModel_models_ACA0_iff`, and
  `TauCeti.SecondOrderArithmetic.models_ACA0_iff_models_sigma0kCA`: the `ω`-models of `ACA₀` are
  exactly the jump ideals (and, for `k ≥ 1`, the `ω`-models of `sigma0kCA k`).
* `TauCeti.SecondOrderArithmetic.arithModel_models_ACA0`,
  `TauCeti.SecondOrderArithmetic.ARITH_subset_sets_of_models_ACA0`, and
  `TauCeti.SecondOrderArithmetic.isLeast_sets_models_ACA0`: `(ℕ, ARITH)` is the least
  `ω`-model of `ACA₀`.
* `TauCeti.SecondOrderArithmetic.not_recModel_models_ACA0` and
  `TauCeti.SecondOrderArithmetic.not_RCA0_entailsTheory_ACA0`: `(ℕ, REC)` is not a model of
  `ACA₀`, so `RCA₀` does not semantically entail `ACA₀`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.3, I.7, II.1, III.1, VIII.1.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, §§5.5–5.6.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder TauCeti.ArithmeticalHierarchy
open scoped Computability FirstOrder TauCeti.SecondOrder L2

section OmegaModels

variable {M : SecondOrder.Model ℕ}

/-- Every `ω`-model of `Σ⁰₀` comprehension is closed under the parity join. -/
theorem join_mem_sets_of_models_sigma0kCA_zero (hM : M ⊨ sigma0kCA 0) {X Y : Set ℕ}
    (hX : X ∈ M.sets) (hY : Y ∈ M.sets) : X.join Y ∈ M.sets := by
  -- The `Σ⁰₀` formula `∃ k < x + 1, (x = k + k ∧ k ∈ X) ∨ (x = k + k + 1 ∧ k ∈ Y)`, with set
  -- parameters `X` and `Y`, defines the join of `X` and `Y`.
  let x : L2.Term (Empty ⊕ Fin 2) := &(0 : Fin 2)
  let k : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 1 2 :=
    L2.exLtN (&(Fin.last 0) + 1)
      (((x =' (k + k) : BareFormula L2 2 2) ⊓ BoundedFormula.bdMem k 0) ⊔
        ((x =' (k + k + 1) : BareFormula L2 2 2) ⊓ BoundedFormula.bdMem k 1))
  have hφ : φ.IsSigma0 0 := BoundedFormula.isArithLevel_zero_iff.mpr (by simp [φ])
  obtain ⟨Z, hZ⟩ := (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hM 0 2 φ hφ)
    Fin.elim0 ![⟨X, hX⟩, ⟨Y, hY⟩]
  have hZXY : (Z : Set ℕ) = X.join Y := Set.ext fun n => by
    suffices (∃ m ≤ n, (n = m + m ∧ m ∈ X) ∨ (n = m + m + 1 ∧ m ∈ Y)) ↔ n ∈ X.join Y by
      rw [SetLike.mem_coe, hZ n, ← this]
      simp [φ, x, k, BareFormula.Realize, Fin.snoc]
    rw [Set.mem_join]
    constructor
    · rintro ⟨m, -, ⟨rfl, hm⟩ | ⟨rfl, hm⟩⟩
      · exact Or.inl ⟨by omega, by convert hm using 1; omega⟩
      · exact Or.inr ⟨by omega, by convert hm using 1; omega⟩
    · rintro (⟨h2, hm⟩ | ⟨h2, hm⟩)
      · exact ⟨n / 2, by omega, Or.inl ⟨by omega, hm⟩⟩
      · exact ⟨n / 2, by omega, Or.inr ⟨by omega, hm⟩⟩
  exact hZXY ▸ Z.coe_mem_sets

/-- Every `ω`-model of `Δ⁰₁` comprehension, in particular every `ω`-model of `RCA₀`, is a Turing
ideal. -/
theorem isTuringIdeal_sets_of_models_delta01CA (hM : M ⊨ delta01CA) : IsTuringIdeal M.sets where
  nonempty := M.nonempty_sets
  join_mem :=
    join_mem_sets_of_models_sigma0kCA_zero (models_sigma0kCA_zero_of_models_delta0kCA hM)
  mem_of_turingReducible := mem_sets_of_models_delta01CA_of_turingReducible hM

/-- Every `ω`-model whose sets form a Turing ideal satisfies `Δ⁰₁` comprehension. -/
theorem models_delta01CA_of_isTuringIdeal (hS : IsTuringIdeal M.sets) : M ⊨ delta01CA :=
  models_delta0kCA_iff.mpr fun _ _ φ ψ hφ hψ => (M.satisfies_deltaCAInstance φ ψ).mpr
    fun ρ σ hiff => by
      obtain ⟨Y, hY, hred⟩ := hS.exists_mem_forall_turingReducible fun j => (σ j).coe_mem_sets
      have hX : {x | φ.Realize M (Fin.snoc ρ x) σ}.oracle ≤ᵀ Y.oracle :=
        isDelta_one_mem_iff_turingReducible.mp <| isDelta_iff.mpr ⟨hφ.isSigma_realize_snoc ρ hred,
          (hψ.isPi_realize_snoc ρ hred).of_eq fun x => (hiff x).symm⟩
      exact ⟨⟨_, hS.mem_of_turingReducible hY hX⟩, fun _ => Iff.rfl⟩

variable (M) in
/-- An `ω`-model satisfies `Δ⁰₁` comprehension if and only if its sets form a Turing ideal
[S, II.1.7; DM, 5.5.3]. -/
theorem models_delta01CA_iff_isTuringIdeal : M ⊨ delta01CA ↔ IsTuringIdeal M.sets :=
  ⟨isTuringIdeal_sets_of_models_delta01CA, models_delta01CA_of_isTuringIdeal⟩

variable (M) in
/-- An `ω`-model satisfies `RCA₀` if and only if its sets form a Turing ideal
[S, Remark I.7.5; DM, 5.5.3]. -/
theorem models_RCA0_iff_isTuringIdeal : M ⊨ RCA0 ↔ IsTuringIdeal M.sets :=
  ⟨fun hM => isTuringIdeal_sets_of_models_delta01CA (models_RCA0_iff.mp hM).2.2,
    fun hS => models_RCA0_iff.mpr
    ⟨models_basicAxioms_nat M, models_sigma0kInd_nat M 1, models_delta01CA_of_isTuringIdeal hS⟩⟩

/-- The `ω`-model `(ℕ, S)` satisfies `RCA₀` if and only if `S` is a Turing ideal
[S, Remark I.7.5; DM, 5.5.3]. -/
theorem omegaModel_models_RCA0_iff (S : Set (Set ℕ)) (hS : S.Nonempty) :
    omegaModel S hS ⊨ RCA0 ↔ IsTuringIdeal S := by
  rw [models_RCA0_iff_isTuringIdeal, sets_omegaModel]

/-- The `ω`-model `(ℕ, REC)` of the computable sets satisfies `RCA₀` [S, II.1.8]. -/
theorem recModel_models_RCA0 : recModel ⊨ RCA0 :=
  (models_RCA0_iff_isTuringIdeal _).mpr (sets_recModel ▸ isTuringIdeal_REC)

/-- Every `ω`-model of `RCA₀` contains all computable sets, so `(ℕ, REC)` is the least
`ω`-model of `RCA₀` [S, II.1.8; DM, 5.5.3]. -/
theorem REC_subset_sets_of_models_RCA0 (hM : M ⊨ RCA0) : REC ⊆ M.sets :=
  ((models_RCA0_iff_isTuringIdeal M).mp hM).REC_subset

/-- `REC` is the least second-order part among all `ω`-models of `RCA₀`
[S, II.1.8, VIII.1.4; DM, 5.5.3]. -/
theorem isLeast_sets_models_RCA0 :
    IsLeast {S : Set (Set ℕ) | ∃ hS : S.Nonempty, omegaModel S hS ⊨ RCA0} REC :=
  ⟨⟨isTuringIdeal_REC.nonempty, recModel_def ▸ recModel_models_RCA0⟩,
    fun S ⟨hS, hM⟩ => sets_omegaModel S hS ▸ REC_subset_sets_of_models_RCA0 hM⟩

/-- Every `ω`-model of `Σ⁰₁` comprehension, in particular every `ω`-model of `ACA₀`, is a jump
ideal. -/
theorem isJumpIdeal_sets_of_models_sigma0kCA_one (hM : M ⊨ sigma0kCA 1) : IsJumpIdeal M.sets where
  toIsTuringIdeal :=
    isTuringIdeal_sets_of_models_delta01CA (models_delta0kCA_of_models_sigma0kCA hM)
  jump_mem := jump_mem_sets_of_models_sigma0kCA_one hM

/-- Every `ω`-model whose sets form a jump ideal satisfies arithmetical comprehension. -/
theorem models_arithCA_of_isJumpIdeal (hS : IsJumpIdeal M.sets) : M ⊨ arithCA :=
  models_arithCA_iff.mpr fun _ _ φ hφ => (M.satisfies_caInstance φ).mpr fun ρ σ => by
    obtain ⟨Y, hY, hred⟩ := hS.exists_mem_forall_turingReducible fun j => (σ j).coe_mem_sets
    obtain ⟨k, hk⟩ := hφ.exists_isSigma_realize hred
    have hX : IsSigma Y k (· ∈ {x | φ.Realize M (Fin.snoc ρ x) σ}) :=
      hk.preimage (Primrec.fin_snoc.comp (Primrec.const ρ) Primrec.id).computableIn
    exact ⟨⟨_, hS.mem_of_isSigma hY hX⟩, fun _ => Iff.rfl⟩

variable (M) in
/-- An `ω`-model satisfies arithmetical comprehension if and only if its sets form a jump ideal
[S, Remark I.3.4; DM, 5.6.3]. -/
theorem models_arithCA_iff_isJumpIdeal : M ⊨ arithCA ↔ IsJumpIdeal M.sets :=
  ⟨fun hM => isJumpIdeal_sets_of_models_sigma0kCA_one (hM.mono (sigma0kCA_subset_arithCA 1)),
    models_arithCA_of_isJumpIdeal⟩

variable (M) in
/-- For every `k ≥ 1`, an `ω`-model satisfies `arithCA` if and only if it satisfies `sigma0kCA k`
[S, III.1.3]. -/
theorem models_arithCA_iff_models_sigma0kCA {k : ℕ} (hk : 1 ≤ k) :
    M ⊨ arithCA ↔ M ⊨ sigma0kCA k :=
  ⟨fun h => h.mono (sigma0kCA_subset_arithCA k),
    fun h => models_arithCA_of_isJumpIdeal
      (isJumpIdeal_sets_of_models_sigma0kCA_one (h.mono (sigma0kCA_mono hk)))⟩

variable (M) in
/-- An `ω`-model satisfies `ACA₀` if and only if its sets form a jump ideal
[S, Remark I.3.4; DM, 5.6.3]. -/
theorem models_ACA0_iff_isJumpIdeal : M ⊨ ACA0 ↔ IsJumpIdeal M.sets :=
  ⟨fun hM => isJumpIdeal_sets_of_models_sigma0kCA_one
      ((models_ACA0_iff.mp hM).2.2.mono (sigma0kCA_subset_arithCA 1)),
    fun hS => models_ACA0_iff.mpr
    ⟨models_basicAxioms_nat M, models_setInd_nat M, models_arithCA_of_isJumpIdeal hS⟩⟩

/-- The `ω`-model `(ℕ, S)` satisfies `ACA₀` if and only if `S` is a jump ideal
[S, Remark I.3.4; DM, 5.6.3]. -/
theorem omegaModel_models_ACA0_iff (S : Set (Set ℕ)) (hS : S.Nonempty) :
    omegaModel S hS ⊨ ACA0 ↔ IsJumpIdeal S := by
  rw [models_ACA0_iff_isJumpIdeal, sets_omegaModel]

variable (M) in
/-- For every `k ≥ 1`, an `ω`-model satisfies `ACA₀` if and only if it satisfies `sigma0kCA k`
[S, III.1.3]. -/
theorem models_ACA0_iff_models_sigma0kCA {k : ℕ} (hk : 1 ≤ k) :
    M ⊨ ACA0 ↔ M ⊨ sigma0kCA k :=
  (models_ACA0_iff_isJumpIdeal M).trans
    ((models_arithCA_iff_isJumpIdeal M).symm.trans (models_arithCA_iff_models_sigma0kCA M hk))

/-- The `ω`-model `(ℕ, ARITH)` of the arithmetical sets satisfies `ACA₀` [S, VIII.1.11]. -/
theorem arithModel_models_ACA0 : arithModel ⊨ ACA0 :=
  (models_ACA0_iff_isJumpIdeal _).mpr (sets_arithModel ▸ isJumpIdeal_ARITH)

/-- Every `ω`-model of `ACA₀` contains all arithmetical sets, so `(ℕ, ARITH)` is the least
`ω`-model of `ACA₀` [S, VIII.1.11; DM, 5.6.4]. -/
theorem ARITH_subset_sets_of_models_ACA0 (hM : M ⊨ ACA0) : ARITH ⊆ M.sets :=
  ((models_ACA0_iff_isJumpIdeal M).mp hM).ARITH_subset

/-- `ARITH` is the least second-order part among all `ω`-models of `ACA₀`
[S, VIII.1.11; DM, 5.6.4]. -/
theorem isLeast_sets_models_ACA0 :
    IsLeast {S : Set (Set ℕ) | ∃ hS : S.Nonempty, omegaModel S hS ⊨ ACA0} ARITH :=
  ⟨⟨nonempty_ARITH, arithModel_def ▸ arithModel_models_ACA0⟩,
    fun S ⟨hS, hM⟩ => sets_omegaModel S hS ▸ ARITH_subset_sets_of_models_ACA0 hM⟩

/-- The `ω`-model `(ℕ, REC)` does not satisfy `ACA₀`. Together with `recModel_models_RCA0`,
this shows that `RCA₀` does not semantically entail `ACA₀`. -/
theorem not_recModel_models_ACA0 : ¬ recModel ⊨ ACA0 := fun h =>
  not_isJumpIdeal_REC (sets_recModel ▸ (models_ACA0_iff_isJumpIdeal _).mp h)

/-- `RCA₀` does not semantically entail `ACA₀`, witnessed by `recModel`
[S, VIII.1.11; DM, 5.6.4]. -/
theorem not_RCA0_entailsTheory_ACA0 : ¬ RCA0.EntailsTheory ACA0 :=
  fun h => not_recModel_models_ACA0 (Theory.entailsTheory_def.mp h ℕ recModel recModel_models_RCA0)

end OmegaModels

end TauCeti.SecondOrderArithmetic
