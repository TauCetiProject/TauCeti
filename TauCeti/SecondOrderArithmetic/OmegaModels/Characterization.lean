/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.OmegaModels.Axioms
public import TauCeti.SecondOrderArithmetic.OmegaModels.Definability
public import TauCeti.SecondOrderArithmetic.OmegaModels.JumpIdeal
public import TauCeti.SecondOrderArithmetic.Subsystems.Separation
public import TauCeti.SecondOrderArithmetic.Subsystems.WKL
import TauCeti.Computability.Primrec.List
import TauCeti.SecondOrderArithmetic.OmegaModels.CodedTree
import TauCeti.SecondOrderArithmetic.OmegaModels.PA

/-!
# `ω`-models of `RCA₀`, `Σ⁰₁` separation, `WKL₀`, and `ACA₀`

An `ω`-model `M : SecondOrder.Model ℕ` (with the standard arithmetic
`L2.instCompatibleArithNat`) is determined by its collection `M.sets` of subsets of `ℕ`. This
file characterizes the `ω`-models of `RCA₀`, `Π⁰₁` separation, `Σ⁰₁` separation, `WKL₀`, and
`ACA₀` by closure properties of that collection:

* `M ⊨ RCA₀` (equivalently `M ⊨ pi01Sep`) if and only if `M.sets` is a Turing ideal
  [S, Remark I.7.5; DM, 5.5.3];
* `M ⊨ sigma01Sep` (equivalently `M ⊨ RCA₀ ∪ sigma01Sep`) and `M ⊨ WKL₀` if and only if
  `M.sets` is a Scott set [DM, §§4.6.3, 5.6.2];
* `M ⊨ ACA₀` if and only if `M.sets` is a jump ideal [S, Remark I.3.4; DM, 5.6.3].

Since the computable sets `REC` form the least Turing ideal and the arithmetical sets `ARITH`
form the least jump ideal, `(ℕ, REC)` is the least `ω`-model of `RCA₀` and `(ℕ, ARITH)` is the
least `ω`-model of `ACA₀`. As `REC` is not a Scott set (and not a jump ideal), `(ℕ, REC)` fails
`sigma01Sep`, `WKL`, `WKL₀`, and `ACA₀`. Moreover, a Scott set consisting entirely of low sets
satisfies both `RCA₀ ∪ sigma01Sep` and `WKL₀` while failing `ACA₀`; together with
`WKL0_entailsTheory_RCA0` and `ACA0_entailsTheory_WKL0`, this establishes the strict semantic
separations `RCA₀ < WKL₀ < ACA₀` and `RCA₀ < RCA₀ ∪ sigma01Sep < ACA₀`.

The proofs combine the semantic characterizations of the comprehension and separation schemes with
the definability bridge between `L₂`-formulas and the relativized arithmetical hierarchy: a
`Δ⁰₁` (respectively `Σ⁰₁` or arithmetical) formula with set parameters in `M.sets` defines a set
that is `Δ⁰₁` (respectively `Σ⁰₁` or `Σ⁰ₖ` for some `k`) relative to a common Turing upper bound
of the parameters, and conversely `Δ⁰₁` comprehension yields downward closure under Turing
reducibility, `Σ⁰₁` separation yields separating sets for disjoint `Σ⁰₁` pairs (characterizing
Scott sets via `isScottSet_iff_forall_exists_separating`), `WKL₀` reduces to coded binary paths
(characterizing Scott sets via `isScottSet_iff_forall_exists_codedPath`), and `Σ⁰₁` comprehension
yields closure under the jump.

## Main results

* `TauCeti.SecondOrderArithmetic.join_mem_sets_of_models_sigma0kCA_zero`: every `ω`-model of
  `Σ⁰₀` comprehension is closed under the parity join.
* `TauCeti.SecondOrderArithmetic.isTuringIdeal_sets_of_models_delta01CA`,
  `TauCeti.SecondOrderArithmetic.models_delta01CA_of_isTuringIdeal`, and
  `TauCeti.SecondOrderArithmetic.models_delta01CA_iff_isTuringIdeal`: an `ω`-model satisfies
  `Δ⁰₁` comprehension if and only if its sets form a Turing ideal.
* `TauCeti.SecondOrderArithmetic.models_pi01Sep_iff_isTuringIdeal` and
  `TauCeti.SecondOrderArithmetic.omegaModel_models_pi01Sep_iff`: the `ω`-models of `Π⁰₁`
  separation are exactly the Turing ideals.
* `TauCeti.SecondOrderArithmetic.isScottSet_sets_of_models_sigma01Sep`,
  `TauCeti.SecondOrderArithmetic.models_sigma01Sep_of_isScottSet`,
  `TauCeti.SecondOrderArithmetic.models_sigma01Sep_iff_isScottSet`,
  `TauCeti.SecondOrderArithmetic.omegaModel_models_sigma01Sep_iff`,
  `TauCeti.SecondOrderArithmetic.models_RCA0_union_sigma01Sep_iff_isScottSet`, and
  `TauCeti.SecondOrderArithmetic.omegaModel_models_RCA0_union_sigma01Sep_iff`: the `ω`-models of
  `Σ⁰₁` separation (and of `RCA₀ ∪ sigma01Sep`) are exactly the Scott sets.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff_isScottSet` and
  `TauCeti.SecondOrderArithmetic.omegaModel_models_WKL0_iff`: the `ω`-models of `WKL₀` are
  exactly the Scott sets.
* `TauCeti.SecondOrderArithmetic.isJumpIdeal_sets_of_models_sigma0kCA_one`,
  `TauCeti.SecondOrderArithmetic.models_arithCA_of_isJumpIdeal`, and
  `TauCeti.SecondOrderArithmetic.models_arithCA_iff_isJumpIdeal`: every `ω`-model of `Σ⁰₁`
  comprehension is a jump ideal and every jump ideal satisfies arithmetical comprehension
  (for the equivalence of `arithCA` with `sigma0kCA k` for `k ≥ 1` in models satisfying
  `basicAxioms` and `setInd`, see `TauCeti.SecondOrderArithmetic.models_arithCA_iff_sigma0kCA`
  in `Subsystems.ACA0`).
* `TauCeti.SecondOrderArithmetic.models_RCA0_iff_isTuringIdeal` and
  `TauCeti.SecondOrderArithmetic.omegaModel_models_RCA0_iff`: the `ω`-models of `RCA₀` are
  exactly the Turing ideals.
* `TauCeti.SecondOrderArithmetic.recModel_models_RCA0`,
  `TauCeti.SecondOrderArithmetic.REC_subset_sets_of_models_RCA0`, and
  `TauCeti.SecondOrderArithmetic.isLeast_sets_models_RCA0`: `(ℕ, REC)` is the least
  `ω`-model of `RCA₀`.
* `TauCeti.SecondOrderArithmetic.models_ACA0_iff_isJumpIdeal` and
  `TauCeti.SecondOrderArithmetic.omegaModel_models_ACA0_iff`: the `ω`-models of `ACA₀` are
  exactly the jump ideals (for the equivalence of `ACA₀` with `sigma0kCA k` for `k ≥ 1` in
  models satisfying `basicAxioms` and `setInd`, see
  `TauCeti.SecondOrderArithmetic.models_ACA0_iff_sigma0kCA` in `Subsystems.ACA0`).
* `TauCeti.SecondOrderArithmetic.arithModel_models_ACA0`,
  `TauCeti.SecondOrderArithmetic.ARITH_subset_sets_of_models_ACA0`, and
  `TauCeti.SecondOrderArithmetic.isLeast_sets_models_ACA0`: `(ℕ, ARITH)` is the least
  `ω`-model of `ACA₀`.
* `TauCeti.SecondOrderArithmetic.not_recModel_models_sigma01Sep`,
  `TauCeti.SecondOrderArithmetic.not_RCA0_entailsTheory_sigma01Sep`,
  `TauCeti.SecondOrderArithmetic.not_recModel_models_WKL0`,
  `TauCeti.SecondOrderArithmetic.not_recModel_models_WKL`,
  `TauCeti.SecondOrderArithmetic.not_RCA0_entails_WKL`,
  `TauCeti.SecondOrderArithmetic.not_RCA0_entailsTheory_WKL0`,
  `TauCeti.SecondOrderArithmetic.exists_low_omegaModel_models_RCA0_union_sigma01Sep_not_ACA0`,
  `TauCeti.SecondOrderArithmetic.not_RCA0_union_sigma01Sep_entailsTheory_ACA0`,
  `TauCeti.SecondOrderArithmetic.exists_low_omegaModel_models_WKL0_not_ACA0`,
  `TauCeti.SecondOrderArithmetic.not_WKL0_entailsTheory_ACA0`,
  `TauCeti.SecondOrderArithmetic.not_recModel_models_ACA0`, and
  `TauCeti.SecondOrderArithmetic.not_RCA0_entailsTheory_ACA0`: strict semantic separations
  between `RCA₀`, `RCA₀ ∪ sigma01Sep`, `WKL₀`, and `ACA₀`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.3, I.7, II.1, III.1, IV.4, VIII.1–2.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, §§4.6.3, 5.5–5.6.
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

variable (M) in
/-- An `ω`-model satisfies `Π⁰₁` separation if and only if its sets form a Turing ideal
[S, Exercise IV.4.8]. -/
theorem models_pi01Sep_iff_isTuringIdeal : M ⊨ pi01Sep ↔ IsTuringIdeal M.sets :=
  (models_pi01Sep_iff_models_delta01CA (models_basicAxioms_nat M)
    (models_sigma0kInd_nat M 0)).trans (models_delta01CA_iff_isTuringIdeal M)

/-- The `ω`-model `(ℕ, S)` satisfies `Π⁰₁` separation if and only if `S` is a Turing ideal
[S, Exercise IV.4.8]. -/
theorem omegaModel_models_pi01Sep_iff (S : Set (Set ℕ)) (hS : S.Nonempty) :
    omegaModel S hS ⊨ pi01Sep ↔ IsTuringIdeal S := by
  rw [models_pi01Sep_iff_isTuringIdeal, sets_omegaModel]

/-- Every `ω`-model of `Σ⁰₁` separation is a Scott set. -/
theorem isScottSet_sets_of_models_sigma01Sep (hM : M ⊨ sigma01Sep) : IsScottSet M.sets :=
  isScottSet_iff_forall_exists_separating.mpr
    ⟨isTuringIdeal_sets_of_models_delta01CA (models_delta01CA_of_models_sigma01Sep hM),
      fun X hX A B hA hB hAB => by
        let X' : CodedSet M := ⟨X, hX⟩
        obtain ⟨φ₀, hφ₀, hdef₀⟩ := (isSigma_one_iff_exists_sigma01_formula M X' A).mp hA
        obtain ⟨φ₁, hφ₁, hdef₁⟩ := (isSigma_one_iff_exists_sigma01_formula M X' B).mp hB
        have hdisj : ¬ ∃ x : ℕ, φ₀.Realize M (Fin.snoc ![] x) ![X'] ∧
            φ₁.Realize M (Fin.snoc ![] x) ![X'] := by
          rintro ⟨x, hx₀, hx₁⟩
          rw [Matrix.Fin.snoc_vecEmpty] at hx₀ hx₁
          exact Set.disjoint_left.mp hAB ((hdef₀ x).mpr hx₀) ((hdef₁ x).mpr hx₁)
        obtain ⟨Y, hY⟩ := (M.satisfies_sepInstance φ₀ φ₁).mp
          (models_sigma01Sep_iff.mp hM 0 1 φ₀ φ₁ hφ₀ hφ₁) ![] ![X'] hdisj
        refine ⟨(Y : Set ℕ), Y.coe_mem_sets, fun x hxA => ?_,
          Set.disjoint_left.mpr fun x hxY hxB => ?_⟩
        · exact (hY x).1 (by rw [Matrix.Fin.snoc_vecEmpty]; exact (hdef₀ x).mp hxA)
        · exact (hY x).2 (by rw [Matrix.Fin.snoc_vecEmpty]; exact (hdef₁ x).mp hxB) hxY⟩

/-- Every `ω`-model whose sets form a Scott set satisfies `Σ⁰₁` separation. -/
theorem models_sigma01Sep_of_isScottSet (hS : IsScottSet M.sets) : M ⊨ sigma01Sep :=
  models_sigma01Sep_iff.mpr fun _ _ φ₀ φ₁ hφ₀ hφ₁ => (M.satisfies_sepInstance φ₀ φ₁).mpr
    fun ρ σ hdisj => by
      obtain ⟨Y, hY, hred⟩ := hS.toIsTuringIdeal.exists_mem_forall_turingReducible
        fun j => (σ j).coe_mem_sets
      have hA : IsSigma Y 1 (· ∈ {x | φ₀.Realize M (Fin.snoc ρ x) σ}) :=
        hφ₀.isSigma_realize_snoc ρ hred
      have hB : IsSigma Y 1 (· ∈ {x | φ₁.Realize M (Fin.snoc ρ x) σ}) :=
        hφ₁.isSigma_realize_snoc ρ hred
      have hAB : Disjoint {x | φ₀.Realize M (Fin.snoc ρ x) σ}
          {x | φ₁.Realize M (Fin.snoc ρ x) σ} :=
        Set.disjoint_left.mpr fun x h₀ h₁ => hdisj ⟨x, h₀, h₁⟩
      obtain ⟨Z, hZ, hAZ, hZB⟩ :=
        (isScottSet_iff_forall_exists_separating.mp hS).2 Y hY _ _ hA hB hAB
      exact ⟨⟨Z, hZ⟩, fun x => ⟨fun h₀ => hAZ h₀, fun h₁ hxZ => Set.disjoint_left.mp hZB hxZ h₁⟩⟩

variable (M) in
/-- An `ω`-model satisfies `Σ⁰₁` separation if and only if its sets form a Scott set
[DM, §§4.6.3, 5.6.2]. -/
theorem models_sigma01Sep_iff_isScottSet : M ⊨ sigma01Sep ↔ IsScottSet M.sets :=
  ⟨isScottSet_sets_of_models_sigma01Sep, models_sigma01Sep_of_isScottSet⟩

/-- The `ω`-model `(ℕ, S)` satisfies `Σ⁰₁` separation if and only if `S` is a Scott set
[DM, §§4.6.3, 5.6.2]. -/
theorem omegaModel_models_sigma01Sep_iff (S : Set (Set ℕ)) (hS : S.Nonempty) :
    omegaModel S hS ⊨ sigma01Sep ↔ IsScottSet S := by
  rw [models_sigma01Sep_iff_isScottSet, sets_omegaModel]

variable (M) in
/-- An `ω`-model satisfies `RCA₀ ∪ sigma01Sep` if and only if its sets form a Scott set
[DM, §§4.6.3, 5.6.2]. -/
theorem models_RCA0_union_sigma01Sep_iff_isScottSet :
    M ⊨ RCA0 ∪ sigma01Sep ↔ IsScottSet M.sets := by
  rw [Theory.model_union_iff, models_RCA0_iff_isTuringIdeal, models_sigma01Sep_iff_isScottSet]
  exact ⟨fun h => h.2, fun h => ⟨h.toIsTuringIdeal, h⟩⟩

/-- The `ω`-model `(ℕ, S)` satisfies `RCA₀ ∪ sigma01Sep` if and only if `S` is a Scott set
[DM, §§4.6.3, 5.6.2]. -/
theorem omegaModel_models_RCA0_union_sigma01Sep_iff (S : Set (Set ℕ)) (hS : S.Nonempty) :
    omegaModel S hS ⊨ RCA0 ∪ sigma01Sep ↔ IsScottSet S := by
  rw [models_RCA0_union_sigma01Sep_iff_isScottSet, sets_omegaModel]

/-- The `ω`-model `(ℕ, REC)` does not satisfy `Σ⁰₁` separation, since `REC` is not a Scott set. -/
theorem not_recModel_models_sigma01Sep : ¬ recModel ⊨ sigma01Sep := fun h =>
  not_isScottSet_REC (sets_recModel ▸ (models_sigma01Sep_iff_isScottSet _).mp h)

/-- `RCA₀` does not semantically entail `Σ⁰₁` separation, witnessed by `recModel`. -/
theorem not_RCA0_entailsTheory_sigma01Sep : ¬ RCA0.EntailsTheory sigma01Sep :=
  fun h => not_recModel_models_sigma01Sep
    (Theory.entailsTheory_def.mp h ℕ recModel recModel_models_RCA0)

variable (M) in
/-- An `ω`-model satisfies `WKL₀` if and only if its sets form a Scott set
[DM, §§4.6.3, 5.6.2]. -/
theorem models_WKL0_iff_isScottSet : M ⊨ WKL0 ↔ IsScottSet M.sets := by
  rw [models_WKL0_iff, models_RCA0_iff_isTuringIdeal, Model.modelsWKL_def,
    isScottSet_iff_forall_exists_codedPath]

/-- The `ω`-model `(ℕ, S)` satisfies `WKL₀` if and only if `S` is a Scott set
[DM, §§4.6.3, 5.6.2]. -/
theorem omegaModel_models_WKL0_iff (S : Set (Set ℕ)) (hS : S.Nonempty) :
    omegaModel S hS ⊨ WKL0 ↔ IsScottSet S := by
  rw [models_WKL0_iff_isScottSet, sets_omegaModel]

/-- The `ω`-model `(ℕ, REC)` does not satisfy `WKL₀`, since `REC` is not a Scott set
[S, I.10.2; DM, 5.6.14(2)]. -/
theorem not_recModel_models_WKL0 : ¬ recModel ⊨ WKL0 := fun h =>
  not_isScottSet_REC (sets_recModel ▸ (models_WKL0_iff_isScottSet _).mp h)

/-- The `ω`-model `(ℕ, REC)` does not satisfy weak König's lemma `WKL`
[S, I.10.2; DM, 5.6.14(2)]. -/
theorem not_recModel_models_WKL : ¬ recModel ⊨ WKL := fun h =>
  not_recModel_models_WKL0 <|
    models_WKL0_iff.mpr ⟨recModel_models_RCA0,
      (Model.satisfies_WKL (models_basicAxioms_nat _) (models_sigma0kInd_nat _ 0)).mp h⟩

/-- `RCA₀` does not semantically entail `WKL`, witnessed by `recModel`
[S, I.10.2; DM, 5.6.14(2)]. -/
theorem not_RCA0_entails_WKL : ¬ RCA0.Entails WKL := fun h =>
  not_recModel_models_WKL (Theory.entails_def.mp h ℕ recModel recModel_models_RCA0)

/-- `RCA₀` does not semantically entail `WKL₀`, witnessed by `recModel`
[S, I.10.2; DM, 5.6.14(2)]. -/
theorem not_RCA0_entailsTheory_WKL0 : ¬ RCA0.EntailsTheory WKL0 := fun h =>
  not_recModel_models_WKL0 (Theory.entailsTheory_def.mp h ℕ recModel recModel_models_RCA0)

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

/-- There exists an `ω`-model consisting entirely of low sets that satisfies `RCA₀ ∪ sigma01Sep`
and fails `ACA₀` [S, VIII.2.18; DM, 5.6.14(3)]. -/
theorem exists_low_omegaModel_models_RCA0_union_sigma01Sep_not_ACA0 :
    ∃ M : SecondOrder.Model ℕ, M ⊨ RCA0 ∪ sigma01Sep ∧ ¬ M ⊨ ACA0 ∧ ∀ X ∈ M.sets, X.Low := by
  obtain ⟨S, hS, hlow⟩ := exists_low_scottSet
  refine ⟨omegaModel S hS.toIsTuringIdeal.nonempty,
    (omegaModel_models_RCA0_union_sigma01Sep_iff S hS.toIsTuringIdeal.nonempty).mpr hS,
    fun hACA => ?_, by simpa using hlow⟩
  have hJ : IsJumpIdeal S := (omegaModel_models_ACA0_iff S hS.toIsTuringIdeal.nonempty).mp hACA
  exact Set.not_low_jump ∅ (hlow _ (hJ.jump_mem hJ.empty_mem))

/-- `RCA₀ ∪ sigma01Sep` does not semantically entail `ACA₀`, witnessed by a low Scott set
[S, VIII.2.18; DM, 5.6.14(3)]. -/
theorem not_RCA0_union_sigma01Sep_entailsTheory_ACA0 :
    ¬ (RCA0 ∪ sigma01Sep).EntailsTheory ACA0 := by
  intro h
  obtain ⟨M, hM, hnot, _⟩ := exists_low_omegaModel_models_RCA0_union_sigma01Sep_not_ACA0
  exact hnot (Theory.entailsTheory_def.mp h ℕ M hM)

/-- There exists an `ω`-model consisting entirely of low sets that satisfies `WKL₀` and fails
`ACA₀` [S, I.10.2, VIII.2.18; DM, 5.6.14(3)]. -/
theorem exists_low_omegaModel_models_WKL0_not_ACA0 :
    ∃ M : SecondOrder.Model ℕ, M ⊨ WKL0 ∧ ¬ M ⊨ ACA0 ∧ ∀ X ∈ M.sets, X.Low :=
  let ⟨M, hM, hnot, hlow⟩ := exists_low_omegaModel_models_RCA0_union_sigma01Sep_not_ACA0
  ⟨M, (models_WKL0_iff_isScottSet M).mpr ((models_RCA0_union_sigma01Sep_iff_isScottSet M).mp hM),
    hnot, hlow⟩

/-- `WKL₀` does not semantically entail `ACA₀`, witnessed by a low Scott set
[S, I.10.2, VIII.2.18; DM, 5.6.14(3)]. -/
theorem not_WKL0_entailsTheory_ACA0 : ¬ WKL0.EntailsTheory ACA0 := by
  intro h
  obtain ⟨M, hM, hnot, -⟩ := exists_low_omegaModel_models_WKL0_not_ACA0
  exact hnot (Theory.entailsTheory_def.mp h ℕ M hM)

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
