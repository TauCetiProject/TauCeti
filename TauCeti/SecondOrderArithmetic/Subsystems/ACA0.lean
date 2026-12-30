/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Total
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# Internal normal forms for `ACA₀`

Over any second-order model `M` satisfying `basicAxioms`, `setInd`, and `Σ⁰₀` comprehension
(in particular, over every model of `RCA₀`), this file proves that the following are pairwise
equivalent [S, III.1.3; DM, Thms. 5.6.2, 5.7.2]:

1. `M ⊨ ACA0` (arithmetical comprehension);
2. `M ⊨ sigma0kCA 1` (and more generally `M ⊨ sigma0kCA k` for every `k ≥ 1`, requiring only
   `basicAxioms` and `setInd`);
3. every coded total function `f : CodedSet M` (`f.IsNatSeq`) has a coded range in `M`;
4. every injective coded total function `f : CodedSet M` has a coded range in `M`.

The proofs directly reuse the quantifier-contraction and truncation combinators
`BoundedFormula.contractExN`, `BoundedFormula.contractPair`, and `BoundedFormula.boundExN`,
together with `exists_compl_codedSet` (`Subsystems.Basic`), `L2.exists_codedSet_pair_rel`,
`L2.exists_fst_proj_of_models_sigma0kCA_one`, and `L2.exists_snd_proj_of_models_sigma0kCA_one`
(`Coding.Pairing`), and the doubling/parity lemmas (`Subsystems.Arithmetic`).

## Main results

* `TauCeti.SecondOrderArithmetic.models_arithCA_of_models_sigma0kCA_one`,
  `TauCeti.SecondOrderArithmetic.models_arithCA_iff_sigma0kCA`,
  `TauCeti.SecondOrderArithmetic.models_ACA0_iff_sigma0kCA`, and
  `TauCeti.SecondOrderArithmetic.models_ACA0_iff_sigma01CA`: equivalence of `ACA₀`, `arithCA`, and
  `sigma0kCA k` for `k ≥ 1` over `basicAxioms` and `setInd`.
* `TauCeti.SecondOrderArithmetic.models_sigma0kCA_one_of_injective_range`: ranges of injective
  coded total functions yield `Σ⁰₁` comprehension over `basicAxioms`, `setInd`, and `Σ⁰₀`
  comprehension.
* `TauCeti.SecondOrderArithmetic.models_ACA0_iff_forall_exists_range` and
  `TauCeti.SecondOrderArithmetic.models_ACA0_iff_range`: equivalence of `ACA₀` with the existence
  of ranges of all (respectively all injective) coded total functions.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §III.1.3.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, §§5.6.2, 5.7.2.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open FirstOrder.Language (Term)
open scoped FirstOrder TauCeti.SecondOrder

/-! ### `ACA₀` and `Σ⁰₁` comprehension -/

section Sigma01CA

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Inductive step: `Π⁰ₖ` comprehension plus `Σ⁰₁` comprehension implies `Σ⁰_{k+1}`
comprehension over `basicAxioms` and `Σ⁰₀` induction. -/
private theorem satisfies_caInstance_sigma_succ (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA1 : M ⊨ sigma0kCA 1) {k : ℕ}
    (ihPi : ∀ (n s : ℕ) (ψ : BareFormula L2 (n + 1) s), ψ.IsPi0 k → M ⊨ caInstance ψ) :
    ∀ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 (k + 1) → M ⊨ caInstance φ := by
  intro n s φ hφ
  let χ : BareFormula L2 (n + 2) s := BoundedFormula.contractExN k φ
  have hχ : χ.IsPi0 k := hφ.contractExN
  refine (M.satisfies_caInstance φ).mpr fun ρ σ => ?_
  have hdec := (M.satisfies_caInstance (BoundedFormula.contractPair k χ)).mp
    (ihPi n s (BoundedFormula.contractPair k χ) hχ.contractPair) ρ σ
  obtain ⟨Y, hY⟩ := hdec
  obtain ⟨X, hX⟩ := L2.exists_fst_proj_of_models_sigma0kCA_one hCA1 Y
  refine ⟨X, fun x => ?_⟩
  rw [hX x]
  have hx := (BoundedFormula.realize_exN_contractExN hB hI k φ
    (v := Empty.elim) (xs := Fin.snoc ρ x) (V := Empty.elim) (Xs := σ)).symm.trans
    BoundedFormula.realize_exN
  refine Iff.trans ?_ hx.symm
  refine exists_congr fun y => ?_
  rw [hY (L2.pair x y), BareFormula.Realize, BoundedFormula.realize_contractPair hB hI]
  refine ⟨?_, fun h => ⟨x, y, rfl, h⟩⟩
  rintro ⟨a, b, hab, h⟩
  obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hab
  exact h

/-- `Σ⁰₁` comprehension yields comprehension for every formula in `IsArithLevel b k`, over
`basicAxioms` and `Σ⁰₀` induction. -/
private theorem satisfies_caInstance_of_isArithLevel (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA1 : M ⊨ sigma0kCA 1) :
    ∀ (k : ℕ) (b : Bool) (n s : ℕ) (φ : BareFormula L2 (n + 1) s),
      φ.IsArithLevel b k → M ⊨ caInstance φ
  | 0, _, n, s, φ, hφ =>
    models_sigma0kCA_iff.mp (hCA1.mono (sigma0kCA_mono zero_le_one)) n s φ
      (.sigma00 (BoundedFormula.isArithLevel_zero_iff.mp hφ))
  | k + 1, true, n, s, φ, hφ =>
    satisfies_caInstance_sigma_succ hB hI hCA1
      (satisfies_caInstance_of_isArithLevel hB hI hCA1 k false) n s φ hφ
  | k + 1, false, n, s, φ, hφ => by
    have hCA0 : M ⊨ sigma0kCA 0 := hCA1.mono (sigma0kCA_mono zero_le_one)
    have hnot : φ.pushNot.IsSigma0 (k + 1) := by simpa using hφ.pushNot
    have hZall := (M.satisfies_caInstance φ.pushNot).mp
      (satisfies_caInstance_sigma_succ hB hI hCA1
        (satisfies_caInstance_of_isArithLevel hB hI hCA1 k false) n s φ.pushNot hnot)
    refine (M.satisfies_caInstance φ).mpr fun ρ σ => ?_
    obtain ⟨Z, hZ⟩ := hZall ρ σ
    obtain ⟨X, hX⟩ := exists_compl_codedSet hCA0 Z
    exact ⟨X, fun x => by
      rw [hX x, hZ x]
      simpa only [BareFormula.Realize, BoundedFormula.realize_pushNot] using not_not⟩

/-- Over `basicAxioms` and `setInd`, `Σ⁰₁` comprehension implies full arithmetical
comprehension [S, III.1.3; DM, Thm. 5.6.2]. -/
theorem models_arithCA_of_models_sigma0kCA_one (hB : M ⊨ basicAxioms) (hInd : M ⊨ setInd)
    (hCA1 : M ⊨ sigma0kCA 1) : M ⊨ arithCA := by
  have hI : M ⊨ sigma0kInd 0 :=
    models_sigma0kInd_of_models_sigma0kCA hInd (hCA1.mono (sigma0kCA_mono zero_le_one))
  exact models_arithCA_iff.mpr fun n s φ hφ => (M.satisfies_caInstance φ).mpr fun ρ σ => by
    obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ.toPrenex).mp
      (satisfies_caInstance_of_isArithLevel hB hI hCA1 φ.prenexLevel true n s φ.toPrenex
        hφ.isSigma0_toPrenex) ρ σ
    exact ⟨X, fun x => (hX x).trans (BoundedFormula.realize_toPrenex φ)⟩

/-- Over `basicAxioms` and `setInd`, arithmetical comprehension is equivalent to
`sigma0kCA k` for every `k ≥ 1` [S, III.1.3]. -/
theorem models_arithCA_iff_sigma0kCA (hB : M ⊨ basicAxioms) (hInd : M ⊨ setInd)
    {k : ℕ} (hk : 1 ≤ k) : M ⊨ arithCA ↔ M ⊨ sigma0kCA k :=
  ⟨fun h => h.mono (sigma0kCA_subset_arithCA k),
    fun h => models_arithCA_of_models_sigma0kCA_one hB hInd (h.mono (sigma0kCA_mono hk))⟩

/-- Over `basicAxioms` and `setInd`, `ACA₀` is equivalent to `sigma0kCA k` for every
`k ≥ 1` [S, III.1.3]. -/
theorem models_ACA0_iff_sigma0kCA (hB : M ⊨ basicAxioms) (hInd : M ⊨ setInd)
    {k : ℕ} (hk : 1 ≤ k) : M ⊨ ACA0 ↔ M ⊨ sigma0kCA k := by
  rw [models_ACA0_iff, models_arithCA_iff_sigma0kCA hB hInd hk]
  exact ⟨fun h => h.2.2, fun h => ⟨hB, hInd, h⟩⟩

/-- Over `basicAxioms` and `setInd` (in particular, over `RCA₀`), `ACA₀` is equivalent to
`Σ⁰₁` comprehension [S, III.1.3; DM, Thm. 5.6.2]. -/
theorem models_ACA0_iff_sigma01CA (hB : M ⊨ basicAxioms) (hInd : M ⊨ setInd) :
    M ⊨ ACA0 ↔ M ⊨ sigma0kCA 1 :=
  models_ACA0_iff_sigma0kCA hB hInd le_rfl

end Sigma01CA

/-! ### Ranges of coded functions and injective coded functions -/

section Range

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Formula on context `(ρ, u, x)` stating that `u = L2.pair x y` where `y` is the least
witness to `χ(ρ, x, y)`. Preserves `Σ⁰₀` (`isSigma00_leastWitnessFormula`). -/
private def leastWitnessFormula {n s : ℕ} (χ : BareFormula L2 (n + 2) s) :
    BareFormula L2 (n + 2) s :=
  let χy : BareFormula L2 (n + 3) s := χ.insertN (Fin.last n).castSucc.castSucc
  let χy' : BareFormula L2 (n + 4) s := χy.insertN (Fin.last (n + 2)).castSucc
  L2.exLtN (&(Fin.last n).castSucc + 1)
    (((&(Fin.last n).castSucc.castSucc : L2.Term (Empty ⊕ Fin (n + 3))) ='
        L2.pairTerm (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2)))) ⊓
      χy ⊓
      L2.allLtN (&(Fin.last (n + 2))) (∼χy'))

private theorem isSigma00_leastWitnessFormula {n s : ℕ} {χ : BareFormula L2 (n + 2) s}
    (hχ : χ.IsSigma00) : (leastWitnessFormula χ).IsSigma00 := by
  simp [leastWitnessFormula, hχ.insertN, hχ.insertN.insertN]

private theorem realize_leastWitnessFormula (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (χ : BareFormula L2 (n + 2) s) (ρ : Fin n → N) (u x : N) (σ : Fin s → CodedSet M) :
    (leastWitnessFormula χ).Realize M (Fin.snoc (Fin.snoc ρ u) x) σ ↔
      ∃ y : N, u = L2.pair x y ∧ χ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ ∧
        ∀ y' : N, L2.lt y' y → ¬ χ.Realize M (Fin.snoc (Fin.snoc ρ x) y') σ := by
  simp only [leastWitnessFormula, BareFormula.Realize, L2.realize_exLtN,
    BoundedFormula.realize_inf, BoundedFormula.realize_equal, L2.realize_pairTerm,
    L2.realize_allLtN, BoundedFormula.realize_not, BoundedFormula.realize_insertN,
    Fin.removeNth_castSucc_snoc, Fin.removeNth_last, Fin.init_snoc,
    L2.realize_add, L2.realize_one, Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, and_assoc]
  exact ⟨fun ⟨y, _, heq, hy, hmin⟩ => ⟨y, heq, hy, hmin⟩,
    fun ⟨y, heq, hy, hmin⟩ =>
      ⟨y, (L2.lt_add_one_iff hB).mpr (heq ▸ L2.right_le_pair hB hI x y), heq, hy, hmin⟩⟩

/-- Formula on context `(ρ, u, v)` defining the graph relation `injGraphRel χ` of the injective
function sending `u = L2.pair x y` (with `y` least for `χ(ρ, x, y)`) to `x + x`, and every other
`u` to `(u + u) + 1` [S, III.1.3]. Preserves `Σ⁰₀` (`isSigma00_injGraphFormula`). -/
private def injGraphFormula {n s : ℕ} (χ : BareFormula L2 (n + 2) s) :
    BareFormula L2 (n + 2) s :=
  let lw : BareFormula L2 (n + 3) s :=
    (leastWitnessFormula χ).insertN (Fin.last (n + 1)).castSucc
  let hit : BareFormula L2 (n + 2) s :=
    L2.exLtN ((&(Fin.last n).castSucc : L2.Term (Empty ⊕ Fin (n + 2))) + 1)
      (lw ⊓ ((&(Fin.last (n + 1)).castSucc : L2.Term (Empty ⊕ Fin (n + 3))) ='
        ((&(Fin.last (n + 2)) : L2.Term (Empty ⊕ Fin (n + 3))) + &(Fin.last (n + 2)))))
  let miss : BareFormula L2 (n + 2) s :=
    L2.allLtN ((&(Fin.last n).castSucc : L2.Term (Empty ⊕ Fin (n + 2))) + 1) (∼lw) ⊓
      ((&(Fin.last (n + 1)) : L2.Term (Empty ⊕ Fin (n + 2))) ='
        (((&(Fin.last n).castSucc : L2.Term (Empty ⊕ Fin (n + 2))) +
          &(Fin.last n).castSucc) + 1))
  hit ⊔ miss

private theorem isSigma00_injGraphFormula {n s : ℕ} {χ : BareFormula L2 (n + 2) s}
    (hχ : χ.IsSigma00) : (injGraphFormula χ).IsSigma00 := by
  simp [injGraphFormula, (isSigma00_leastWitnessFormula hχ).insertN]

/-- Semantic relation realized by `injGraphFormula χ`. -/
private def injGraphRel {n s : ℕ} (χ : BareFormula L2 (n + 2) s)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) (u v : N) : Prop :=
  let LW x := ∃ y : N, u = L2.pair x y ∧ χ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ ∧
    ∀ y' : N, L2.lt y' y → ¬ χ.Realize M (Fin.snoc (Fin.snoc ρ x) y') σ
  (∃ x : N, LW x ∧ v = L2.add x x) ∨ ((∀ x : N, ¬ LW x) ∧ v = L2.add (L2.add u u) L2.one)

private theorem realize_injGraphFormula (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (χ : BareFormula L2 (n + 2) s) (ρ : Fin n → N) (u v : N) (σ : Fin s → CodedSet M) :
    (injGraphFormula χ).Realize M (Fin.snoc (Fin.snoc ρ u) v) σ ↔ injGraphRel χ ρ σ u v := by
  simp only [injGraphFormula, injGraphRel, BareFormula.Realize, L2.realize_exLtN,
    L2.realize_allLtN, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, BoundedFormula.realize_equal,
    BoundedFormula.realize_insertN, Fin.removeNth_castSucc_snoc, Fin.removeNth_last,
    Fin.init_snoc, realize_leastWitnessFormula hB hI, L2.realize_add, L2.realize_one,
    Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro (⟨x, -, hx, hv⟩ | ⟨hn, hv⟩)
    · exact .inl ⟨x, hx, hv⟩
    · refine .inr ⟨fun x hx => ?_, hv⟩
      rcases hx with ⟨y, hy, hy', hmin⟩
      exact hn x ((L2.lt_add_one_iff hB).mpr (hy ▸ L2.left_le_pair hB hI x y)) ⟨y, hy, hy', hmin⟩
  · rintro (⟨x, hx, hv⟩ | ⟨hn, hv⟩)
    · rcases hx with ⟨y, hy, hy', hmin⟩
      exact .inl ⟨x, (L2.lt_add_one_iff hB).mpr (hy ▸ L2.left_le_pair hB hI x y),
        ⟨y, hy, hy', hmin⟩, hv⟩
    · exact .inr ⟨fun x _ => hn x, hv⟩

private theorem isNatSeq_of_injGraph (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (χ : BareFormula L2 (n + 2) s) (ρ : Fin n → N) (σ : Fin s → CodedSet M)
    (G : CodedSet M) (hG : ∀ u v : N, L2.pair u v ∈ G ↔ injGraphRel χ ρ σ u v)
    (hGpair : ∀ p ∈ G, ∃ u v : N, p = L2.pair u v) : G.IsNatSeq := by
  refine (CodedSet.isNatSeq_def G).mpr ⟨hGpair, fun u => ?_⟩
  by_cases hex : ∃ x y : N, u = L2.pair x y ∧ χ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ ∧
      ∀ y' : N, L2.lt y' y → ¬ χ.Realize M (Fin.snoc (Fin.snoc ρ x) y') σ
  · obtain ⟨x, y, hu, hy, hmin⟩ := hex
    refine ⟨L2.add x x, (hG u _).mpr (.inl ⟨x, ⟨y, hu, hy, hmin⟩, rfl⟩), fun v hv => ?_⟩
    rcases (hG u v).mp hv with ⟨x', ⟨y', hu', _, _⟩, rfl⟩ | ⟨hn, _⟩
    · obtain ⟨rfl, _⟩ := (L2.pair_inj hB hI).mp (hu'.symm.trans hu); rfl
    · exact absurd ⟨y, hu, hy, hmin⟩ (hn x)
  · refine ⟨L2.add (L2.add u u) L2.one,
      (hG u _).mpr (.inr ⟨fun x ⟨y, hy⟩ => hex ⟨x, y, hy⟩, rfl⟩), fun v hv => ?_⟩
    rcases (hG u v).mp hv with ⟨x, ⟨y, hy⟩, _⟩ | ⟨_, rfl⟩
    · exact absurd ⟨x, y, hy⟩ hex
    · rfl

private theorem injective_of_injGraph (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (χ : BareFormula L2 (n + 2) s) (ρ : Fin n → N) (σ : Fin s → CodedSet M)
    (G : CodedSet M) (hG : ∀ u v : N, L2.pair u v ∈ G ↔ injGraphRel χ ρ σ u v) :
    ∀ u₁ u₂ v : N, L2.pair u₁ v ∈ G → L2.pair u₂ v ∈ G → u₁ = u₂ := by
  intro u₁ u₂ v h₁ h₂
  rcases (hG u₁ v).mp h₁ with ⟨x₁, ⟨y₁, rfl, hy₁, hmin₁⟩, rfl⟩ | ⟨_, rfl⟩
  · rcases (hG u₂ _).mp h₂ with ⟨x₂, ⟨y₂, rfl, hy₂, hmin₂⟩, heq⟩ | ⟨_, heq⟩
    · obtain rfl := (L2.add_self_inj hB hI).mp heq
      rcases L2.lt_trichotomy hB hI y₁ y₂ with hlt | rfl | hgt
      · exact absurd hy₁ (hmin₂ y₁ hlt)
      · rfl
      · exact absurd hy₂ (hmin₁ y₂ hgt)
    · exact absurd heq (L2.add_self_ne_add_self_add_one hB hI x₁ u₂)
  · rcases (hG u₂ _).mp h₂ with ⟨x₂, _, heq⟩ | ⟨_, heq⟩
    · exact absurd heq.symm (L2.add_self_ne_add_self_add_one hB hI x₂ u₁)
    · exact (L2.add_self_add_one_inj hB hI).mp heq

private theorem exists_add_self_mem_injGraph_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (χ : BareFormula L2 (n + 2) s) (hχ : χ.IsSigma00)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M)
    (G : CodedSet M) (hG : ∀ u v : N, L2.pair u v ∈ G ↔ injGraphRel χ ρ σ u v) (x : N) :
    (∃ u : N, L2.pair u (L2.add x x) ∈ G) ↔
      ∃ y : N, χ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ := by
  constructor
  · rintro ⟨u, hu⟩
    rcases (hG u _).mp hu with ⟨x', ⟨y, _, hy, _⟩, heq⟩ | ⟨_, heq⟩
    · exact ⟨y, (L2.add_self_inj hB hI).mp heq ▸ hy⟩
    · exact absurd heq (L2.add_self_ne_add_self_add_one hB hI x u)
  · intro hex
    obtain ⟨y, hy, hmin⟩ := exists_least_of_models_sigma0kInd hB hI χ (.of_isSigma00 hχ)
      (Fin.snoc ρ x) σ (fun _ => Iff.rfl) hex
    exact ⟨L2.pair x y, (hG _ _).mpr (.inl ⟨x, ⟨y, rfl, hy, hmin⟩, rfl⟩)⟩

/-- Over `basicAxioms`, `setInd`, and `Σ⁰₀` comprehension, if every injective coded total
function has a coded range, then `Σ⁰₁` comprehension holds [S, III.1.3]. -/
theorem models_sigma0kCA_one_of_injective_range (hB : M ⊨ basicAxioms) (hInd : M ⊨ setInd)
    (hCA0 : M ⊨ sigma0kCA 0)
    (hrange : ∀ f : CodedSet M, f.IsNatSeq →
      (∀ i j k : N, L2.pair i k ∈ f → L2.pair j k ∈ f → i = j) →
      ∃ X : CodedSet M, ∀ n : N, n ∈ X ↔ ∃ m : N, L2.pair m n ∈ f) :
    M ⊨ sigma0kCA 1 := by
  have hI : M ⊨ sigma0kInd 0 := models_sigma0kInd_of_models_sigma0kCA hInd hCA0
  refine models_sigma0kCA_iff.mpr fun n s φ hφ => ?_
  let χ : BareFormula L2 (n + 2) s := φ.boundExN
  have hχ : χ.IsSigma00 := hφ.isSigma00_boundExN
  refine (M.satisfies_caInstance φ).mpr fun ρ σ => ?_
  obtain ⟨G, hG⟩ := L2.exists_codedSet_pair_rel hB hI hCA0
    (injGraphFormula χ) (isSigma00_injGraphFormula hχ) ρ σ
    (fun u v => realize_injGraphFormula hB hI χ ρ u v σ)
  have hGpair : ∀ p ∈ G, ∃ u v : N, p = L2.pair u v := fun p hp =>
    let ⟨u, v, heq, _⟩ := (hG p).mp hp; ⟨u, v, heq⟩
  have hGrel : ∀ u v : N, L2.pair u v ∈ G ↔ injGraphRel χ ρ σ u v := fun u v => by
    rw [hG]
    exact ⟨fun ⟨u', v', heq, hr⟩ => by
      obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp heq; exact hr,
      fun hr => ⟨u, v, rfl, hr⟩⟩
  obtain ⟨R, hR⟩ := hrange G (isNatSeq_of_injGraph hB hI χ ρ σ G hGrel hGpair)
    (injective_of_injGraph hB hI χ ρ σ G hGrel)
  let doubleMem : BareFormula L2 1 1 :=
    BoundedFormula.bdMem (&(Fin.last 0) + &(Fin.last 0)) 0
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance doubleMem).mp
    (models_sigma0kCA_iff.mp hCA0 0 1 doubleMem (.of_isSigma00 (by simp [doubleMem])))
    Fin.elim0 ![R]
  refine ⟨X, fun x => ?_⟩
  rw [show x ∈ X ↔ L2.add x x ∈ R by simpa [doubleMem, Fin.snoc_zero] using hX x,
    hR (L2.add x x), exists_add_self_mem_injGraph_iff hB hI χ hχ ρ σ G hGrel x]
  exact (BoundedFormula.realize_iff_exists_boundExN hB hI (φ := φ)
    (v := Empty.elim) (xs := Fin.snoc ρ x) (V := Empty.elim) (Xs := σ)).symm

/-- Over `basicAxioms`, `setInd`, and `Σ⁰₀` comprehension (in particular, over `RCA₀`),
`ACA₀` holds if and only if every coded total function `f : N → N` has a coded range
[S, III.1.3; DM, Thm. 5.7.2]. -/
theorem models_ACA0_iff_forall_exists_range (hB : M ⊨ basicAxioms) (hInd : M ⊨ setInd)
    (hCA0 : M ⊨ sigma0kCA 0) :
    M ⊨ ACA0 ↔
      ∀ f : CodedSet M, f.IsNatSeq →
        ∃ X : CodedSet M, ∀ n : N, n ∈ X ↔ ∃ m : N, L2.pair m n ∈ f := by
  rw [models_ACA0_iff_sigma01CA hB hInd]
  exact ⟨fun hCA1 f _ => L2.exists_snd_proj_of_models_sigma0kCA_one hCA1 f,
    fun hrange => models_sigma0kCA_one_of_injective_range hB hInd hCA0 fun f hf _ => hrange f hf⟩

/-- Over `basicAxioms`, `setInd`, and `Σ⁰₀` comprehension (in particular, over `RCA₀`),
`ACA₀` holds if and only if every injective coded total function `f : N → N` has a coded range
[S, III.1.3; DM, Thm. 5.7.2]. -/
theorem models_ACA0_iff_range (hB : M ⊨ basicAxioms) (hInd : M ⊨ setInd)
    (hCA0 : M ⊨ sigma0kCA 0) :
    M ⊨ ACA0 ↔
      ∀ f : CodedSet M, f.IsNatSeq →
        (∀ i j k : N, L2.pair i k ∈ f → L2.pair j k ∈ f → i = j) →
        ∃ X : CodedSet M, ∀ n : N, n ∈ X ↔ ∃ m : N, L2.pair m n ∈ f := by
  rw [models_ACA0_iff_sigma01CA hB hInd]
  exact ⟨fun hCA1 f _ _ => L2.exists_snd_proj_of_models_sigma0kCA_one hCA1 f,
    models_sigma0kCA_one_of_injective_range hB hInd hCA0⟩

end Range

end TauCeti.SecondOrderArithmetic
