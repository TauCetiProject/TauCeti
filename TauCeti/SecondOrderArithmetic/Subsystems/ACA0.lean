/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.NatSeq
import TauCeti.SecondOrderArithmetic.Syntax.Prenex
import TauCeti.ModelTheory.Semantics

/-!
# Internal normal forms for `ACA₀`

Over any second-order model `M` satisfying `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension
(in particular, over every model of `RCA₀`), this file proves that the following are pairwise
equivalent [S, III.1.3; DM, Thms. 5.6.2, 5.7.2]:

1. `M ⊨ ACA0` (arithmetical comprehension);
2. `M ⊨ sigma0kCA 1` (and more generally `M ⊨ sigma0kCA k` for every `k ≥ 1`, requiring only
   `basicAxioms` and `Σ⁰₀` induction);
3. every coded total function `f : CodedSet M` (`f.IsNatSeq`) has a coded range in `M`;
4. every injective coded total function `f : CodedSet M` has a coded range in `M`.

The key syntactic tool is quantifier contraction via the quadratic pairing `L2.pair`
(`exists_isPi0_exN_iff_of_isSigma0_succ` and `exists_isSigma00_exN_iff_of_isSigma0_one`), which
contracts any `Σ⁰_{k+1}` formula to `∃ⁿ χ` with `χ` in `Π⁰ₖ` over every model of `basicAxioms` and
`Σ⁰₀` induction. Because `L2.pair` is not surjective, `pairDecodeFormula` guards its universal
decoding clauses by an explicit bounded existence test for pair codes.

## Main results

* `TauCeti.SecondOrderArithmetic.exists_isPi0_exN_iff_of_isSigma0_succ` and
  `TauCeti.SecondOrderArithmetic.exists_isSigma00_exN_iff_of_isSigma0_one`: contraction of
  `Σ⁰_{k+1}` (respectively `Σ⁰₁`) formulas to a single existential quantifier over a `Π⁰ₖ`
  (respectively `Σ⁰₀`) matrix.
* `TauCeti.SecondOrderArithmetic.models_arithCA_iff_sigma0kCA`,
  `TauCeti.SecondOrderArithmetic.models_ACA0_iff_sigma0kCA`, and
  `TauCeti.SecondOrderArithmetic.models_ACA0_iff_sigma01CA`: equivalence of `ACA₀`, `arithCA`, and
  `sigma0kCA k` for `k ≥ 1`.
* `TauCeti.SecondOrderArithmetic.exists_range_of_models_sigma0kCA_one` and
  `TauCeti.SecondOrderArithmetic.models_sigma0kCA_one_of_injective_range`: `Σ⁰₁` comprehension
  yields the range of every coded set under pairing, and ranges of injective coded total functions
  yield `Σ⁰₁` comprehension.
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

universe u' v' w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open FirstOrder.Language (Term)
open scoped FirstOrder TauCeti.SecondOrder

/-! ### Quantifier contraction via quadratic pairing -/

section Contraction

variable {α : Type u'} {β : Type v'}

/-- Level-preserving bounded universal quantifier for `Π⁰ₖ`: uses `L2.allLtN` at level `0` and
`BoundedFormula.prenexAllLtN` at successor levels. -/
private def allLtNPi : (k : ℕ) → {n s : ℕ} → L2.Term (α ⊕ Fin n) →
    BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s
  | 0, _, _, t, ψ => L2.allLtN t ψ
  | k + 1, _, _, t, ψ => BoundedFormula.prenexAllLtN k t ψ

private theorem isPi0_allLtNPi {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {ψ : BoundedFormula L2 α β (n + 1) s} (hψ : ψ.IsPi0 k) :
    (allLtNPi k t ψ).IsPi0 k := by
  cases k with
  | zero => exact .sigma00 (.allLtN t (BoundedFormula.isArithLevel_zero_iff.mp hψ))
  | succ k => exact hψ.prenexAllLtN t

private theorem realize_allLtNPi {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (ψ : BoundedFormula L2 α β (n + 1) s) :
    (allLtNPi k t ψ).Realize M v xs V Xs ↔
      ∀ x : N, L2.lt x (t.realize (Sum.elim v xs)) → ψ.Realize M v (Fin.snoc xs x) V Xs := by
  cases k <;> simp [allLtNPi]

/-- Level-preserving implication into a `Π⁰ₖ` formula: uses `.imp` at level `0` and
`BoundedFormula.prenexImp false` at successor levels. -/
private def impPi : (k : ℕ) → {n s : ℕ} → BoundedFormula L2 α β n s →
    BoundedFormula L2 α β n s → BoundedFormula L2 α β n s
  | 0, _, _, φ, ψ => φ ⟹ ψ
  | k + 1, _, _, φ, ψ => BoundedFormula.prenexImp false (k + 1) φ ψ

private theorem isPi0_impPi {k n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsSigma00) (hψ : ψ.IsPi0 k) :
    (impPi k φ ψ).IsPi0 k := by
  cases k with
  | zero =>
    exact .sigma00 (hφ.imp (BoundedFormula.isArithLevel_zero_iff.mp hψ))
  | succ k =>
    exact (BoundedFormula.IsArithLevel.of_isSigma00 hφ).prenexImp hψ

private theorem realize_impPi {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ ψ : BoundedFormula L2 α β n s) :
    (impPi k φ ψ).Realize M v xs V Xs ↔ (φ.Realize M v xs V Xs → ψ.Realize M v xs V Xs) := by
  cases k <;> simp [impPi]

/-- `Π⁰ₖ` formula on context `(xs, u)` expressing `∃ a b, u = L2.pair a b ∧ ψ(xs, a, b)`.
Because `L2.pair` is not surjective, it pairs a bounded existence test for `(a, b)` with a
level-preserving bounded universal decoding clause. -/
private def pairDecodeFormula (k : ℕ) {n s : ℕ} (ψ : BoundedFormula L2 α β (n + 2) s) :
    BoundedFormula L2 α β (n + 1) s :=
  let eqPair : BoundedFormula L2 α β (n + 3) s :=
    (&(Fin.last n).castSucc.castSucc : L2.Term (α ⊕ Fin (n + 3))) ='
      L2.pairTerm (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2)))
  let isPair : BoundedFormula L2 α β (n + 1) s :=
    L2.exLtN (&(Fin.last n) + 1) (L2.exLtN (&(Fin.last n).castSucc + 1) eqPair)
  let ψShift : BoundedFormula L2 α β (n + 3) s :=
    ψ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
      (&(Fin.last (n + 1)).castSucc)) (&(Fin.last (n + 2))))
  let allPair : BoundedFormula L2 α β (n + 1) s :=
    allLtNPi k (&(Fin.last n) + 1)
      (allLtNPi k (&(Fin.last n).castSucc + 1) (impPi k eqPair ψShift))
  BoundedFormula.prenexInf false k isPair allPair

private theorem isPi0_pairDecodeFormula {k n s : ℕ} {ψ : BoundedFormula L2 α β (n + 2) s}
    (hψ : ψ.IsPi0 k) : (pairDecodeFormula k ψ).IsPi0 k := by
  dsimp only [pairDecodeFormula]
  exact (BoundedFormula.IsArithLevel.of_isSigma00 (by simp)).prenexInf
    (isPi0_allLtNPi _ (isPi0_allLtNPi _ (isPi0_impPi (by simp) (hψ.substBoundN _))))

private theorem realize_pairDecodeFormula {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (k : ℕ) {n s : ℕ}
    {v : α → N} {xs : Fin n → N} {u : N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (ψ : BoundedFormula L2 α β (n + 2) s) :
    (pairDecodeFormula k ψ).Realize M v (Fin.snoc xs u) V Xs ↔
      ∃ a b : N, u = L2.pair a b ∧ ψ.Realize M v (Fin.snoc (Fin.snoc xs a) b) V Xs := by
  simp only [pairDecodeFormula, BoundedFormula.realize_prenexInf, L2.realize_exLtN,
    realize_allLtNPi, realize_impPi, BoundedFormula.realize_substBoundN_snoc_snoc,
    BoundedFormula.realize_equal, L2.realize_pairTerm,
    L2.realize_add, L2.realize_one, Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨a, -, b, -, heq⟩, hall⟩
    have ha : L2.lt a (L2.add u L2.one) :=
      (L2.lt_add_one_iff hB).mpr (heq ▸ L2.left_le_pair hB hI a b)
    have hb : L2.lt b (L2.add u L2.one) :=
      (L2.lt_add_one_iff hB).mpr (heq ▸ L2.right_le_pair hB hI a b)
    exact ⟨a, b, heq, hall a ha b hb heq⟩
  · rintro ⟨a, b, rfl, hψ⟩
    refine ⟨⟨a, (L2.lt_add_one_iff hB).mpr (L2.left_le_pair hB hI a b),
      b, (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI a b), rfl⟩, ?_⟩
    intro a' _ b' _ heq'
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp heq'
    exact hψ

private theorem realize_exN_pairDecodeFormula {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (k : ℕ) {n s : ℕ}
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (ψ : BoundedFormula L2 α β (n + 2) s) :
    (∃ⁿ (pairDecodeFormula k ψ)).Realize M v xs V Xs ↔ (∃ⁿ (∃ⁿ ψ)).Realize M v xs V Xs := by
  simp only [BoundedFormula.realize_exN, realize_pairDecodeFormula hB hI]
  exact ⟨fun ⟨_, a, b, _, h⟩ => ⟨a, b, h⟩, fun ⟨a, b, h⟩ => ⟨L2.pair a b, a, b, rfl, h⟩⟩

/-- Auxiliary induction proving quantifier contraction for `IsArithLevel true (k + 1)`. -/
private theorem exists_isPi0_exN_aux {b : Bool} {m n s : ℕ}
    {φ : BoundedFormula L2 α β n s} (hφ : φ.IsArithLevel b m) :
    ∀ {k : ℕ}, b = true → m = k + 1 →
      ∃ χ : BoundedFormula L2 α β (n + 1) s, χ.IsPi0 k ∧
        ∀ {N : Type w} [L2.Structure N] {M : SecondOrder.Model N},
          M ⊨ basicAxioms → M ⊨ sigma0kInd 0 →
          ∀ (v : α → N) (xs : Fin n → N) (V : β → CodedSet M) (Xs : Fin s → CodedSet M),
            φ.Realize M v xs V Xs ↔ (∃ⁿ χ).Realize M v xs V Xs := by
  induction hφ with
  | sigma00 _ => intro _ _ hm; cases hm
  | @lift b k' n s φ h' ih =>
    intro k hb hm
    subst hb; cases hm
    refine ⟨φ.liftN, by simpa using h'.liftN, fun _ _ v xs V Xs => ?_⟩
    have := ‹SecondOrder.Model _›.nonempty_carrier
    simp
  | @exN k' n s φ _ ih =>
    intro k _ hm
    cases hm
    obtain ⟨χ, hχ, hiff⟩ := ih rfl rfl
    refine ⟨pairDecodeFormula k' χ, isPi0_pairDecodeFormula hχ, fun hB hI v xs V Xs => ?_⟩
    rw [realize_exN_pairDecodeFormula hB hI]
    simp only [BoundedFormula.realize_exN]
    refine exists_congr fun x => (hiff hB hI v (Fin.snoc xs x) V Xs).trans ?_
    exact BoundedFormula.realize_exN
  | allN _ _ => intro _ hb _; cases hb

/-- Every `Σ⁰_{k+1}` formula is equivalent, over every model of `basicAxioms` and `Σ⁰₀`
induction, to a single existential quantifier `∃ⁿ χ` over a `Π⁰ₖ` matrix `χ` [S, II.1.2]. -/
theorem exists_isPi0_exN_iff_of_isSigma0_succ {k n s : ℕ}
    {φ : BoundedFormula L2 α β n s} (hφ : φ.IsSigma0 (k + 1)) :
    ∃ χ : BoundedFormula L2 α β (n + 1) s, χ.IsPi0 k ∧
      ∀ {N : Type w} [L2.Structure N] {M : SecondOrder.Model N},
        M ⊨ basicAxioms → M ⊨ sigma0kInd 0 →
        ∀ (v : α → N) (xs : Fin n → N) (V : β → CodedSet M) (Xs : Fin s → CodedSet M),
          φ.Realize M v xs V Xs ↔ (∃ⁿ χ).Realize M v xs V Xs :=
  exists_isPi0_exN_aux hφ rfl rfl

/-- Every `Σ⁰₁` formula is equivalent, over every model of `basicAxioms` and `Σ⁰₀` induction,
to a single existential quantifier `∃ⁿ χ` over a `Σ⁰₀` matrix `χ`. -/
theorem exists_isSigma00_exN_iff_of_isSigma0_one {n s : ℕ}
    {φ : BoundedFormula L2 α β n s} (hφ : φ.IsSigma0 1) :
    ∃ χ : BoundedFormula L2 α β (n + 1) s, χ.IsSigma00 ∧
      ∀ {N : Type w} [L2.Structure N] {M : SecondOrder.Model N},
        M ⊨ basicAxioms → M ⊨ sigma0kInd 0 →
        ∀ (v : α → N) (xs : Fin n → N) (V : β → CodedSet M) (Xs : Fin s → CodedSet M),
          φ.Realize M v xs V Xs ↔ (∃ⁿ χ).Realize M v xs V Xs := by
  obtain ⟨χ, hχ, hiff⟩ := exists_isPi0_exN_iff_of_isSigma0_succ hφ
  exact ⟨χ, BoundedFormula.isArithLevel_zero_iff.mp hχ, hiff⟩

end Contraction

/-! ### `ACA₀` and `Σ⁰₁` comprehension -/

section Sigma01CA

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Complementing a coded set is available under `Σ⁰₀` comprehension. -/
private theorem exists_compl_of_models_sigma0kCA_zero (hCA0 : M ⊨ sigma0kCA 0) (Z : CodedSet M) :
    ∃ X : CodedSet M, ∀ x : N, x ∈ X ↔ x ∉ Z := by
  let φ : BareFormula L2 1 1 := ∼(BoundedFormula.bdMem (&(Fin.last 0)) 0)
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA0 0 1 φ hφ)
    Fin.elim0 ![Z]
  exact ⟨X, fun x => by
    simpa [φ, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_zero, Fin.snoc] using hX x⟩

/-- First-coordinate projection `{x | ∃ y, L2.pair x y ∈ Y}` exists under `Σ⁰₁` comprehension. -/
private theorem exists_fst_proj_of_models_sigma0kCA_one (hCA1 : M ⊨ sigma0kCA 1) (Y : CodedSet M) :
    ∃ X : CodedSet M, ∀ x : N, x ∈ X ↔ ∃ y : N, L2.pair x y ∈ Y := by
  let φ : BareFormula L2 1 1 :=
    ∃ⁿ (BoundedFormula.bdMem (L2.pairTerm (&(Fin.last 0).castSucc) (&(Fin.last 1))) 0)
  have hφ : φ.IsSigma0 1 := .exN (.of_isSigma00 (by simp))
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA1 0 1 φ hφ)
    Fin.elim0 ![Y]
  exact ⟨X, fun x => by
    simpa [φ, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_zero, Fin.snoc] using hX x⟩

/-- Inductive step: `Π⁰ₖ` comprehension plus `Σ⁰₁` comprehension implies `Σ⁰_{k+1}`
comprehension over `basicAxioms` and `Σ⁰₀` induction. -/
private theorem satisfies_caInstance_sigma_succ (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA1 : M ⊨ sigma0kCA 1) {k : ℕ}
    (ihPi : ∀ (n s : ℕ) (ψ : BareFormula L2 (n + 1) s), ψ.IsPi0 k → M ⊨ caInstance ψ) :
    ∀ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 (k + 1) → M ⊨ caInstance φ := by
  intro n s φ hφ
  obtain ⟨χ, hχ, hiff⟩ := exists_isPi0_exN_iff_of_isSigma0_succ hφ
  refine (M.satisfies_caInstance φ).mpr fun ρ σ => ?_
  have hdec := (M.satisfies_caInstance (pairDecodeFormula k χ)).mp
    (ihPi n s (pairDecodeFormula k χ) (isPi0_pairDecodeFormula hχ)) ρ σ
  obtain ⟨Y, hY⟩ := hdec
  obtain ⟨X, hX⟩ := exists_fst_proj_of_models_sigma0kCA_one hCA1 Y
  refine ⟨X, fun x => ?_⟩
  rw [hX x]
  have hx := (hiff hB hI Empty.elim (Fin.snoc ρ x) Empty.elim σ).trans BoundedFormula.realize_exN
  refine Iff.trans ?_ hx.symm
  refine exists_congr fun y => ?_
  rw [hY (L2.pair x y), BareFormula.Realize, realize_pairDecodeFormula hB hI]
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
    obtain ⟨X, hX⟩ := exists_compl_of_models_sigma0kCA_zero hCA0 Z
    exact ⟨X, fun x => by
      rw [hX x, hZ x]
      simpa only [BareFormula.Realize, BoundedFormula.realize_pushNot] using not_not⟩

/-- Over `basicAxioms` and `Σ⁰₀` induction, `Σ⁰₁` comprehension implies full arithmetical
comprehension [S, III.1.3; DM, Thm. 5.6.2]. -/
theorem models_arithCA_of_models_sigma0kCA_one (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA1 : M ⊨ sigma0kCA 1) : M ⊨ arithCA :=
  models_arithCA_iff.mpr fun n s φ hφ => (M.satisfies_caInstance φ).mpr fun ρ σ => by
    obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ.toPrenex).mp
      (satisfies_caInstance_of_isArithLevel hB hI hCA1 φ.prenexLevel true n s φ.toPrenex
        hφ.isSigma0_toPrenex) ρ σ
    exact ⟨X, fun x => (hX x).trans (BoundedFormula.realize_toPrenex φ)⟩

/-- Over `basicAxioms` and `Σ⁰₀` induction, arithmetical comprehension is equivalent to
`sigma0kCA k` for every `k ≥ 1` [S, III.1.3]. -/
theorem models_arithCA_iff_sigma0kCA (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k : ℕ} (hk : 1 ≤ k) : M ⊨ arithCA ↔ M ⊨ sigma0kCA k :=
  ⟨fun h => h.mono (sigma0kCA_subset_arithCA k),
    fun h => models_arithCA_of_models_sigma0kCA_one hB hI (h.mono (sigma0kCA_mono hk))⟩

/-- Over `basicAxioms` and `Σ⁰₀` induction, `ACA₀` is equivalent to `sigma0kCA k` for every
`k ≥ 1` [S, III.1.3]. -/
theorem models_ACA0_iff_sigma0kCA (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k : ℕ} (hk : 1 ≤ k) : M ⊨ ACA0 ↔ M ⊨ sigma0kCA k := by
  rw [models_ACA0_iff, models_arithCA_iff_sigma0kCA hB hI hk]
  exact ⟨fun h => h.2.2, fun h => ⟨hB, models_setInd_of_models_sigma0kInd hI, h⟩⟩

/-- Over `basicAxioms` and `Σ⁰₀` induction (in particular, over `RCA₀`), `ACA₀` is equivalent to
`Σ⁰₁` comprehension [S, III.1.3; DM, Thm. 5.6.2]. -/
theorem models_ACA0_iff_sigma01CA (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    M ⊨ ACA0 ↔ M ⊨ sigma0kCA 1 :=
  models_ACA0_iff_sigma0kCA hB hI le_rfl

end Sigma01CA

/-! ### Ranges of coded functions and injective coded functions -/

section Range

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- In any model of `Σ⁰₁` comprehension, every coded set `f` has a coded second-coordinate range
`{n | ∃ m, L2.pair m n ∈ f}`. -/
theorem exists_range_of_models_sigma0kCA_one (hCA1 : M ⊨ sigma0kCA 1) (f : CodedSet M) :
    ∃ X : CodedSet M, ∀ n : N, n ∈ X ↔ ∃ m : N, L2.pair m n ∈ f := by
  let φ : BareFormula L2 1 1 :=
    ∃ⁿ (BoundedFormula.bdMem (L2.pairTerm (&(Fin.last 1)) (&(Fin.last 0).castSucc)) 0)
  have hφ : φ.IsSigma0 1 := .exN (.of_isSigma00 (by simp))
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA1 0 1 φ hφ)
    Fin.elim0 ![f]
  exact ⟨X, fun n => by
    simpa [φ, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_zero, Fin.snoc] using hX n⟩

section Parity

variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

private theorem add_self_eq_two_mul (x : N) :
    L2.add x x = L2.mul (L2.add L2.one L2.one) x := by
  rw [L2.add_mul hB hI, L2.one_mul hB hI]

private theorem add_self_inj {x y : N} (h : L2.add x x = L2.add y y) : x = y := by
  rw [add_self_eq_two_mul hB hI x, add_self_eq_two_mul hB hI y] at h
  exact L2.mul_left_cancel₀ hB hI (L2.add_one_ne_zero hB L2.one) h

private theorem add_self_ne_add_self_add_one (x u : N) :
    L2.add x x ≠ L2.add (L2.add u u) L2.one := by
  intro h
  have htwo : L2.lt (L2.one : N) (L2.add L2.one L2.one) := L2.lt_add_one hB L2.one
  have hzero : L2.lt L2.zero (L2.add L2.one L2.one) :=
    L2.lt_trans hB hI (L2.zero_lt_one hB hI) htwo
  have hdiv : L2.add (L2.mul (L2.add L2.one L2.one) x) L2.zero =
      L2.add (L2.mul (L2.add L2.one L2.one) u) L2.one := by
    rw [L2.add_zero hB, ← add_self_eq_two_mul hB hI x, ← add_self_eq_two_mul hB hI u, h]
  have ⟨_, hrem⟩ := L2.eq_and_eq_of_mul_add_eq_mul_add hB hI hzero htwo hdiv
  exact L2.one_ne_zero hB hrem.symm

private theorem add_self_add_one_inj {u v : N}
    (h : L2.add (L2.add u u) L2.one = L2.add (L2.add v v) L2.one) : u = v :=
  add_self_inj hB hI (L2.add_one_injective hB h)

end Parity

/-- `Σ⁰₀` formula on context `(ρ, x, u)` stating that `u = L2.pair x y` where `y` is the least
witness to `χ(ρ, x, y)`. -/
private def leastWitnessFormula {n s : ℕ} (χ : BareFormula L2 (n + 2) s) :
    BareFormula L2 (n + 2) s :=
  let χy : BareFormula L2 (n + 3) s :=
    χ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
      (&(Fin.last n).castSucc.castSucc)) (&(Fin.last (n + 2))))
  let χy' : BareFormula L2 (n + 4) s :=
    χ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc.castSucc))
      (&(Fin.last n).castSucc.castSucc.castSucc)) (&(Fin.last (n + 3))))
  L2.exLtN (&(Fin.last (n + 1)) + 1)
    (((&(Fin.last (n + 1)).castSucc : L2.Term (Empty ⊕ Fin (n + 3))) ='
        L2.pairTerm (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 2)))) ⊓
      χy ⊓
      L2.allLtN (&(Fin.last (n + 2))) (∼χy'))

private theorem isSigma00_leastWitnessFormula {n s : ℕ} {χ : BareFormula L2 (n + 2) s}
    (hχ : χ.IsSigma00) : (leastWitnessFormula χ).IsSigma00 := by
  simp [leastWitnessFormula, hχ.substBoundN]

private theorem realize_leastWitnessFormula (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (χ : BareFormula L2 (n + 2) s) (ρ : Fin n → N) (x u : N) (σ : Fin s → CodedSet M) :
    (leastWitnessFormula χ).Realize M (Fin.snoc (Fin.snoc ρ x) u) σ ↔
      ∃ y : N, u = L2.pair x y ∧ χ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ ∧
        ∀ y' : N, L2.lt y' y → ¬ χ.Realize M (Fin.snoc (Fin.snoc ρ x) y') σ := by
  simp only [leastWitnessFormula, BareFormula.Realize, L2.realize_exLtN,
    BoundedFormula.realize_inf, BoundedFormula.realize_equal, L2.realize_pairTerm,
    L2.realize_allLtN, BoundedFormula.realize_not, BoundedFormula.realize_substBoundN_snoc_snoc,
    L2.realize_add, L2.realize_one, Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, and_assoc]
  exact ⟨fun ⟨y, _, heq, hy, hmin⟩ => ⟨y, heq, hy, hmin⟩,
    fun ⟨y, heq, hy, hmin⟩ =>
      ⟨y, (L2.lt_add_one_iff hB).mpr (heq ▸ L2.right_le_pair hB hI x y), heq, hy, hmin⟩⟩

/-- `Σ⁰₀` formula on context `(ρ, p)` defining the graph of the injective function `f` sending
`u = L2.pair x y` (with `y` least for `χ(ρ, x, y)`) to `x + x`, and every other `u` to
`(u + u) + 1` [S, III.1.3]. -/
private def injGraphFormula {n s : ℕ} (χ : BareFormula L2 (n + 2) s) :
    BareFormula L2 (n + 1) s :=
  let lw : BareFormula L2 (n + 4) s :=
    (leastWitnessFormula χ).substBoundN
      (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc.castSucc))
        (&(Fin.last (n + 3)))) (&(Fin.last (n + 1)).castSucc.castSucc))
  let hit : BareFormula L2 (n + 3) s :=
    L2.exLtN ((&(Fin.last (n + 1)).castSucc : L2.Term (Empty ⊕ Fin (n + 3))) + 1)
      (lw ⊓ ((&(Fin.last (n + 2)).castSucc : L2.Term (Empty ⊕ Fin (n + 4))) ='
        ((&(Fin.last (n + 3)) : L2.Term (Empty ⊕ Fin (n + 4))) + &(Fin.last (n + 3)))))
  let miss : BareFormula L2 (n + 3) s :=
    L2.allLtN ((&(Fin.last (n + 1)).castSucc : L2.Term (Empty ⊕ Fin (n + 3))) + 1) (∼lw) ⊓
      ((&(Fin.last (n + 2)) : L2.Term (Empty ⊕ Fin (n + 3))) ='
        (((&(Fin.last (n + 1)).castSucc : L2.Term (Empty ⊕ Fin (n + 3))) +
          &(Fin.last (n + 1)).castSucc) + 1))
  L2.exLtN (&(Fin.last n) + 1)
    (L2.exLtN (&(Fin.last n).castSucc + 1)
      (((&(Fin.last n).castSucc.castSucc : L2.Term (Empty ⊕ Fin (n + 3))) ='
          L2.pairTerm (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2)))) ⊓
        (hit ⊔ miss)))

private theorem isSigma00_injGraphFormula {n s : ℕ} {χ : BareFormula L2 (n + 2) s}
    (hχ : χ.IsSigma00) : (injGraphFormula χ).IsSigma00 := by
  simp [injGraphFormula, (isSigma00_leastWitnessFormula hχ).substBoundN]

/-- Semantic relation realized by `injGraphFormula χ`. -/
private def injGraphRel {n s : ℕ} (χ : BareFormula L2 (n + 2) s)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) (u v : N) : Prop :=
  let LW x := ∃ y : N, u = L2.pair x y ∧ χ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ ∧
    ∀ y' : N, L2.lt y' y → ¬ χ.Realize M (Fin.snoc (Fin.snoc ρ x) y') σ
  (∃ x : N, LW x ∧ v = L2.add x x) ∨ ((∀ x : N, ¬ LW x) ∧ v = L2.add (L2.add u u) L2.one)

private theorem realize_injGraphFormula (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (χ : BareFormula L2 (n + 2) s) (ρ : Fin n → N) (p : N) (σ : Fin s → CodedSet M) :
    (injGraphFormula χ).Realize M (Fin.snoc ρ p) σ ↔
      ∃ u v : N, p = L2.pair u v ∧ injGraphRel χ ρ σ u v := by
  simp only [injGraphFormula, injGraphRel, BareFormula.Realize, L2.realize_exLtN,
    L2.realize_allLtN, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, BoundedFormula.realize_equal, L2.realize_pairTerm,
    BoundedFormula.realize_substBoundN_snoc_snoc,
    realize_leastWitnessFormula hB hI, L2.realize_add, L2.realize_one, Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨u, -, v, -, heq, ⟨x, -, hx, hv⟩ | ⟨hn, hv⟩⟩
    · exact ⟨u, v, heq, .inl ⟨x, hx, hv⟩⟩
    · refine ⟨u, v, heq, .inr ⟨fun x hx => ?_, hv⟩⟩
      rcases hx with ⟨y, hy, hy', hmin⟩
      exact hn x ((L2.lt_add_one_iff hB).mpr (hy ▸ L2.left_le_pair hB hI x y)) ⟨y, hy, hy', hmin⟩
  · rintro ⟨u, v, heq, ⟨x, hx, hv⟩ | ⟨hn, hv⟩⟩
    · rcases hx with ⟨y, hy, hy', hmin⟩
      exact ⟨u, (L2.lt_add_one_iff hB).mpr (heq ▸ L2.left_le_pair hB hI u v),
        v, (L2.lt_add_one_iff hB).mpr (heq ▸ L2.right_le_pair hB hI u v),
        heq, .inl ⟨x, (L2.lt_add_one_iff hB).mpr (hy ▸ L2.left_le_pair hB hI x y),
          ⟨y, hy, hy', hmin⟩, hv⟩⟩
    · exact ⟨u, (L2.lt_add_one_iff hB).mpr (heq ▸ L2.left_le_pair hB hI u v),
        v, (L2.lt_add_one_iff hB).mpr (heq ▸ L2.right_le_pair hB hI u v),
        heq, .inr ⟨fun x _ => hn x, hv⟩⟩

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
    · obtain rfl := add_self_inj hB hI heq
      rcases L2.lt_trichotomy hB hI y₁ y₂ with hlt | rfl | hgt
      · exact absurd hy₁ (hmin₂ y₁ hlt)
      · rfl
      · exact absurd hy₂ (hmin₁ y₂ hgt)
    · exact absurd heq (add_self_ne_add_self_add_one hB hI x₁ u₂)
  · rcases (hG u₂ _).mp h₂ with ⟨x₂, _, heq⟩ | ⟨_, heq⟩
    · exact absurd heq.symm (add_self_ne_add_self_add_one hB hI x₂ u₁)
    · exact add_self_add_one_inj hB hI heq

private theorem exists_add_self_mem_injGraph_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (χ : BareFormula L2 (n + 2) s) (hχ : χ.IsSigma00)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M)
    (G : CodedSet M) (hG : ∀ u v : N, L2.pair u v ∈ G ↔ injGraphRel χ ρ σ u v) (x : N) :
    (∃ u : N, L2.pair u (L2.add x x) ∈ G) ↔
      ∃ y : N, χ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ := by
  constructor
  · rintro ⟨u, hu⟩
    rcases (hG u _).mp hu with ⟨x', ⟨y, _, hy, _⟩, heq⟩ | ⟨_, heq⟩
    · exact ⟨y, add_self_inj hB hI heq ▸ hy⟩
    · exact absurd heq (add_self_ne_add_self_add_one hB hI x u)
  · intro hex
    obtain ⟨y, hy, hmin⟩ := exists_least_of_models_sigma0kInd_zero hB hI χ hχ
      (Fin.snoc ρ x) σ (fun _ => Iff.rfl) hex
    exact ⟨L2.pair x y, (hG _ _).mpr (.inl ⟨x, ⟨y, rfl, hy, hmin⟩, rfl⟩)⟩

/-- Over `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension, if every injective coded total
function has a coded range, then `Σ⁰₁` comprehension holds [S, III.1.3]. -/
theorem models_sigma0kCA_one_of_injective_range (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA0 : M ⊨ sigma0kCA 0)
    (hrange : ∀ f : CodedSet M, f.IsNatSeq →
      (∀ i j k : N, L2.pair i k ∈ f → L2.pair j k ∈ f → i = j) →
      ∃ X : CodedSet M, ∀ n : N, n ∈ X ↔ ∃ m : N, L2.pair m n ∈ f) :
    M ⊨ sigma0kCA 1 := by
  refine models_sigma0kCA_iff.mpr fun n s φ hφ => ?_
  obtain ⟨χ, hχ, hiff⟩ := exists_isSigma00_exN_iff_of_isSigma0_one hφ
  refine (M.satisfies_caInstance φ).mpr fun ρ σ => ?_
  have hGform := (M.satisfies_caInstance (injGraphFormula χ)).mp
    (models_sigma0kCA_iff.mp hCA0 n s (injGraphFormula χ) (.sigma00 (isSigma00_injGraphFormula hχ)))
  obtain ⟨G, hG⟩ := hGform ρ σ
  have hGpair : ∀ p ∈ G, ∃ u v : N, p = L2.pair u v := fun p hp => by
    obtain ⟨u, v, heq, _⟩ := (realize_injGraphFormula hB hI χ ρ p σ).mp ((hG p).mp hp)
    exact ⟨u, v, heq⟩
  have hGrel : ∀ u v : N, L2.pair u v ∈ G ↔ injGraphRel χ ρ σ u v := fun u v => by
    rw [hG, realize_injGraphFormula hB hI]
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
  have hx := (hiff hB hI Empty.elim (Fin.snoc ρ x) Empty.elim σ).trans BoundedFormula.realize_exN
  rw [show x ∈ X ↔ L2.add x x ∈ R by simpa [doubleMem, Fin.snoc_zero] using hX x,
    hR (L2.add x x), exists_add_self_mem_injGraph_iff hB hI χ hχ ρ σ G hGrel x]
  exact hx.symm

/-- Over `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension (in particular, over `RCA₀`),
`ACA₀` holds if and only if every coded total function `f : N → N` has a coded range
[S, III.1.3; DM, Thm. 5.7.2]. -/
theorem models_ACA0_iff_forall_exists_range (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA0 : M ⊨ sigma0kCA 0) :
    M ⊨ ACA0 ↔
      ∀ f : CodedSet M, f.IsNatSeq →
        ∃ X : CodedSet M, ∀ n : N, n ∈ X ↔ ∃ m : N, L2.pair m n ∈ f := by
  rw [models_ACA0_iff_sigma01CA hB hI]
  exact ⟨fun hCA1 f _ => exists_range_of_models_sigma0kCA_one hCA1 f,
    fun hrange => models_sigma0kCA_one_of_injective_range hB hI hCA0 fun f hf _ => hrange f hf⟩

/-- Over `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension (in particular, over `RCA₀`),
`ACA₀` holds if and only if every injective coded total function `f : N → N` has a coded range
[S, III.1.3; DM, Thm. 5.7.2]. -/
theorem models_ACA0_iff_range (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA0 : M ⊨ sigma0kCA 0) :
    M ⊨ ACA0 ↔
      ∀ f : CodedSet M, f.IsNatSeq →
        (∀ i j k : N, L2.pair i k ∈ f → L2.pair j k ∈ f → i = j) →
        ∃ X : CodedSet M, ∀ n : N, n ∈ X ↔ ∃ m : N, L2.pair m n ∈ f := by
  rw [models_ACA0_iff_sigma01CA hB hI]
  exact ⟨fun hCA1 f _ _ => exists_range_of_models_sigma0kCA_one hCA1 f,
    models_sigma0kCA_one_of_injective_range hB hI hCA0⟩

end Range

end TauCeti.SecondOrderArithmetic
