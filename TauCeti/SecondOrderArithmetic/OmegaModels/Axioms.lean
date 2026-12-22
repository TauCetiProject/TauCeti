/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.OmegaModels.Basic
public import TauCeti.SecondOrderArithmetic.Subsystems.Basic
public import TauCeti.SecondOrderArithmetic.Subsystems.WKL
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.Tactic.Linarith

/-!
# Axioms of second-order arithmetic in `ω`-models

An `ω`-model is a second-order model `M : SecondOrder.Model ℕ` whose first-order part is the
standard natural numbers with the standard arithmetic `L2.instCompatibleArithNat`; it is
determined by its collection `M.sets` of subsets of `ℕ`, and equals `omegaModel M.sets _`.

This file shows that the axioms of second-order arithmetic that do not assert the existence of
a set hold in every `ω`-model, whatever its sets: the basic axioms, induction for every formula
(in particular `setInd`, `Σ⁰ₖ` and `Π⁰ₖ` induction for every `k`), and bounding for every formula
(`Σ⁰ₖ` bounding for every `k`). Comprehension and separation, in contrast, depend on the sets of
the model: the standard model `stdModel = (ℕ, P(ℕ))` satisfies every comprehension instance,
hence `ACA₀`, `RCA₀` and `Σ⁰₁` separation, while the `ω`-model `(ℕ, {∅})` fails `Σ⁰₀`
comprehension, hence `Δ⁰₁` comprehension.

## Main results

* `TauCeti.SecondOrderArithmetic.models_basicAxioms_nat`,
  `TauCeti.SecondOrderArithmetic.satisfies_indInstance_nat`,
  `TauCeti.SecondOrderArithmetic.satisfies_boundInstance_nat`: every `ω`-model satisfies the
  basic axioms and all induction and bounding instances.
* `TauCeti.SecondOrderArithmetic.stdModel_models_ACA0`,
  `TauCeti.SecondOrderArithmetic.stdModel_models_RCA0`,
  `TauCeti.SecondOrderArithmetic.stdModel_models_WKL`, and
  `TauCeti.SecondOrderArithmetic.stdModel_models_WKL0`: the standard model satisfies `ACA₀`,
  `RCA₀`, `WKL`, and `WKL₀`.
* `TauCeti.SecondOrderArithmetic.not_models_sigma0kCA_zero_omegaModel_singleton_empty` and
  `TauCeti.SecondOrderArithmetic.not_models_delta01CA_omegaModel_singleton_empty`: the `ω`-model
  `(ℕ, {∅})` satisfies neither `Σ⁰₀` nor `Δ⁰₁` comprehension, so `RCA₀` is not a consequence of
  the basic axioms and full induction.
* `TauCeti.SecondOrderArithmetic.exists_not_models_WKL_omegaModel`: there is an `ω`-model that
  does not satisfy `WKL`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.4, I.3, VIII.1.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder L2

section Omega

variable (M : SecondOrder.Model ℕ)

/-- Every `ω`-model satisfies the eight basic axioms. -/
theorem models_basicAxioms_nat : M ⊨ basicAxioms :=
  models_basicAxioms_iff.mpr fun a => by
    cases a <;> simp [Nat.mul_add] <;> omega

/-- Every `ω`-model satisfies the induction instance of every formula, with arbitrary number
and set quantifiers. -/
theorem satisfies_indInstance_nat {n s : ℕ} (φ : BareFormula L2 (n + 1) s) :
    M ⊨ indInstance φ := by
  refine (M.satisfies_indInstance φ).mpr fun ρ σ h0 hs x => ?_
  induction x with
  | zero => simpa using h0
  | succ x ih => simpa using hs x ih

/-- Every `ω`-model satisfies the `Σ⁰ₖ` induction scheme, for every `k`. -/
theorem models_sigma0kInd_nat (k : ℕ) : M ⊨ sigma0kInd k :=
  models_sigma0kInd_iff.mpr fun _ _ φ _ => satisfies_indInstance_nat M φ

/-- Every `ω`-model satisfies the second-order induction axiom. -/
theorem models_setInd_nat : M ⊨ setInd :=
  models_setInd_of_models_sigma0kInd (models_sigma0kInd_nat M 0)

/-- Every `ω`-model satisfies the `Π⁰ₖ` induction scheme, for every `k`. -/
theorem models_pi0kInd_nat (k : ℕ) : M ⊨ pi0kInd k :=
  models_pi0kInd_iff.mpr fun _ _ φ _ => satisfies_indInstance_nat M φ

/-- Every `ω`-model satisfies the bounding instance of every formula: witnesses for the finitely
many `x < z` have a common upper bound. -/
theorem satisfies_boundInstance_nat {n s : ℕ} (φ : BareFormula L2 (n + 2) s) :
    M ⊨ boundInstance φ := by
  refine (M.satisfies_boundInstance φ).mpr fun ρ σ z hz => ?_
  simp only [L2.lt_iff] at hz ⊢
  induction z with
  | zero => exact ⟨0, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | succ z ih =>
    obtain ⟨w, hw⟩ := ih fun x hx => hz x (Nat.lt_succ_of_lt hx)
    obtain ⟨y, hy⟩ := hz z (Nat.lt_succ_self z)
    refine ⟨max w (y + 1), fun x hx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    · obtain ⟨y', hy'w, hy'⟩ := hw x hx
      exact ⟨y', lt_max_of_lt_left hy'w, hy'⟩
    · exact ⟨y, lt_max_of_lt_right (Nat.lt_succ_self y), hy⟩

/-- Every `ω`-model satisfies the `Σ⁰ₖ` bounding scheme, for every `k`. -/
theorem models_sigma0kBound_nat (k : ℕ) : M ⊨ sigma0kBound k :=
  models_sigma0kBound_iff.mpr fun _ _ φ _ => satisfies_boundInstance_nat M φ

end Omega

section Standard

/-- The standard model `(ℕ, P(ℕ))` satisfies the comprehension instance of every formula. -/
theorem stdModel_satisfies_caInstance {n s : ℕ} (φ : BareFormula L2 (n + 1) s) :
    stdModel ⊨ caInstance φ :=
  (stdModel.satisfies_caInstance φ).mpr fun ρ σ =>
    ⟨⟨{x | φ.Realize stdModel (Fin.snoc ρ x) σ}, mem_sets_stdModel _⟩,
      fun x => (CodedSet.mem_mk _ x).trans Set.mem_ofPred⟩

/-- The standard model `(ℕ, P(ℕ))` satisfies `ACA₀`. -/
theorem stdModel_models_ACA0 : stdModel ⊨ ACA0 :=
  models_ACA0_iff.mpr ⟨models_basicAxioms_nat stdModel, models_setInd_nat stdModel,
    models_arithCA_iff.mpr fun _ _ φ _ => stdModel_satisfies_caInstance φ⟩

/-- The standard model `(ℕ, P(ℕ))` satisfies `RCA₀`. -/
theorem stdModel_models_RCA0 : stdModel ⊨ RCA0 :=
  models_RCA0_of_models_ACA0 stdModel_models_ACA0

/-- The standard model `(ℕ, P(ℕ))` satisfies the separation instance of every pair of
formulas. -/
theorem stdModel_satisfies_sepInstance {n s : ℕ} (φ₀ φ₁ : BareFormula L2 (n + 1) s) :
    stdModel ⊨ sepInstance φ₀ φ₁ :=
  satisfies_sepInstance_of_satisfies_caInstance φ₁ (stdModel_satisfies_caInstance φ₀)

/-- The standard model `(ℕ, P(ℕ))` satisfies `Σ⁰₁` separation. -/
theorem stdModel_models_sigma01Sep : stdModel ⊨ sigma01Sep :=
  models_sigma01Sep_of_models_arithCA (models_ACA0_iff.mp stdModel_models_ACA0).2.2

end Standard

/-- The `ω`-model `(ℕ, {∅})` does not satisfy `Σ⁰₀` comprehension. -/
theorem not_models_sigma0kCA_zero_omegaModel_singleton_empty :
    ¬ omegaModel {∅} (Set.singleton_nonempty ∅) ⊨ sigma0kCA 0 := by
  intro h
  -- The `Σ⁰₀` formula `x = x` defines `ℕ`, which is not among the sets of the model.
  let φ : BareFormula L2 1 0 := &(Fin.last 0) =' &(Fin.last 0)
  have hφ : φ.IsSigma0 0 := BoundedFormula.isArithLevel_zero_iff.mpr
    (BoundedFormula.isSigma00_equal _ _)
  obtain ⟨X, hX⟩ := ((omegaModel {∅} _).satisfies_caInstance φ).mp
    (models_sigma0kCA_iff.mp h 0 0 φ hφ) Fin.elim0 Fin.elim0
  have hX0 : (0 : ℕ) ∈ X := (hX 0).mpr (by simp [φ])
  have hXe : (X : Set ℕ) = ∅ := by simpa using X.coe_mem_sets
  simpa [hXe] using SetLike.mem_coe.mpr hX0

/-- The `ω`-model `(ℕ, {∅})` does not satisfy `Δ⁰₁` comprehension. Together with
`models_basicAxioms_nat` and `models_sigma0kInd_nat`, this shows that `RCA₀` is not implied by
the basic axioms and induction alone. -/
theorem not_models_delta01CA_omegaModel_singleton_empty :
    ¬ omegaModel {∅} (Set.singleton_nonempty ∅) ⊨ delta01CA := fun h =>
  not_models_sigma0kCA_zero_omegaModel_singleton_empty
    (models_sigma0kCA_zero_of_models_delta0kCA h)

section WKL

private theorem le_pair_nat_left (i j : ℕ) : i ≤ L2.pair i j := by
  rw [L2.pair_eq]
  exact Nat.le_add_left i _

private theorem le_pair_nat_right (i j : ℕ) : j ≤ L2.pair i j := by
  rw [L2.pair_eq]
  nlinarith

private theorem pair_nat_injective {i j i' j' : ℕ} (h : L2.pair i j = L2.pair i' j') :
    i = i' ∧ j = j' := by
  rw [L2.pair_eq, L2.pair_eq] at h
  rcases lt_trichotomy (i + j) (i' + j') with hlt | heq | hlt
  · nlinarith
  · rw [heq] at h; omega
  · nlinarith

private theorem betaMem_lt {k m n i : ℕ} (h : L2.BetaMem k m n i) : i < k := by
  exact (L2.lt_iff i k).mp ((L2.betaMem_iff k m n i).mp h).1

private theorem exists_betaMem_iff_mem_finset (S : Finset ℕ) (k : ℕ) (hk : ∀ x ∈ S, x < k) :
    ∃ m n : ℕ, ∀ i : ℕ, L2.BetaMem k m n i ↔ i ∈ S := by
  let m := k.factorial
  let n := ∏ j ∈ S, (m * (j + 1) + 1)
  have hcop_pair : ∀ i j : ℕ, i < k → j < k → i ≠ j →
      Nat.Coprime (m * (i + 1) + 1) (m * (j + 1) + 1) := fun i j hi hj hij => by
    have haux : ∀ a b : ℕ, a < b → b < k →
        Nat.Coprime ((a + 1) * m + 1) ((b + 1) * m + 1) := fun a b hab hbk =>
      Nat.coprime_mul_succ (Nat.dvd_factorial (by omega) (by omega))
    rw [Nat.mul_comm m (i + 1), Nat.mul_comm m (j + 1)]
    exact (lt_or_gt_of_ne hij).elim (fun h => haux i j h hj) (fun h => (haux j i h hi).symm)
  have hn_pos : 0 < n := Finset.prod_pos fun j _ => Nat.succ_pos _
  refine ⟨m, n, fun i => ?_⟩
  simp only [L2.betaMem_iff, L2.lt_iff, L2.add_eq, L2.mul_eq, L2.one_eq]
  constructor
  · rintro ⟨hik, q, -, hq⟩
    by_contra hiS
    have hcop : Nat.Coprime (m * (i + 1) + 1) n :=
      Nat.Coprime.prod_right fun j hj => hcop_pair i j hik (hk j hj) (fun h => hiS (h ▸ hj))
    have hdvd : m * (i + 1) + 1 ∣ n := ⟨q, hq.symm⟩
    have hle1 : m * (i + 1) + 1 ≤ 1 :=
      Nat.le_of_dvd Nat.one_pos (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
    have hm_pos : 0 < m := Nat.factorial_pos k
    nlinarith
  · intro hiS
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j => m * (j + 1) + 1) hiS
    have hq' : n = (m * (i + 1) + 1) * q := hq
    have hm_pos : 0 < m := Nat.factorial_pos k
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hq'; omega
    have hm1 : 2 ≤ m * (i + 1) + 1 := by nlinarith
    exact ⟨hk i hiS, q, Nat.lt_succ_of_lt (by rw [hq']; nlinarith), hq'.symm⟩

private theorem isCanonBeta_unique {c k m n k' m' n' : ℕ}
    (h1 : L2.IsCanonBeta c k m n) (h2 : L2.IsCanonBeta c k' m' n') :
    k = k' ∧ m = m' ∧ n = n' := by
  rw [L2.isCanonBeta_iff] at h1 h2
  obtain ⟨hk, hmn⟩ := pair_nat_injective (h1.1.symm.trans h2.1)
  obtain ⟨hm, hn⟩ := pair_nat_injective hmn
  exact ⟨hk, hm, hn⟩

private theorem exists_canonBeta_iff_mem_finset (S : Finset ℕ) :
    ∃ s k m n : ℕ, k < s + 1 ∧ m < s + 1 ∧ n < s + 1 ∧
      L2.IsCanonBeta s k m n ∧ ∀ i : ℕ, L2.BetaMem k m n i ↔ i ∈ S := by
  classical
  let P : ℕ → Prop := fun c =>
    ∃ k m n : ℕ, c = L2.pair k (L2.pair m n) ∧ ∀ i : ℕ, L2.BetaMem k m n i ↔ i ∈ S
  have hP : ∃ c : ℕ, P c := by
    let k₀ := S.sup id + 1
    obtain ⟨m₀, n₀, hmn₀⟩ := exists_betaMem_iff_mem_finset S k₀ fun x hx =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
    exact ⟨L2.pair k₀ (L2.pair m₀ n₀), k₀, m₀, n₀, rfl, hmn₀⟩
  set s := Nat.find hP with hs_def
  obtain ⟨k, m, n, hs_eq, hbeta⟩ := Nat.find_spec hP
  have hcanon : L2.IsCanonBeta s k m n := (L2.isCanonBeta_iff ..).mpr
    ⟨hs_eq, fun c' hc' k' _ m' _ n' _ hc'_eq hagree =>
      Nat.find_min hP (hs_def ▸ (L2.lt_iff c' s).mp hc') <|
        ⟨k', m', n', hc'_eq, fun i => by
          by_cases hi : i < k + k'
          · exact (hagree i (by simpa using hi)).trans (hbeta i)
          · constructor
            · intro h; have := betaMem_lt h; omega
            · intro h; have := betaMem_lt ((hbeta i).mpr h); omega⟩⟩
  have hks : k < s + 1 := Nat.lt_succ_of_le (by rw [hs_def, hs_eq]; exact le_pair_nat_left k _)
  have hms : m < s + 1 := Nat.lt_succ_of_le <| (le_pair_nat_left m n).trans
    (by rw [hs_def, hs_eq]; exact le_pair_nat_right k _)
  have hns : n < s + 1 := Nat.lt_succ_of_le <| (le_pair_nat_right m n).trans
    (by rw [hs_def, hs_eq]; exact le_pair_nat_right k _)
  exact ⟨s, k, m, n, hks, hms, hns, hcanon, hbeta⟩

private theorem exists_isSeqCode_of_fin (l : ℕ) (g : Fin l → ℕ) :
    ∃ s : ℕ, L2.IsSeqCode s l ∧ ∀ i j : ℕ, L2.SeqAt s i j ↔ ∃ hi : i < l, j = g ⟨i, hi⟩ := by
  let S : Finset ℕ := Finset.univ.image fun i : Fin l => L2.pair i.val (g i)
  obtain ⟨s, k, m, n, hks, hms, hns, hcanon, hbeta⟩ := exists_canonBeta_iff_mem_finset S
  have hseqAt : ∀ i j : ℕ, L2.SeqAt s i j ↔ ∃ hi : i < l, j = g ⟨i, hi⟩ := fun i j => by
    rw [L2.seqAt_iff]
    constructor
    · rintro ⟨k', _, m', _, n', _, hc', hbm⟩
      obtain ⟨rfl, rfl, rfl⟩ := isCanonBeta_unique hcanon hc'
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp ((hbeta _).mp hbm)
      obtain ⟨rfl, rfl⟩ := pair_nat_injective ha.symm
      exact ⟨a.isLt, rfl⟩
    · rintro ⟨hi, rfl⟩
      exact ⟨k, by simpa using hks, m, by simpa using hms, n, by simpa using hns, hcanon,
        (hbeta _).mpr (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨s, (L2.isSeqCode_iff ..).mpr
    ⟨k, by simpa using hks, m, by simpa using hms, n, by simpa using hns, hcanon, ?_, ?_⟩, hseqAt⟩
  · intro p _ hbm
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ((hbeta p).mp hbm)
    exact ⟨a.val, by simp, g a,
      by simpa using lt_of_le_of_lt (le_pair_nat_right _ _) (betaMem_lt hbm), rfl⟩
  · intro i hi
    have hi' : i < l := by simpa using hi
    have hbm : L2.BetaMem k m n (L2.pair i (g ⟨i, hi'⟩)) :=
      (hbeta _).mpr (Finset.mem_image.mpr ⟨⟨i, hi'⟩, Finset.mem_univ _, rfl⟩)
    have hjk : g ⟨i, hi'⟩ < k := lt_of_le_of_lt (le_pair_nat_right _ _) (betaMem_lt hbm)
    refine ⟨g ⟨i, hi'⟩, by simpa using hjk, hbm, fun j' _ hbm' => ?_⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp ((hbeta _).mp hbm')
    obtain ⟨h1, h2⟩ := pair_nat_injective ha.symm
    have hEq : a = ⟨i, hi'⟩ := Fin.ext h1.symm
    simpa [hEq] using h2

private theorem seqAt_nat_unique {s l i j j' : ℕ} (hs : L2.IsSeqCode s l)
    (h1 : L2.SeqAt s i j) (h2 : L2.SeqAt s i j') : j = j' := by
  rw [L2.isSeqCode_iff] at hs
  rw [L2.seqAt_iff] at h1 h2
  obtain ⟨k, _, m, _, n, _, hc, hdom, hfun⟩ := hs
  obtain ⟨k₁, _, m₁, _, n₁, _, hc₁, hbm₁⟩ := h1
  obtain ⟨k₂, _, m₂, _, n₂, _, hc₂, hbm₂⟩ := h2
  obtain ⟨rfl, rfl, rfl⟩ := isCanonBeta_unique hc hc₁
  obtain ⟨rfl, rfl, rfl⟩ := isCanonBeta_unique hc hc₂
  have hlt1 : L2.pair i j < k := betaMem_lt hbm₁
  have hlt2 : L2.pair i j' < k := betaMem_lt hbm₂
  obtain ⟨i', hi', _, _, hp⟩ := hdom _ (by simpa using hlt1) hbm₁
  obtain ⟨rfl, -⟩ := pair_nat_injective hp
  obtain ⟨_, _, _, huniq⟩ := hfun i hi'
  have hj1 : j < k := lt_of_le_of_lt (le_pair_nat_right _ _) hlt1
  have hj2 : j' < k := lt_of_le_of_lt (le_pair_nat_right _ _) hlt2
  exact (huniq j (by simpa using hj1) hbm₁).trans (huniq j' (by simpa using hj2) hbm₂).symm

private theorem exists_seqAt_nat {s l i : ℕ} (hs : L2.IsSeqCode s l) (hi : i < l) :
    ∃ j : ℕ, L2.SeqAt s i j := by
  rw [L2.isSeqCode_iff] at hs
  obtain ⟨k, hk, m, hm, n, hn, hc, -, hfun⟩ := hs
  obtain ⟨j, -, hbm, -⟩ := hfun i (by simpa using hi)
  exact ⟨j, (L2.seqAt_iff ..).mpr ⟨k, hk, m, hm, n, hn, hc, hbm⟩⟩

private theorem len_lt_code_add_one {s l : ℕ} (hs : L2.IsSeqCode s l) : l < s + 1 := by
  rw [L2.isSeqCode_iff] at hs
  obtain ⟨k, hk, _, _, _, _, _, _, hfun⟩ := hs
  rcases l with _ | l₀
  · exact Nat.succ_pos s
  · obtain ⟨j, _, hbm, -⟩ := hfun l₀ (by simp)
    have hpk : L2.pair l₀ j < k := betaMem_lt hbm
    have hks : k < s + 1 := by simpa using hk
    have hl₀k : l₀ < k := lt_of_le_of_lt (le_pair_nat_left _ _) hpk
    omega

private theorem isSeqCode_len_unique {s a b : ℕ} (ha : L2.IsSeqCode s a) (hb : L2.IsSeqCode s b) :
    a = b := by
  have hnot_lt : ∀ {x y : ℕ}, L2.IsSeqCode s x → L2.IsSeqCode s y → ¬ x < y := by
    intro x y hx hy hlt
    obtain ⟨j, hj⟩ := exists_seqAt_nat hy hlt
    rw [L2.seqAt_iff] at hj
    rw [L2.isSeqCode_iff] at hx
    obtain ⟨k', _, m', _, n', _, hc', hbm⟩ := hj
    obtain ⟨k'', _, m'', _, n'', _, hc'', hdom, -⟩ := hx
    obtain ⟨rfl, rfl, rfl⟩ := isCanonBeta_unique hc'' hc'
    obtain ⟨i', hi', _, _, hp⟩ := hdom _ (by simpa using betaMem_lt hbm) hbm
    have := (pair_nat_injective hp).1
    simp at hi'
    omega
  exact le_antisymm (not_lt.mp (hnot_lt hb ha)) (not_lt.mp (hnot_lt ha hb))

private def StdExtendable (T : CodedSet stdModel) (u : List ℕ) : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, ∃ s ∈ T, L2.IsBinarySeqCode s k ∧
    ∀ (i : ℕ) (hi : i < u.length), L2.SeqAt s i u[i]

private theorem stdExtendable_append_zero_or_one {T : CodedSet stdModel} {u : List ℕ}
    (hu : StdExtendable T u) :
    StdExtendable T (u ++ [0]) ∨ StdExtendable T (u ++ [1]) := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  unfold StdExtendable at h0 h1
  push Not at h0 h1
  obtain ⟨K₀, hK₀⟩ := h0
  obtain ⟨K₁, hK₁⟩ := h1
  obtain ⟨k, hk, s, hsT, hbin, hagree⟩ := hu (max (max K₀ K₁) (u.length + 1))
  rw [L2.isBinarySeqCode_iff] at hbin
  have hlen : u.length < k := by omega
  obtain ⟨j, hj⟩ := exists_seqAt_nat hbin.1 hlen
  have hjlt : j < s + 1 := by
    rw [L2.seqAt_iff] at hj
    obtain ⟨k', hk', _, _, _, _, _, hbm⟩ := hj
    exact lt_of_le_of_lt (le_pair_nat_right _ _) (lt_trans (betaMem_lt hbm) (by simpa using hk'))
  have hcheck : ∀ b : ℕ, j = b →
      (∀ k' ≥ if b = 0 then K₀ else K₁, ∀ s' ∈ T, L2.IsBinarySeqCode s' k' →
        ∃ (i : ℕ) (hi : i < (u ++ [b]).length), ¬ L2.SeqAt s' i (u ++ [b])[i]) → False := by
    intro b hb hK
    subst hb
    have hK' : (if j = 0 then K₀ else K₁) ≤ k := by split_ifs <;> omega
    obtain ⟨i, hi, hne⟩ := hK k hK' s hsT ((L2.isBinarySeqCode_iff ..).mpr hbin)
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < u.length
    · exact hne (by simpa [List.getElem_append_left hilt] using hagree i hilt)
    · have hieq : i = u.length := by omega
      subst hieq
      exact hne (by simpa using hj)
  rcases hbin.2 u.length (by simpa using hlen) j (by simpa using hjlt) hj with hj0 | hj1
  · exact hcheck 0 (by simpa using hj0) (by simpa using hK₀)
  · exact hcheck 1 (by simpa using hj1) (by simpa using hK₁)

private theorem exists_path_fun_of_isInfiniteBinaryTree {T : CodedSet stdModel}
    (hT : T.IsInfiniteBinaryTree) :
    ∃ fVal : ℕ → ℕ, (∀ n : ℕ, fVal n = 0 ∨ fVal n = 1) ∧
      ∀ k : ℕ, ∃ m ≥ k, ∃ t ∈ T, L2.IsBinarySeqCode t m ∧ ∀ i < k, L2.SeqAt t i (fVal i) := by
  classical
  rw [CodedSet.isInfiniteBinaryTree_iff] at hT
  let step : {u : List ℕ // StdExtendable T u} → {u : List ℕ // StdExtendable T u} := fun u =>
    if h0 : StdExtendable T (u.val ++ [0]) then ⟨u.val ++ [0], h0⟩
    else ⟨u.val ++ [1], (stdExtendable_append_zero_or_one u.property).resolve_left h0⟩
  have hbase : StdExtendable T [] := fun K => by
    obtain ⟨s, hsT, hbin⟩ := hT.2 K
    exact ⟨K, le_rfl, s, hsT, hbin, fun _ hi => by simp at hi⟩
  let u : ℕ → {l : List ℕ // StdExtendable T l} := Nat.rec ⟨[], hbase⟩ (fun _ cur => step cur)
  have hu_succ : ∀ n : ℕ, u (n + 1) = step (u n) := fun _ => rfl
  have hlen : ∀ n : ℕ, (u n).val.length = n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hu_succ]
      by_cases h0 : StdExtendable T ((u n).val ++ [0]) <;> simp [step, h0, ih]
  have hpref : ∀ n i : ℕ, (hi : i < n) →
      (u (n + 1)).val[i]'(by rw [hlen (n + 1)]; exact Nat.lt_succ_of_lt hi) =
      (u n).val[i]'(by rw [hlen n]; exact hi) := by
    intro n i hi
    have hi' : i < (u n).val.length := by rw [hlen n]; exact hi
    by_cases h0 : StdExtendable T ((u n).val ++ [0]) <;>
      simp [hu_succ, step, h0, List.getElem_append_left hi']
  have hpref_le : ∀ m n i : ℕ, (him : i < m) → (hmn : m ≤ n) →
      (u n).val[i]'(by rw [hlen n]; exact lt_of_lt_of_le him hmn) =
      (u m).val[i]'(by rw [hlen m]; exact him) := by
    intro m n i him hmn
    induction hmn with
    | refl => rfl
    | @step n hmn ih => exact (hpref n i (lt_of_lt_of_le him hmn)).trans ih
  let fVal : ℕ → ℕ := fun n => (u (n + 1)).val[n]'(by rw [hlen (n + 1)]; omega)
  refine ⟨fVal, fun n => ?_, fun k => ?_⟩
  · by_cases h0 : StdExtendable T ((u n).val ++ [0]) <;>
      simp [fVal, hu_succ, step, h0, hlen]
  · obtain ⟨m, hm, t, htT, hbin, hagree⟩ := (u k).property k
    refine ⟨m, hm, t, htT, hbin, fun i hi => ?_⟩
    have hi' : i < (u k).val.length := by rw [hlen k]; exact hi
    have heq : (u k).val[i]'hi' = fVal i := hpref_le (i + 1) k i (by omega) (by omega)
    rw [← heq]
    exact hagree i hi'

/-- The standard model `(ℕ, P(ℕ))` satisfies Weak König's Lemma `WKL`. -/
theorem stdModel_models_WKL : stdModel ⊨ WKL := by
  rw [stdModel.satisfies_WKL, Model.modelsWKL_iff]
  intro T hT
  obtain ⟨fVal, hfbin, hfin⟩ := exists_path_fun_of_isInfiniteBinaryTree hT
  rw [CodedSet.isInfiniteBinaryTree_iff, CodedSet.isBinaryTree_iff] at hT
  let f : CodedSet stdModel := ⟨{p | ∃ i : ℕ, p = L2.pair i (fVal i)}, mem_sets_stdModel _⟩
  refine ⟨f, ?_⟩
  rw [CodedSet.isPath_iff, CodedSet.isNatPath_iff, CodedSet.isNatSeq_iff]
  refine ⟨⟨⟨fun p hp => ?_, fun i => ?_⟩, fun k => ?_⟩, fun i j hij => ?_⟩
  · obtain ⟨i, rfl⟩ := hp; exact ⟨i, fVal i, rfl⟩
  · refine ⟨fVal i, ⟨i, rfl⟩, fun j hj => ?_⟩
    obtain ⟨i', hi'⟩ := hj
    obtain ⟨rfl, hj'⟩ := pair_nat_injective hi'
    exact hj'
  · obtain ⟨s, hsCode, hseqAt⟩ := exists_isSeqCode_of_fin k fun i => fVal i.val
    obtain ⟨m, hkm, t, htT, htBin, htAgree⟩ := hfin k
    rw [L2.isBinarySeqCode_iff] at htBin
    have hpref : L2.IsSeqPrefix s t := (L2.isSeqPrefix_iff ..).mpr
      ⟨k, by simpa using len_lt_code_add_one hsCode, m, by simpa using len_lt_code_add_one htBin.1,
        hsCode, htBin.1, by simpa using hkm, fun i hi j _ => by
          have hi' : i < k := by simpa using hi
          rw [hseqAt]
          exact ⟨fun ⟨_, h⟩ => h ▸ htAgree i hi',
            fun hj => ⟨hi', seqAt_nat_unique htBin.1 hj (htAgree i hi')⟩⟩⟩
    refine ⟨s, hT.1.2 s t htT hpref, hsCode, fun i j hi => ?_⟩
    have hi' : i < k := by simpa using hi
    rw [hseqAt]
    constructor
    · intro hij
      obtain ⟨i', hi'eq⟩ := hij
      obtain ⟨rfl, rfl⟩ := pair_nat_injective hi'eq
      exact ⟨hi', rfl⟩
    · rintro ⟨_, rfl⟩
      exact ⟨i, rfl⟩
  · obtain ⟨i', hi'⟩ := hij
    obtain ⟨rfl, rfl⟩ := pair_nat_injective hi'
    simpa using hfbin i

/-- The standard model `(ℕ, P(ℕ))` satisfies `WKL₀`. -/
theorem stdModel_models_WKL0 : stdModel ⊨ WKL0 :=
  models_WKL0_iff.mpr ⟨stdModel_models_RCA0, stdModel.satisfies_WKL.mp stdModel_models_WKL⟩

private def allZeroBinTree : Set ℕ :=
  {s : ℕ | ∃ k : ℕ, L2.IsBinarySeqCode s k ∧ ∀ i < k, L2.SeqAt s i 0}

private theorem isInfiniteBinaryTree_allZeroBinTree {M : SecondOrder.Model ℕ}
    (hmem : allZeroBinTree ∈ M.sets) :
    (⟨allZeroBinTree, hmem⟩ : CodedSet M).IsInfiniteBinaryTree := by
  rw [CodedSet.isInfiniteBinaryTree_iff, CodedSet.isBinaryTree_iff]
  refine ⟨⟨fun s hs => ?_, fun s t ht hpref => ?_⟩, fun k => ?_⟩
  · obtain ⟨k, hbin, -⟩ := hs; exact ⟨k, hbin⟩
  · rw [L2.isSeqPrefix_iff] at hpref
    obtain ⟨l₁, _, l₂, _, hsCode, htCode, hle, hagree⟩ := hpref
    obtain ⟨k₂, htBin, htZero⟩ := ht
    rw [L2.isBinarySeqCode_iff] at htBin
    have hk₂ : l₂ = k₂ := isSeqCode_len_unique htCode htBin.1
    have hsZero : ∀ i < l₁, L2.SeqAt s i 0 := fun i hi =>
      (hagree i (by simpa using hi) 0 (by simp)).mpr
        (htZero i (lt_of_lt_of_le hi (hk₂ ▸ by simpa using hle)))
    exact ⟨l₁, (L2.isBinarySeqCode_iff ..).mpr ⟨hsCode, fun i hi _ _ hsij =>
      Or.inl (by simpa using seqAt_nat_unique hsCode hsij (hsZero i (by simpa using hi)))⟩, hsZero⟩
  · obtain ⟨s, hsCode, hseqAt⟩ := exists_isSeqCode_of_fin k fun _ => 0
    have hbin : L2.IsBinarySeqCode s k := (L2.isBinarySeqCode_iff ..).mpr
      ⟨hsCode, fun _ _ _ _ hsij => Or.inl (by simpa using ((hseqAt _ _).mp hsij).2)⟩
    exact ⟨s, ⟨k, hbin, fun i hi => (hseqAt i 0).mpr ⟨hi, rfl⟩⟩, hbin⟩

/-- There is an `ω`-model that fails Weak König's Lemma `WKL`: the singleton model containing only
the tree of all-zero binary sequence codes. -/
theorem exists_not_models_WKL_omegaModel :
    ∃ (S : Set (Set ℕ)) (hS : S.Nonempty), ¬ omegaModel S hS ⊨ WKL := by
  refine ⟨{allZeroBinTree}, Set.singleton_nonempty allZeroBinTree, fun h => ?_⟩
  let M := omegaModel {allZeroBinTree} (Set.singleton_nonempty allZeroBinTree)
  let T : CodedSet M := ⟨allZeroBinTree, (mem_sets_omegaModel ..).mpr (Set.mem_singleton _)⟩
  have hWKL := M.satisfies_WKL.mp h
  rw [Model.modelsWKL_iff] at hWKL
  obtain ⟨f, hf⟩ := hWKL T (isInfiniteBinaryTree_allZeroBinTree T.mem_sets)
  rw [CodedSet.isPath_iff, CodedSet.isNatPath_iff] at hf
  have hfT : (f : Set ℕ) = allZeroBinTree := by simpa [M] using f.coe_mem_sets
  obtain ⟨s₂, hs₂T, hs₂Code, -⟩ := hf.1.2 2
  have hs₂f : s₂ ∈ f := SetLike.mem_coe.mp (hfT.symm ▸ hs₂T)
  obtain ⟨k₂, hs₂Bin, hs₂Zero⟩ := hs₂T
  rw [L2.isBinarySeqCode_iff] at hs₂Bin
  have hk₂_eq : k₂ = 2 := isSeqCode_len_unique hs₂Bin.1 hs₂Code
  have h00 := hs₂Zero 0 (by omega)
  have h10 := hs₂Zero 1 (by omega)
  rw [L2.seqAt_iff] at h10
  obtain ⟨k, hk, m, hm, n, hn, hc, hbm10⟩ := h10
  have hk_gt : 1 < k := by
    have h2 : L2.pair 1 0 < k := betaMem_lt hbm10
    simp [L2.pair_eq] at h2; omega
  have hnot_beta1 : ¬ L2.BetaMem k m n 1 := fun hbm1 => by
    have h01 : L2.SeqAt s₂ 0 1 := (L2.seqAt_iff ..).mpr
      ⟨k, hk, m, hm, n, hn, hc, by simpa [L2.pair_eq] using hbm1⟩
    have := seqAt_nat_unique hs₂Bin.1 h00 h01
    omega
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    exact hnot_beta1 ((L2.betaMem_iff ..).mpr ⟨by simpa using hk_gt, n, by simp, by simp⟩)
  have hn_pos : 0 < n := by
    by_contra hn0
    have : n = 0 := by omega
    subst this
    exact hnot_beta1 ((L2.betaMem_iff ..).mpr ⟨by simpa using hk_gt, 0, by simp, by simp⟩)
  have hpair_ge : 5 ≤ L2.pair m n := by rw [L2.pair_eq]; nlinarith
  rw [L2.isCanonBeta_iff] at hc
  have h1_eq : (1 : ℕ) = L2.one := by simp
  rcases hf.2 k (L2.pair m n) (hc.1 ▸ hs₂f) with h0 | h1
  · simp at h0; omega
  · rw [← h1_eq] at h1; omega

end WKL

end TauCeti.SecondOrderArithmetic
