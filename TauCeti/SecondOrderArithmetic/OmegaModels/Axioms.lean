/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.OmegaModels.Basic
public import TauCeti.SecondOrderArithmetic.Subsystems.Basic
public import TauCeti.SecondOrderArithmetic.Subsystems.WKL
import TauCeti.SecondOrderArithmetic.Coding.Nat
import Mathlib.Order.KonigLemma

/-!
# Axioms of second-order arithmetic in `ω`-models

An `ω`-model is a second-order model `M : SecondOrder.Model ℕ` whose first-order part is the
standard natural numbers with the standard arithmetic `L2.instCompatibleArithNat`; it is
determined by its collection `M.sets` of subsets of `ℕ`, and equals `omegaModel M.sets _`.

This file shows that the axioms of second-order arithmetic that do not assert the existence of
a set hold in every `ω`-model, whatever its sets: the basic axioms, induction for every formula
(in particular `setInd`, `Σ⁰ₖ` and `Π⁰ₖ` induction for every `k`), and bounding for every formula
(`Σ⁰ₖ` bounding for every `k`). Comprehension, separation, and Weak König's Lemma (`WKL`), in
contrast, depend on the sets of the model: the standard model `stdModel = (ℕ, P(ℕ))` satisfies
every comprehension instance, hence `ACA₀`, `RCA₀`, and `Σ⁰₁` separation, as well as `WKL` and
`WKL₀`, while the `ω`-model `(ℕ, {∅})` fails `Σ⁰₀` comprehension (hence `Δ⁰₁` comprehension) and
some `ω`-model fails `WKL`.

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
  Cambridge University Press, 2009, §§I.2.4, I.3, I.10, VIII.1.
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

private theorem exists_binarySeqCode_mem_of_le {T : CodedSet stdModel} (hT : T.IsBinaryTree)
    {i j : ℕ} (hij : i ≤ j) {t : ℕ} (htT : t ∈ T) (htBin : L2.IsBinarySeqCode t j)
    {u : Fin j → Fin 2} (htu : ∀ a : Fin j, L2.SeqAt t a.val (u a).val) :
    ∃ s ∈ T, L2.IsBinarySeqCode s i ∧ ∀ a : Fin i, L2.SeqAt s a.val (u (a.castLE hij)).val := by
  obtain ⟨s, hsCode, hseqAt⟩ := L2.exists_isSeqCode_of_fin i fun a => (u (a.castLE hij)).val
  rw [L2.isBinarySeqCode_iff] at htBin
  have hpref : L2.IsSeqPrefix s t := (L2.isSeqPrefix_iff ..).mpr
    ⟨i, by simpa using Nat.lt_succ_of_le hsCode.len_le_nat,
      j, by simpa using Nat.lt_succ_of_le htBin.1.len_le_nat,
      hsCode, htBin.1, by simpa using hij, fun a ha b _ => by
        have ha' : a < i := by simpa using ha
        rw [hseqAt]
        exact ⟨fun ⟨_, hb⟩ => hb ▸ htu ⟨a, lt_of_lt_of_le ha' hij⟩,
          fun hb => ⟨ha', htBin.1.seqAt_unique_nat hb (htu ⟨a, lt_of_lt_of_le ha' hij⟩)⟩⟩⟩
  have hsBin : L2.IsBinarySeqCode s i := (L2.isBinarySeqCode_iff ..).mpr
    ⟨hsCode, fun a ha b _ hsb => by
      have ha' : a < i := by simpa using ha
      obtain ⟨_, hb⟩ := (hseqAt a b).mp hsb
      have := (u ⟨a, lt_of_lt_of_le ha' hij⟩).isLt
      simp only [L2.zero_eq, L2.one_eq]
      omega⟩
  exact ⟨s, ((CodedSet.isBinaryTree_iff T).mp hT).2 s t htT hpref, hsBin,
    fun a => (hseqAt a.val _).mpr ⟨a.isLt, rfl⟩⟩

private theorem exists_fin_two_of_isBinarySeqCode {s k : ℕ} (hbin : L2.IsBinarySeqCode s k) :
    ∃ u : Fin k → Fin 2, ∀ a : Fin k, L2.SeqAt s a.val (u a).val := by
  have hval : ∀ a : Fin k, ∃ b : Fin 2, L2.SeqAt s a.val b.val := fun a => by
    obtain ⟨j, hj⟩ := ((L2.isBinarySeqCode_iff ..).mp hbin).1.exists_seqAt
      ((L2.lt_iff a.val k).mpr a.isLt)
    rcases hbin.eq_zero_or_one_nat hj with rfl | rfl
    · exact ⟨0, hj⟩
    · exact ⟨1, hj⟩
  exact Classical.axiomOfChoice hval

/-- The standard model `(ℕ, P(ℕ))` satisfies Weak König's Lemma `WKL`. -/
theorem stdModel_models_WKL : stdModel ⊨ WKL :=
  stdModel.satisfies_WKL.mpr <| (Model.modelsWKL_iff _).mpr fun T hT => by
  -- Apply König's lemma to the finite levels `α k` of `T`, then encode the branch `g` as `f`.
  rw [CodedSet.isInfiniteBinaryTree_iff] at hT
  let α (k : ℕ) : Type :=
    {u : Fin k → Fin 2 // ∃ s ∈ T, L2.IsBinarySeqCode s k ∧ ∀ a : Fin k, L2.SeqAt s a.val (u a).val}
  have (k : ℕ) : Nonempty (α k) := by
    obtain ⟨s, hsT, hbin⟩ := hT.2 k
    obtain ⟨u, hu⟩ := exists_fin_two_of_isBinarySeqCode hbin
    exact ⟨⟨u, s, hsT, hbin, hu⟩⟩
  let π {i j : ℕ} (hij : i ≤ j) (u : α j) : α i :=
    ⟨fun a => u.val (a.castLE hij), by
      obtain ⟨t, htT, htBin, htu⟩ := u.property
      exact exists_binarySeqCode_mem_of_le hT.1 hij htT htBin htu⟩
  obtain ⟨g, hg⟩ := exists_seq_forall_proj_of_forall_finite (α := α) π
    (fun _ _ => Subtype.ext (funext fun _ => rfl))
    (fun _ _ _ _ _ _ => Subtype.ext (funext fun _ => rfl))
    (fun _ _ => Set.toFinite _)
  let fVal (n : ℕ) : ℕ := ((g (n + 1)).val (Fin.last n)).val
  let f : CodedSet stdModel := ⟨{p | ∃ i : ℕ, p = L2.pair i (fVal i)}, mem_sets_stdModel _⟩
  refine ⟨f, ?_⟩
  simp only [CodedSet.isPath_iff, CodedSet.isNatPath_iff, CodedSet.isNatSeq_iff, f,
    CodedSet.mem_mk, Set.mem_ofPred]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  -- Every element of `f` is a pair `(i, fVal i)`.
  · exact fun _ ⟨i, hp⟩ => ⟨i, fVal i, hp⟩
  -- `f` is single-valued at every index `i`.
  · exact fun i => ⟨fVal i, ⟨i, rfl⟩, fun _ ⟨_, hj⟩ => let h := L2.pair_inj_nat.mp hj; h.1 ▸ h.2⟩
  -- At every level `k`, `f` agrees with the tree node `g k` on indices `< k`.
  · intro k
    obtain ⟨s, hsT, hsBin, hsAgree⟩ := (g k).property
    have hsCode := ((L2.isBinarySeqCode_iff ..).mp hsBin).1
    refine ⟨s, hsT, hsCode, fun i j hi => ?_⟩
    have hi' : i < k := by simpa using hi
    have hgi : (g k).val ⟨i, hi'⟩ = (g (i + 1)).val (Fin.last i) := by
      have h : (g k).val ((Fin.last i).castLE hi') = (g (i + 1)).val (Fin.last i) :=
        congrFun (congrArg Subtype.val (hg hi')) (Fin.last i)
      rwa [Fin.castLE_mk] at h
    constructor
    · rintro ⟨_, hij⟩
      obtain ⟨rfl, rfl⟩ := L2.pair_inj_nat.mp hij
      exact (congrArg (L2.SeqAt s i ·.val) hgi).mp (hsAgree ⟨i, hi'⟩)
    · intro hsij
      exact ⟨i, congrArg (L2.pair i)
        ((hsCode.seqAt_unique_nat hsij (hsAgree ⟨i, hi'⟩)).trans (congrArg Fin.val hgi))⟩
  -- Every value of `f` lies in `{0, 1}`.
  · intro i _ ⟨_, hij⟩
    obtain ⟨rfl, rfl⟩ := L2.pair_inj_nat.mp hij
    have hlt : fVal i < 2 := ((g (i + 1)).val (Fin.last i)).isLt
    simp only [L2.zero_eq, L2.one_eq]
    omega

/-- The standard model `(ℕ, P(ℕ))` satisfies `WKL₀`. -/
theorem stdModel_models_WKL0 : stdModel ⊨ WKL0 :=
  models_WKL0_iff.mpr ⟨stdModel_models_RCA0, stdModel.satisfies_WKL.mp stdModel_models_WKL⟩

private def allZeroBinTree : Set ℕ :=
  {s : ℕ | ∃ k : ℕ, L2.IsBinarySeqCode s k ∧ ∀ i < k, L2.SeqAt s i 0}

private theorem mem_allZeroBinTree_iff (s : ℕ) :
    s ∈ allZeroBinTree ↔ ∃ k : ℕ, L2.IsBinarySeqCode s k ∧ ∀ i < k, L2.SeqAt s i 0 :=
  Set.mem_ofPred

private theorem isInfiniteBinaryTree_allZeroBinTree {M : SecondOrder.Model ℕ}
    (hmem : allZeroBinTree ∈ M.sets) :
    (⟨allZeroBinTree, hmem⟩ : CodedSet M).IsInfiniteBinaryTree := by
  simp only [CodedSet.isInfiniteBinaryTree_iff, CodedSet.isBinaryTree_iff, CodedSet.mem_mk,
    mem_allZeroBinTree_iff]
  refine ⟨⟨fun s hs => ?_, fun s t ht hpref => ?_⟩, fun k => ?_⟩
  · obtain ⟨k, hbin, -⟩ := hs; exact ⟨k, hbin⟩
  · rw [L2.isSeqPrefix_iff] at hpref
    obtain ⟨l₁, _, l₂, _, hsCode, htCode, hle, hagree⟩ := hpref
    obtain ⟨k₂, htBin, htZero⟩ := ht
    rw [L2.isBinarySeqCode_iff] at htBin
    have hk₂ : l₂ = k₂ := htCode.len_unique_nat htBin.1
    have hsZero : ∀ i < l₁, L2.SeqAt s i 0 := fun i hi =>
      (hagree i (by simpa using hi) 0 (by simp)).mpr
        (htZero i (lt_of_lt_of_le hi (hk₂ ▸ by simpa using hle)))
    exact ⟨l₁, (L2.isBinarySeqCode_iff ..).mpr ⟨hsCode, fun i hi _ _ hsij =>
      Or.inl (by simpa using hsCode.seqAt_unique_nat hsij (hsZero i (by simpa using hi)))⟩, hsZero⟩
  · obtain ⟨s, hsCode, hseqAt⟩ := L2.exists_isSeqCode_of_fin k fun _ => 0
    have hbin : L2.IsBinarySeqCode s k := (L2.isBinarySeqCode_iff ..).mpr
      ⟨hsCode, fun _ _ _ _ hsij => Or.inl (by simpa using ((hseqAt _ _).mp hsij).2)⟩
    exact ⟨s, ⟨k, hbin, fun i hi => (hseqAt i 0).mpr ⟨hi, rfl⟩⟩, hbin⟩

/-- Any canonical sequence code `s` of the length-2 zero sequence decomposes as
`L2.pair k (L2.pair m n)` with `5 ≤ L2.pair m n`. -/
private theorem exists_pair_ge_five_of_seqCode_two_zeros {s : ℕ} (hs : L2.IsSeqCode s 2)
    (h00 : L2.SeqAt s 0 0) (h10 : L2.SeqAt s 1 0) :
    ∃ k m n : ℕ, s = L2.pair k (L2.pair m n) ∧ 5 ≤ L2.pair m n := by
  rw [L2.seqAt_iff] at h10
  obtain ⟨k, hk, m, hm, n, hn, hc, hbm10⟩ := h10
  have hk_gt : 1 < k := by
    have h2 : L2.pair 1 0 < k := (L2.lt_iff ..).mp hbm10.lt
    simp [L2.pair_eq] at h2; omega
  -- Both `β`-parameters `m` and `n` must be positive to exclude `L2.pair 0 1 = 1`.
  have hnot_beta1 : ¬ L2.BetaMem k m n 1 := fun hbm1 => by
    have h01 : L2.SeqAt s 0 1 := (L2.seqAt_iff ..).mpr
      ⟨k, hk, m, hm, n, hn, hc, by simpa [L2.pair_eq] using hbm1⟩
    have := hs.seqAt_unique_nat h00 h01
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
  have hpair_ge : 5 ≤ L2.pair m n := by
    rw [L2.pair_eq]
    have hsq : 4 ≤ (m + n) * (m + n) :=
      Nat.mul_le_mul (show 2 ≤ m + n by omega) (show 2 ≤ m + n by omega)
    omega
  exact ⟨k, m, n, ((L2.isCanonBeta_iff ..).mp hc).1, hpair_ge⟩

/-- There is an `ω`-model that does not satisfy Weak König's Lemma `WKL`. -/
theorem exists_not_models_WKL_omegaModel :
    ∃ (S : Set (Set ℕ)) (hS : S.Nonempty), ¬ omegaModel S hS ⊨ WKL := by
  refine ⟨{allZeroBinTree}, Set.singleton_nonempty allZeroBinTree, fun h => ?_⟩
  let M := omegaModel {allZeroBinTree} (Set.singleton_nonempty allZeroBinTree)
  let T : CodedSet M := ⟨allZeroBinTree, (mem_sets_omegaModel ..).mpr (Set.mem_singleton _)⟩
  have hWKL := M.satisfies_WKL.mp h
  rw [Model.modelsWKL_iff] at hWKL
  obtain ⟨f, hf⟩ := hWKL T (isInfiniteBinaryTree_allZeroBinTree T.mem_sets)
  rw [CodedSet.isPath_iff, CodedSet.isNatPath_iff] at hf
  have hfT : (f : Set ℕ) = allZeroBinTree :=
    Set.mem_singleton_iff.mp ((mem_sets_omegaModel ..).mp f.coe_mem_sets)
  obtain ⟨s₂, hs₂T, hs₂Code, -⟩ := hf.1.2 2
  have hs₂_mem : s₂ ∈ allZeroBinTree := (CodedSet.mem_mk _ s₂).mp hs₂T
  have hs₂f : s₂ ∈ f := SetLike.mem_coe.mp (hfT.symm ▸ hs₂_mem)
  obtain ⟨k₂, hs₂Bin, hs₂Zero⟩ := (mem_allZeroBinTree_iff s₂).mp hs₂_mem
  rw [L2.isBinarySeqCode_iff] at hs₂Bin
  have hk₂_eq : k₂ = 2 := hs₂Bin.1.len_unique_nat hs₂Code
  -- `s₂ = L2.pair k (L2.pair m n) ∈ f` forces a binary-path entry `L2.pair m n ≥ 5`.
  obtain ⟨k, m, n, hs₂_eq, hpair_ge⟩ := exists_pair_ge_five_of_seqCode_two_zeros hs₂Code
    (hs₂Zero 0 (by omega)) (hs₂Zero 1 (by omega))
  have h1_eq : (1 : ℕ) = L2.one := by simp
  rcases hf.2 k (L2.pair m n) (hs₂_eq ▸ hs₂f) with h0 | h1
  · simp at h0; omega
  · rw [← h1_eq] at h1; omega

end WKL

end TauCeti.SecondOrderArithmetic
