/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Free
public import TauCeti.RingTheory.GradedAlgebra.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Coinvariants and Coxeter length

Products of the polynomial divided differences expand as linear combinations of the group action
over the fraction field of the symmetric algebra. The group element spelled by a reduced word
occurs with nonzero coefficient, and all other terms have smaller Coxeter length.

When the longest length is the top coinvariant degree and that piece is one-dimensional,
operators of that length are determined by their action on a single homogeneous lift. The
leading coefficient therefore detects which words of that length spell the longest element.
Composing words for complementary elements gives a diagonal test in each degree. The divided
differences preserve the Hilbert ideal, so the test gives a basis of the quotient.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  Chapter 3.
-/

public section

noncomputable section

namespace Representation

open CoxeterSystem TauCeti.GradedAlgebra TauCeti.SymmetricAlgebra

variable {K G M B : Type*} [Field K] [Group G] [AddCommGroup M] [Module K M]
  {m : CoxeterMatrix B} (cs : CoxeterSystem m G) (ρ : Representation K G M)
  (a : B → M)
  (ha : ∀ i, a i ≠ 0)
  (hsub : ∀ i x, x - ρ (cs.simple i) x ∈ K ∙ a i)

local notation "S" => SymmetricAlgebra K M
local notation "F" => FractionRing (SymmetricAlgebra K M)

private def actionInFractionRing (u : G) : S →ₐ[K] F :=
  (IsScalarTower.toAlgHom K S F).comp (SymmetricAlgebra.map K (ρ u))

private def wordDividedDifference (l : List B) : Module.End ρ.symmetricAlgebraInvariants S :=
  (l.map fun i ↦ ρ.symmetricAlgebraDividedDifference (cs.simple i) (a i) (hsub i)
    (SymmetricAlgebra.isLeftRegular_ι (ha i))).prod

open Classical in
private def wordCoefficient : List B → G → G → F
  | [], u, v => if v = u then 1 else 0
  | i :: l, u, v =>
    (wordCoefficient l u v - wordCoefficient l (u * cs.simple i) v) /
      actionInFractionRing ρ u (SymmetricAlgebra.ι K M (a i))

private lemma actionInFractionRing_apply (u : G) (p : S) :
    actionInFractionRing ρ u p = algebraMap S F (ρ.symmetricAlgebra u p) := by
  rw [actionInFractionRing, AlgHom.comp_apply, symmetricAlgebra_apply]
  rfl

include ha in
private lemma actionInFractionRing_ι_ne_zero (u : G) (i : B) :
    actionInFractionRing ρ u (SymmetricAlgebra.ι K M (a i)) ≠ 0 := by
  rw [actionInFractionRing_apply, symmetricAlgebra_apply, SymmetricAlgebra.map_apply_ι]
  exact (map_ne_zero_iff _ (IsFractionRing.injective S F)).2
    ((map_ne_zero_iff _ (SymmetricAlgebra.ι_injective K M)).2
      (fun h ↦ ha i ((ρ.apply_bijective u).injective (h.trans (map_zero _).symm))))

private lemma wordCoefficient_eq_zero (l : List B) (u v : G)
    (hlen : l.length ≤ cs.length (u⁻¹ * v)) (hne : v ≠ u * cs.wordProd l) :
    wordCoefficient cs ρ a l u v = 0 := by
  induction l generalizing u with
  | nil => simpa [wordCoefficient] using hne
  | cons i l ih =>
    have hlength := cs.length_le_length_mul_add_left (cs.simple i) (u⁻¹ * v)
    have hlength' : cs.length (u⁻¹ * v) ≤
        cs.length ((u * cs.simple i)⁻¹ * v) + 1 := by
      simpa [mul_inv_rev, mul_assoc] using hlength
    rw [List.length_cons] at hlen
    rw [wordCoefficient, ih _ (by omega), ih _ (by omega)]
    · simp
    · simpa [wordProd_cons, mul_assoc] using hne
    · intro h
      rw [h, inv_mul_cancel_left] at hlen
      exact (Nat.not_succ_le_self _) (hlen.trans (cs.length_wordProd_le l))

include ha in
private lemma wordCoefficient_wordProd_ne_zero {l : List B} (hl : cs.IsReduced l) (u : G) :
    wordCoefficient cs ρ a l u (u * cs.wordProd l) ≠ 0 := by
  induction l generalizing u with
  | nil => simp [wordCoefficient]
  | cons i l ih =>
    have hlen : cs.length (cs.wordProd (i :: l)) = l.length + 1 := hl.eq
    have hlt : cs.wordProd (i :: l) ≠ cs.wordProd l := by
      intro h
      rw [h] at hlen
      have := cs.length_wordProd_le l
      omega
    have hzero := wordCoefficient_eq_zero cs ρ a l u (u * cs.wordProd (i :: l))
      (by rw [inv_mul_cancel_left, hlen]; omega)
      (fun h ↦ hlt (mul_left_cancel h))
    have htail : cs.IsReduced l := by simpa using hl.drop 1
    rw [wordCoefficient, hzero, zero_sub, wordProd_cons, ← mul_assoc]
    exact div_ne_zero (neg_ne_zero.mpr (ih htail (u * cs.simple i)))
      (actionInFractionRing_ι_ne_zero ρ a ha u i)

private lemma actionInFractionRing_wordDividedDifference [Fintype G] (l : List B) (u : G) (p : S) :
    actionInFractionRing ρ u (wordDividedDifference cs ρ a ha hsub l p) =
      ∑ v, wordCoefficient cs ρ a l u v * actionInFractionRing ρ v p := by
  classical
  induction l generalizing u with
  | nil => simp [wordDividedDifference, wordCoefficient]
  | cons i l ih =>
    have h := congrArg (actionInFractionRing ρ u)
      (SymmetricAlgebra.ι_mul_dividedDifference (σ := ρ (cs.simple i))
        (hσ := hsub i) (hℓ := SymmetricAlgebra.isLeftRegular_ι (ha i))
        (wordDividedDifference cs ρ a ha hsub l p))
    simp only [map_mul, map_sub] at h
    have hcomp (q : S) :
        actionInFractionRing ρ u (SymmetricAlgebra.map K (ρ (cs.simple i)) q) =
          actionInFractionRing ρ (u * cs.simple i) q := by
      simp only [actionInFractionRing_apply, ← symmetricAlgebra_apply, map_mul, mul_apply_eq_comp]
    rw [hcomp, ih, ih] at h
    have hsum :
        (∑ v, wordCoefficient cs ρ a (i :: l) u v * actionInFractionRing ρ v p) =
          ((∑ v, wordCoefficient cs ρ a l u v * actionInFractionRing ρ v p) -
           (∑ v, wordCoefficient cs ρ a l (u * cs.simple i) v * actionInFractionRing ρ v p)) /
            actionInFractionRing ρ u (SymmetricAlgebra.ι K M (a i)) := by
      simp only [wordCoefficient, div_mul_eq_mul_div, sub_mul, ← Finset.sum_sub_distrib]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [hsum]
    apply (eq_div_iff (actionInFractionRing_ι_ne_zero ρ a ha u i)).2
    rw [mul_comm]
    simpa only [wordDividedDifference, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      symmetricAlgebraDividedDifference_apply] using h

private lemma actionCoefficient_ext [Fintype G] (hρ : Function.Injective ρ) {c d : G → F}
    (h : ∀ p : S, ∑ v, c v * actionInFractionRing ρ v p =
        ∑ v, d v * actionInFractionRing ρ v p) : c = d := by
  have hinj : Function.Injective (actionInFractionRing ρ) := by
    intro u v huv
    apply hρ
    ext x
    have h := DFunLike.congr_fun huv (SymmetricAlgebra.ι K M x)
    apply SymmetricAlgebra.ι_injective K M
    apply IsFractionRing.injective S F
    simpa only [actionInFractionRing_apply, symmetricAlgebra_apply,
      SymmetricAlgebra.map_apply_ι] using h
  have hli := (linearIndependent_algHom_toLinearMap K S F).comp _ hinj
  apply (linearIndependent_iff_injective_fintypeLinearCombination.mp hli)
  ext p
  simpa [Fintype.linearCombination_apply, smul_eq_mul] using h p

variable [Finite G]

private lemma wordDividedDifference_ne_zero (hρ : Function.Injective ρ)
    {l : List B} (hl : cs.IsReduced l) :
    wordDividedDifference cs ρ a ha hsub l ≠ 0 := by
  let := Fintype.ofFinite G
  intro h
  have hc := actionCoefficient_ext ρ hρ (c := wordCoefficient cs ρ a l 1) (d := 0) fun p ↦ by
    rw [← actionInFractionRing_wordDividedDifference cs ρ a ha hsub, h]
    simp
  exact wordCoefficient_wordProd_ne_zero cs ρ a ha hl 1 (congrFun hc _)

omit [Finite G] in
private lemma wordDividedDifference_mem (l : List B) {n : ℕ} {p : S}
    (hp : p ∈ homogeneousSubmodule K M (l.length + n)) :
    wordDividedDifference cs ρ a ha hsub l p ∈ homogeneousSubmodule K M n := by
  induction l generalizing n with
  | nil => simpa [wordDividedDifference] using hp
  | cons i l ih =>
    have hp' : p ∈ homogeneousSubmodule K M (l.length + (n + 1)) := by
      simpa only [List.length_cons, Nat.add_right_comm l.length 1 n, Nat.add_assoc] using hp
    simp only [wordDividedDifference, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      symmetricAlgebraDividedDifference_apply]
    exact SymmetricAlgebra.dividedDifference_mem_homogeneousSubmodule (ih hp')

omit [Finite G] in
private lemma wordDividedDifference_apply_eq_zero (l : List B) {n : ℕ} {p : S}
    (hp : p ∈ homogeneousSubmodule K M n) (hn : n < l.length) :
    wordDividedDifference cs ρ a ha hsub l p = 0 := by
  induction l with
  | nil => simp at hn
  | cons i l ih =>
    rw [List.length_cons] at hn
    have hcons : wordDividedDifference cs ρ a ha hsub (i :: l) =
        ρ.symmetricAlgebraDividedDifference (cs.simple i) (a i) (hsub i)
          (SymmetricAlgebra.isLeftRegular_ι (ha i)) * wordDividedDifference cs ρ a ha hsub l := rfl
    rw [hcons, mul_apply_eq_comp]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | rfl
    · exact (congrArg _ (ih h)).trans (map_zero _)
    · have hdeg := wordDividedDifference_mem cs ρ a ha hsub l (n := 0) (by simpa using hp)
      have hc : algebraMap K S (homogeneousSubmoduleZeroEquiv K M ⟨_, hdeg⟩) =
          wordDividedDifference cs ρ a ha hsub l p :=
        algebraMap_homogeneousSubmoduleZeroEquiv_apply K M ⟨_, hdeg⟩
      rw [← hc, symmetricAlgebraDividedDifference_apply,
        SymmetricAlgebra.dividedDifference_algebraMap]

local notation "A" => ρ.symmetricAlgebraInvariants
local notation "I" => ρ.symmetricAlgebraHilbertIdeal
local notation "C" => S ⧸ I
local notation "piece" => quotientPiece (homogeneousSubmodule K M) I

private lemma wordCoefficient_eq_mul_of_eq_smul (hρ : Function.Injective ρ) {l k : List B}
    (c : K) (h : wordDividedDifference cs ρ a ha hsub l =
      algebraMap K A c • wordDividedDifference cs ρ a ha hsub k) :
    wordCoefficient cs ρ a l 1 =
      fun v ↦ algebraMap K F c * wordCoefficient cs ρ a k 1 v := by
  let := Fintype.ofFinite G
  apply actionCoefficient_ext ρ hρ
  intro p
  simp only [mul_assoc, ← Finset.mul_sum,
    ← actionInFractionRing_wordDividedDifference cs ρ a ha hsub]
  rw [h, LinearMap.smul_apply, Subalgebra.smul_def, Subalgebra.coe_algebraMap, smul_eq_mul, map_mul,
    AlgHom.commutes]

section FiniteDimensional

variable [Module.Finite K M]
  [Module.Flat ρ.symmetricAlgebraInvariants (SymmetricAlgebra K M)]

omit [Module.Flat ρ.symmetricAlgebraInvariants (SymmetricAlgebra K M)] in
private lemma degree_le_of_basis {J : Type*} (v : J → C) (hv : LinearIndependent K v) {N : ℕ}
    (hhigh : ∀ n > N, Module.finrank K (piece n) = 0)
    {d : J → ℕ} (hgrade : ∀ i, v i ∈ piece (d i)) (i : J) : d i ≤ N := by
  by_contra! hi
  have := (Module.finrank_zero_iff (R := K) (M := piece (d i))).1 (hhigh _ hi)
  exact hv.ne_zero i (congrArg Subtype.val (Subsingleton.elim (⟨v i, hgrade i⟩ : piece (d i)) 0))

omit [Finite G] [Module.Finite K M]
  [Module.Flat ρ.symmetricAlgebraInvariants (SymmetricAlgebra K M)] in
private lemma eq_of_degree_eq_top {J : Type*} (v : J → C) (hv : LinearIndependent K v)
    {N : ℕ} (htop : Module.finrank K (piece N) = 1) {i j : J}
    (hi : v i ∈ piece N) (hj : v j ∈ piece N) : i = j := by
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨v j, hj⟩ : piece N)
      (fun h ↦ hv.ne_zero j (congrArg Subtype.val h))).1 htop ⟨v i, hi⟩
  exact hv.eq_of_smul_apply_eq_smul_apply 1 r i j one_ne_zero
    (by simpa using congrArg Subtype.val hr.symm)

private lemma exists_top_basis_vector (hρ : Function.Injective ρ)
    {N : ℕ} (htop : Module.finrank K (piece N) = 1)
    (hhigh : ∀ n > N, Module.finrank K (piece n) = 0)
    {k : List B} (hk : cs.IsReduced k) (hkN : k.length = N) :
    ∃ p ∈ homogeneousSubmodule K M N, ∀ l : List B, l.length = N →
      (wordDividedDifference cs ρ a ha hsub l p ≠ 0 ↔
        wordCoefficient cs ρ a l 1 (cs.wordProd k) ≠ 0) := by
  obtain ⟨t, b, v, hb, hmk⟩ := ρ.exists_basis_quotient_mk_eq_of_flat
  choose d hd using hb
  have hgrade (i : t) : v i ∈ piece (d i) := hmk i ▸ mk_mem_quotientPiece _ _ (hd i)
  have hle := degree_le_of_basis ρ v v.linearIndependent hhigh hgrade
  obtain ⟨j, hj⟩ : ∃ j, wordDividedDifference cs ρ a ha hsub k (b j) ≠ 0 := by
    by_contra! h
    exact wordDividedDifference_ne_zero cs ρ a ha hsub hρ hk (b.ext h)
  have hdj : d j = N := by
    by_contra h
    exact hj (wordDividedDifference_apply_eq_zero cs ρ a ha hsub k (hd j) (by have := hle j; omega))
  have hnot (i : t) (hi : i ≠ j) : d i < N := by
    apply lt_of_le_of_ne (hle i)
    intro h
    exact hi (eq_of_degree_eq_top ρ v v.linearIndependent htop (h ▸ hgrade i) (hdj ▸ hgrade j))
  refine ⟨b j, hdj ▸ hd j, fun l hl ↦ ?_⟩
  have hconst (k' : List B) (hk' : k'.length = N) :
      ∃ c : K, algebraMap K S c = wordDividedDifference cs ρ a ha hsub k' (b j) := by
    have hmem := wordDividedDifference_mem cs ρ a ha hsub k' (n := 0)
      (by simpa [hk', hdj] using hd j)
    exact ⟨_, algebraMap_homogeneousSubmoduleZeroEquiv_apply K M ⟨_, hmem⟩⟩
  obtain ⟨c, hc⟩ := hconst l hl
  obtain ⟨e, he⟩ := hconst k hkN
  have he0 : e ≠ 0 := by rintro rfl; exact hj (by simpa using he.symm)
  -- Both operators vanish on all other basis vectors and have scalar values on the top lift.
  have hprop : wordDividedDifference cs ρ a ha hsub l =
      algebraMap K A (c / e) • wordDividedDifference cs ρ a ha hsub k := by
    apply b.ext
    intro i
    by_cases hi : i = j
    · subst i
      rw [LinearMap.smul_apply, Subalgebra.smul_def, Subalgebra.coe_algebraMap, ← hc, ← he,
        smul_eq_mul, ← map_mul, div_mul_cancel₀ _ he0]
    · rw [LinearMap.smul_apply,
        wordDividedDifference_apply_eq_zero cs ρ a ha hsub l (hd i) (hl ▸ hnot i hi),
        wordDividedDifference_apply_eq_zero cs ρ a ha hsub k (hd i) (hkN ▸ hnot i hi), smul_zero]
  have hcoeff := congrFun (wordCoefficient_eq_mul_of_eq_smul cs ρ a ha hsub hρ (c / e) hprop)
    (cs.wordProd k)
  rw [hcoeff, mul_ne_zero_iff, and_iff_left]
  · rw [← hc, map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K S),
      map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K F), div_ne_zero_iff, and_iff_left he0]
  · simpa using wordCoefficient_wordProd_ne_zero cs ρ a ha hk 1

omit [Finite G] [Module.Finite K M]
  [Module.Flat ρ.symmetricAlgebraInvariants (SymmetricAlgebra K M)] in
private lemma wordDividedDifference_apply_append (l k : List B) (p : S) :
    wordDividedDifference cs ρ a ha hsub (l ++ k) p =
      wordDividedDifference cs ρ a ha hsub l (wordDividedDifference cs ρ a ha hsub k p) := by
  simp [wordDividedDifference, mul_apply_eq_comp]

omit [Finite G] [Module.Finite K M]
  [Module.Flat ρ.symmetricAlgebraInvariants (SymmetricAlgebra K M)] in
private lemma linearIndependent_quotient_of_wordDividedDifference (l : G → List B)
    (hlen : ∀ w, (l w).length = cs.length w)
    (p : G → S) (hp : ∀ w, p w ∈ homogeneousSubmodule K M (cs.length w))
    (htest : ∀ v w, cs.length v = cs.length w →
      (wordDividedDifference cs ρ a ha hsub (l v) (p w) ≠ 0 ↔ v = w)) :
    LinearIndependent K (fun w ↦ Ideal.Quotient.mk I (p w)) := by
  classical
  refine linearIndependent_iff'.2 fun s c hsum w hw ↦ ?_
  by_contra hwc
  -- Testing the largest degree present in the relation eliminates all smaller degrees.
  let t := s.filter fun v ↦ c v ≠ 0
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image t cs.length
    ⟨w, Finset.mem_filter.mpr ⟨hw, hwc⟩⟩
  have hmem : ∑ u ∈ s, c u • p u ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have heq := map_sum (Ideal.Quotient.mkₐ K I).toLinearMap (fun u ↦ c u • p u) s
    rw [← Ideal.Quotient.mkₐ_eq_mk K I]
    simpa only [AlgHom.toLinearMap_apply, map_smul, Ideal.Quotient.mkₐ_eq_mk] using heq.trans hsum
  have hD := ρ.apply_mem_symmetricAlgebraHilbertIdeal
    (wordDividedDifference cs ρ a ha hsub (l v)) hmem
  have hsum' : ∑ u ∈ s, c u • wordDividedDifference cs ρ a ha hsub (l v) (p u) ∈ I := by
    let D := (wordDividedDifference cs ρ a ha hsub (l v)).restrictScalars K
    have heq := map_sum D (fun u ↦ c u • p u) s
    simp only [map_smul, D, LinearMap.restrictScalars_apply] at heq
    rwa [← heq]
  rw [Finset.sum_eq_single v] at hsum'
  · have hvdeg : wordDividedDifference cs ρ a ha hsub (l v) (p v) ∈
        homogeneousSubmodule K M 0 :=
      wordDividedDifference_mem cs ρ a ha hsub (l v) (n := 0) (by simpa [hlen] using hp v)
    have hzero := mem_irrelevant_iff_algebraMapInv_eq_zero.1
      (ρ.symmetricAlgebraHilbertIdeal_le_irrelevant hsum')
    obtain ⟨r, hr⟩ : ∃ r, algebraMap K S r =
        c v • wordDividedDifference cs ρ a ha hsub (l v) (p v) :=
      ⟨_, algebraMap_homogeneousSubmoduleZeroEquiv_apply K M ⟨_, Submodule.smul_mem _ _ hvdeg⟩⟩
    rw [← hr, AlgHom.commutes, Algebra.algebraMap_self_apply] at hzero
    have hz := hr.symm.trans (by rw [hzero, map_zero])
    exact (smul_ne_zero (Finset.mem_filter.mp hv).2 ((htest v v rfl).2 rfl)) hz
  · intro u hu huv
    by_cases hcu : c u = 0
    · simp [hcu]
    have hlu := hmax u (Finset.mem_filter.mpr ⟨hu, hcu⟩)
    rcases lt_or_eq_of_le hlu with hlt | heq
    · simp [wordDividedDifference_apply_eq_zero cs ρ a ha hsub (l v) (hp u) (by rwa [hlen])]
    · have hn := (not_congr (htest v u heq.symm)).2 (Ne.symm huv)
      rw [not_ne_iff] at hn
      rw [hn, smul_zero]
  · exact fun hv' ↦ (hv' (Finset.mem_filter.mp hv).1).elim

omit ha in
include hsub in
/-- A faithful representation of a finite Coxeter group with polynomial simple divided
differences has a coinvariant basis in degrees given by Coxeter length, provided the symmetric
algebra is flat over its invariants and its coinvariant algebra has a one-dimensional top piece
in the length of the longest element. The basis is obtained by applying divided differences to a
single lift of the top piece. -/
theorem _root_.CoxeterSystem.exists_homogeneous_basis_coinvariantAlgebra_of_isLongest
    (hρ : Function.Injective ρ)
    {w₀ : G} (hw₀ : cs.IsLongest w₀)
    (htop : Module.finrank K (piece (cs.length w₀)) = 1)
    (hhigh : ∀ n > cs.length w₀, Module.finrank K (piece n) = 0) :
    ∃ b : Module.Basis G K C, ∀ w, b w ∈ piece (cs.length w) := by
  classical
  let := Fintype.ofFinite G
  have ha (i : B) : a i ≠ 0 := by
    intro hzero
    have hs : cs.simple i = 1 := hρ (by
      ext x
      have hx := hsub i x
      rw [hzero, Submodule.span_zero_singleton, Submodule.mem_bot, sub_eq_zero] at hx
      simpa using hx.symm)
    simpa [hs] using cs.length_simple i
  choose l hl hword using cs.exists_isReduced
  have hlen (w : G) : (l w).length = cs.length w :=
    (hl w).eq.symm.trans (congrArg cs.length (hword w).symm)
  obtain ⟨q, hq, htopword⟩ :=
    exists_top_basis_vector cs ρ a ha hsub hρ htop hhigh (hl w₀) (hlen w₀)
  let p (w : G) := wordDividedDifference cs ρ a ha hsub (l (w⁻¹ * w₀)) q
  have hcomp (w : G) := hw₀.length_mul_add_length w⁻¹
  simp only [cs.length_inv] at hcomp
  have hp (w : G) : p w ∈ homogeneousSubmodule K M (cs.length w) := by
    exact wordDividedDifference_mem cs ρ a ha hsub _ (by simpa [hlen, hcomp w] using hq)
  have htest (v w : G) (heq : cs.length v = cs.length w) :
      wordDividedDifference cs ρ a ha hsub (l v) (p w) ≠ 0 ↔ v = w := by
    let k := l v ++ l (w⁻¹ * w₀)
    have hk : k.length = cs.length w₀ := by
      simp only [k, List.length_append, hlen, heq, add_comm (cs.length w), hcomp w]
    have hkw : cs.wordProd k = v * (w⁻¹ * w₀) := by simp [k, wordProd_append, ← hword]
    rw [← wordDividedDifference_apply_append cs ρ a ha hsub (l v) (l (w⁻¹ * w₀)) q,
      htopword k hk, ← hword w₀]
    constructor
    · intro hn
      have hwk : cs.wordProd k = w₀ := by
        by_contra h
        exact hn (wordCoefficient_eq_zero cs ρ a k 1 w₀ (by simp [hk]) (by simpa [eq_comm] using h))
      simpa [hkw, ← mul_assoc, mul_inv_eq_one] using hwk
    · rintro rfl
      have hwk : cs.wordProd k = w₀ := by simp [hkw]
      have hred : cs.IsReduced k := by simp only [CoxeterSystem.IsReduced, hwk, hk]
      rw [← hwk]
      simpa using wordCoefficient_wordProd_ne_zero cs ρ a ha hred 1
  have hli := linearIndependent_quotient_of_wordDividedDifference cs ρ a ha hsub l hlen p hp htest
  have hcard : Fintype.card G = Module.finrank K C := by
    rw [ρ.finrank_quotient_symmetricAlgebraHilbertIdeal_of_flat hρ, Nat.card_eq_fintype_card]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  exact ⟨b, fun w ↦ by
    simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank] using
      mk_mem_quotientPiece (homogeneousSubmodule K M) I (hp w)⟩

end FiniteDimensional

end Representation
