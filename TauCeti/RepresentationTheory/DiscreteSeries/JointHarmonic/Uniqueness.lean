/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic
import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Polarization
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.RelativeWeight
import TauCeti.RingTheory.MvPolynomial.VectorFieldEigenvector

/-!
# Uniqueness of joint harmonics

Let the parameters `l` of the rows and `m` of the columns match
(`TauCeti.DiscreteSeries.IsMatching`). Over `ℝ` or `ℂ`, a joint harmonic for `l` and `m` is unique
up to a scalar, already among the pre-joint harmonics (`TauCeti.IsPreJointHarmonic`). The proof
uses that the gap of the matching is at least `n - n'`, where `n` is the number of rows and `n'`
the number of columns; with the rows and the columns exchanged, at least `n' - n`. The gap
`500 (n + n') ^ 3` of the block rule of unitary dual pairs satisfies both.

The proof is a weight count. The weights of a pre-joint harmonic relative to the vacuum have the
signs that the matching prescribes, so the variables of one row that occur in it have one parity
(`TauCeti/Algebra/Lie/GeneralLinear/Oscillator/Polarization.lean`), and the polarisations of the
compact raising operators kill it. At the `0`-`1` matrix of the matching, the **matching point**,
this leaves no variable that a nonzero polynomial vanishing there must depend on
(`MvPolynomial.exists_pderiv_ne_zero_and_sum_X_mul_pderiv_ne_smul`). Hence a pre-joint harmonic
does not vanish at the matching point and is determined by its value there.

The signs `s`, `t` are units of `ℤ`, as in `TauCeti.DiscreteSeries.IsMatching`; the Fock module
records them as the Booleans `decide (s a = 1)` and `decide (t c = 1)`.

## Main definitions

* `TauCeti.DiscreteSeries.matchingPoint`: the `0`-`1` matrix of the matched pairs.

## Main results

* `TauCeti.DiscreteSeries.IsMatching.eval_matchingPoint_ne_zero`: a pre-joint harmonic does not
  vanish at the matching point.
* `TauCeti.DiscreteSeries.IsMatching.exists_eq_smul_of_isPreJointHarmonic`: two pre-joint
  harmonics are proportional.
* `TauCeti.DiscreteSeries.IsMatching.exists_eq_smul_of_row_weight`,
  `TauCeti.DiscreteSeries.IsMatching.exists_eq_smul_of_column_weight`: a termwise harmonic
  polynomial killed by the compact raising operators of both sides is a multiple of the joint
  harmonic if it has the weight of the joint harmonic on one side.

## References

* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.
* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1--47.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean`, declarations
`New.FockDualPair.matchingPoint`,
`New.FockDualPair.matchingPoint_ne_zero_iff`,
`New.IsMatch.eval_matchingPoint_ne_zero`, `New.IsMatch.unique`,
`New.IsJointHarmonic.exists_eq_smul_of_row_weight` and
`New.IsJointHarmonic.exists_eq_smul_of_column_weight`; the steps of the proof are from
`New.IsMatch.isEigenDirection_of_polarisation`,
`New.IsMatch.isEigenDirection_of_swap_polarisation`,
`New.DiscreteSeries.polarisation_eq_zero_of_isCompactPrimitive` and
`New.DiscreteSeries.polarisation_self_eq_smul_of_isCompactPrimitive`. There the Fock space is over
`ℂ`.
-/

public section

namespace TauCeti

open Finset Fintype MvPolynomial Matrix DiscreteSeries

variable {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  {gap : ℕ} {s : I → ℤˣ} {t : I' → ℤˣ} {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}
  {K : Type*} [RCLike K] {P Q Φ : MvPolynomial (I × I') K}

/-- For rows `a`, `b` of one sign with `a` further out than `b` in the direction `u`, the
polarisation from `b` to `a` over the variables of sign `u` kills `P`. -/
private theorem sum_row_eq_zero (hl : l.Injective)
    (hP : ∀ a b, decide (s a = 1) = decide (s b = 1) → l b < l a →
      fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) (single a b 1) P = 0)
    (h_lap : ∀ c d, decide (t c = 1) ≠ decide (t d = 1) →
      fockColLower K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) c d P = 0)
    (u : ℤˣ) {a b : I} (hab : s a = s b) (hlt : (u : ℤ) * l b < u * l a) :
    ∑ c with s b * t c = u, X (a, c) * pderiv (b, c) P = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa [decide_eq_decide, ← Int.units_eq_iff_mul_eq_one, hab] using
      (sum_X_mul_pderiv_eq_zero_of_lt hl hP h_lap (a := a) (b := b) (by simp [hab])
        (by simpa using hlt)).1
  · simpa [decide_eq_decide, ← Int.units_ne_iff_mul_eq_neg_one, hab] using
      (sum_X_mul_pderiv_eq_zero_of_lt hl hP h_lap (a := b) (b := a) (by simp [hab])
        (by simpa using hlt)).2

/-- The same for columns `d`, `c`, by exchanging the rows and the columns. -/
private theorem sum_col_eq_zero (hm : m.Injective)
    (hP : ∀ c d, decide (t c = 1) = decide (t d = 1) → m d < m c →
      fockColHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) (single c d 1) P = 0)
    (h_lap : ∀ a b, decide (s a = 1) ≠ decide (s b = 1) →
      fockRowLower K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) a b P = 0)
    (u : ℤˣ) {c d : I'} (hcd : t d = t c) (hlt : (u : ℤ) * m c < u * m d) :
    ∑ a with s a * t c = u, X (a, d) * pderiv (a, c) P = 0 := by
  have hpd (a : I) (c : I') (Q : MvPolynomial (I × I') K) :
      pderiv (c, a) (rename Prod.swap Q) = rename Prod.swap (pderiv (a, c) Q) :=
    pderiv_rename Prod.swap_injective (a, c) Q
  apply rename_injective _ Prod.swap_injective
  have h := sum_row_eq_zero (s := t) (t := s) (P := rename Prod.swap P) hm
    (fun c d hcd hlt ↦ by rw [← rename_swap_fockColHom, hP c d hcd hlt, map_zero])
    (fun a b hab ↦ by
      have h := congrArg (rename Prod.swap) (h_lap a b hab)
      rw [fockRowLower_apply, map_sum, map_zero] at h
      rw [fockColLower_apply, ← h]
      exact sum_congr (filter_congr fun _ _ ↦ ne_comm) fun _ _ ↦ by rw [hpd, hpd]) u hcd hlt
  simpa [map_sum, hpd, mul_comm] using h

/-- If the relative weight of the row `a` has the sign `u` or vanishes, then a pre-joint harmonic
does not depend on the variables of sign `-u` of that row, and it is an eigenvector of the Euler
operator of those of sign `u`. -/
private theorem euler_row (h : IsPreJointHarmonic K (fun a ↦ decide (s a = 1))
      (fun c ↦ decide (t c = 1)) γ l m P) (hl : l.Injective) (u : ℤˣ) (a : I)
    (hu : 0 ≤ u * fockRelWeight s t γ l a) :
    (∀ c, s a * t c = -u → pderiv (a, c) P = 0) ∧
      ∑ c with s a * t c = u, X (a, c) * pderiv (a, c) P =
        ((u * fockRelWeight s t γ l a : ℤ) : K) • P := by
  have hcard : (#{c | s a = t c} : K) + #{c | s a ≠ t c} = card I' := by
    exact_mod_cast card_filter_add_card_filter_not (s := univ) (fun c ↦ s a = t c)
  have hw : (lowestKType (fun a ↦ decide (s a = 1)) l a : K) - γ + card I' / 2 =
      ((#{c | decide (s a = 1) = decide (t c = 1)} : K) -
        #{c | decide (s a = 1) ≠ decide (t c = 1)}) / 2 + ((fockRelWeight s t γ l a : ℝ) : K) := by
    simp only [lowestKType_def, fockRelWeight_def, ne_eq, decide_eq_decide,
      Int.units_eq_one_iff_eq_one_iff_eq] at hcard ⊢
    push_cast
    rw [← hcard]
    ring
  have hE := sum_X_mul_pderiv_eq_sum_X_mul_pderiv_add_smul (a := a) (P := P)
    (by rw [h.isKHighest_fockRowHom.map_single_self_apply, hw])
  simp only [ne_eq, decide_eq_decide, Int.units_eq_one_iff_eq_one_iff_eq] at hE
  rcases Int.units_eq_one_or u with rfl | rfl
  · have h0 (c : I') (hc : ¬s a = t c) : pderiv (a, c) P = 0 :=
      pderiv_eq_zero_of_not_isEvenPair hl h.isKHighest_fockRowHom h.fockColLower_eq_zero
        (k := fockRelWeight s t γ l a) (by simpa using hu) hw
        (by simpa [isEvenPair_iff, decide_eq_decide] using hc)
    refine ⟨fun c hc ↦ h0 c ((Int.units_ne_iff_mul_eq_neg_one _ _).2 hc), ?_⟩
    rw [Finset.sum_eq_zero (s := {c | ¬s a = t c}) fun c hc ↦ by
      rw [h0 c (mem_filter.1 hc).2, mul_zero]] at hE
    simpa [← Int.units_eq_iff_mul_eq_one] using hE
  · have h0 (c : I') (hc : s a = t c) : pderiv (a, c) P = 0 :=
      pderiv_eq_zero_of_isEvenPair hl h.isKHighest_fockRowHom h.fockColLower_eq_zero
        (k := fockRelWeight s t γ l a) (by simpa using hu) hw
        (by simpa [isEvenPair_iff, decide_eq_decide] using hc)
    refine ⟨fun c hc ↦ h0 c (by simpa [← Int.units_eq_iff_mul_eq_one] using hc), ?_⟩
    rw [Finset.sum_eq_zero fun c hc ↦ by rw [h0 c (mem_filter.1 hc).2, mul_zero]] at hE
    simpa [← Int.units_ne_iff_mul_eq_neg_one, eq_neg_iff_add_eq_zero] using hE.symm

namespace DiscreteSeries

open Classical in
/-- The **matching point** of the parameters `l` of the rows and `m` of the columns: the `0`-`1`
matrix whose entry `(a, c)` is `1` when the row `a` is matched with the column `c`. As in
`TauCeti.IsJointHarmonic`, `γ` is the shift of the rows and `γ'` that of the columns. -/
noncomputable def matchingPoint {I I' : Type*} [Fintype I] [Fintype I'] (K : Type*) [Zero K] [One K]
    (s : I → ℤˣ) (t : I' → ℤˣ) (γ γ' : ℤ) (l : I → ℤ) (m : I' → ℤ) (p : I × I') : K :=
  if IsMatchedPair s t γ' γ l m p.1 p.2 then 1 else 0

omit [DecidableEq I] [DecidableEq I'] in
open Classical in
/-- The entry `(a, c)` of the matching point is `1` when `a` is matched with `c`, and `0`
otherwise. -/
theorem matchingPoint_apply {F : Type*} [Zero F] [One F] (a : I) (c : I') :
    matchingPoint F s t γ γ' l m (a, c) = if IsMatchedPair s t γ' γ l m a c then 1 else 0 :=
  (rfl)

omit [DecidableEq I] [DecidableEq I'] in
/-- The entry `(a, c)` of the matching point is nonzero exactly when `a` is matched with `c`. -/
@[simp]
theorem matchingPoint_ne_zero_iff {F : Type*} [Zero F] [One F] [NeZero (1 : F)] {a : I} {c : I'} :
    matchingPoint F s t γ γ' l m (a, c) ≠ 0 ↔ IsMatchedPair s t γ' γ l m a c := by
  simp [matchingPoint_apply]

/-- **A pre-joint harmonic does not vanish at the matching point**, the `0`-`1` matrix of the
matched pairs, when the parameters `l` of the rows and `m` of the columns match and the gap is at
least the number of rows minus the number of columns. -/
theorem IsMatching.eval_matchingPoint_ne_zero (hm : IsMatching gap s t γ' γ l m)
    (hgap : card I - card I' ≤ gap)
    (hP : IsPreJointHarmonic K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) γ l m P) :
    eval (matchingPoint K s t γ γ' l m) P ≠ 0 := by
  intro h0
  obtain ⟨⟨a, c⟩, hac, h⟩ := exists_pderiv_ne_zero_and_sum_X_mul_pderiv_ne_smul hP.ne_zero h0
  -- the terms of the polarisations, as terms of linear vector fields
  have hrow {b : I} (hb : IsMatchedPair s t γ' γ l m b c) (μ : K) :
      ∑ d with s a * t d = s a * t c, X (b, d) * pderiv (a, d) P ≠ μ • P := by
    have := h (({d | s a * t d = s a * t c} : Finset I').image
      fun d ↦ ((b, d), (a, d))) (b, c) (by simp)
      (matchingPoint_ne_zero_iff.2 hb) (fun p hp hne ↦ by
        obtain ⟨d, -, rfl⟩ := mem_image.1 hp
        by_contra hd
        obtain rfl := hb.right_eq_of_isMatchedPair hm.right.injective
          (matchingPoint_ne_zero_iff.1 hd)
        exact hne rfl) μ
    rwa [sum_image (by simp)] at this
  have hcol {d : I'} (hd : IsMatchedPair s t γ' γ l m a d) :
      ∑ b with s b * t c = s a * t c, X (b, d) * pderiv (b, c) P ≠ 0 := by
    have := h (({b | s b * t c = s a * t c} : Finset I).image
      fun b ↦ ((b, d), (b, c))) (a, d) (by simp)
      (matchingPoint_ne_zero_iff.2 hd) (fun p hp hne ↦ by
        obtain ⟨b, -, rfl⟩ := mem_image.1 hp
        by_contra hb
        obtain rfl := hd.left_eq_of_isMatchedPair hm.left.injective
          (matchingPoint_ne_zero_iff.1 hb)
        exact hne rfl) 0
    rwa [sum_image (by simp), zero_smul] at this
  have hE (u : ℤˣ) (hu : (card I' : ℤ) - card I < u * shiftedEntry γ (card I') l a) :=
    euler_row hP hm.left.injective u a (hm.symm.units_mul_fockRelWeight_nonneg a u hgap hu)
  obtain hfar | hmatch | ⟨d, hdc, hlt, hd⟩ | ⟨b, hba, hlt, hb⟩ := hm.lt_or_exists_isMatchedPair a c
  · exact hac ((hE _ hfar).1 c (neg_neg _).symm)
  · refine hrow hmatch _ (hE (s a * t c) ?_).2
    obtain ⟨heq, hlt⟩ := isMatchedPair_iff.1 hmatch
    rw [← heq, mul_comm (s a)]
    exact (le_abs_self _).trans_lt hlt
  · exact hcol hd (sum_col_eq_zero hm.right.injective hP.fockColHom_single_eq_zero
      hP.fockRowLower_eq_zero _ hdc hlt)
  · refine hrow hb 0 ?_
    rw [zero_smul]
    exact sum_row_eq_zero hm.left.injective
      (fun _ _ ↦ hP.isKHighest_fockRowHom.map_single_apply_eq_zero) hP.fockColLower_eq_zero _
      hba hlt

/-- **Uniqueness of pre-joint harmonics.** When the parameters `l` of the rows and `m` of the
columns match and the gap is at least the number of rows minus the number of columns, two pre-joint
harmonics are proportional. -/
theorem IsMatching.exists_eq_smul_of_isPreJointHarmonic (hm : IsMatching gap s t γ' γ l m)
    (hgap : card I - card I' ≤ gap)
    (hP : IsPreJointHarmonic K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) γ l m P)
    (hQ : IsPreJointHarmonic K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) γ l m Q) :
    ∃ c : K, P = c • Q := by
  refine ⟨eval (matchingPoint K s t γ γ' l m) P / eval (matchingPoint K s t γ γ' l m) Q, ?_⟩
  by_contra h
  refine hm.eval_matchingPoint_ne_zero hgap (hP.sub_smul hQ h) ?_
  rw [map_sub, smul_eval, div_mul_cancel₀ _ (hm.eval_matchingPoint_ne_zero hgap hQ), sub_self]

/-- **Uniqueness of joint harmonics, from the weight of the rows.** Let `Φ` be a joint harmonic for
matching parameters `l` of the rows and `m` of the columns. A polynomial that is termwise harmonic
for the rows and for the columns, `K`-highest for the rows of the weight of `Φ`, and killed by the
compact raising operators of the columns, is a multiple of `Φ`. The gap is assumed to be at least
the number of rows minus the number of columns. -/
theorem IsMatching.exists_eq_smul_of_row_weight (hm : IsMatching gap s t γ' γ l m)
    (hgap : card I - card I' ≤ gap)
    (hΦ : IsJointHarmonic K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) γ γ' l m Φ)
    (hrow : IsRowTermwiseHarmonic (fun a ↦ decide (s a = 1)) P)
    (hcol : IsColTermwiseHarmonic (fun c ↦ decide (t c = 1)) P)
    (hl : IsKHighest (fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)))
      (fun a ↦ decide (s a = 1)) l
      (fun a ↦ (lowestKType (fun a ↦ decide (s a = 1)) l a : K) - γ + card I' / 2) P)
    (hraise : ∀ c d, decide (t c = 1) = decide (t d = 1) → m d < m c →
      fockColHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) (single c d 1) P = 0) :
    ∃ c : K, P = c • Φ := by
  obtain rfl | h0 := eq_or_ne P 0
  · exact ⟨0, (zero_smul K Φ).symm⟩
  · exact hm.exists_eq_smul_of_isPreJointHarmonic hgap
      ⟨h0, fun _ _ ↦ hrow.fockRowLower_eq_zero _, fun _ _ ↦ hcol.fockColLower_eq_zero _, hl,
        hraise⟩ hΦ.isPreJointHarmonic

/-- **Uniqueness of joint harmonics, from the weight of the columns.** Let `Φ` be a joint harmonic
for matching parameters `l` of the rows and `m` of the columns. A polynomial that is termwise
harmonic for the rows and for the columns, `K`-highest for the columns of the weight of `Φ`, and
killed by the compact raising operators of the rows, is a multiple of `Φ`. The gap is assumed to be
at least the number of columns minus the number of rows. -/
theorem IsMatching.exists_eq_smul_of_column_weight (hm : IsMatching gap s t γ' γ l m)
    (hgap : card I' - card I ≤ gap)
    (hΦ : IsJointHarmonic K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) γ γ' l m Φ)
    (hrow : IsRowTermwiseHarmonic (fun a ↦ decide (s a = 1)) P)
    (hcol : IsColTermwiseHarmonic (fun c ↦ decide (t c = 1)) P)
    (hraise : ∀ a b, decide (s a = 1) = decide (s b = 1) → l b < l a →
      fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) (single a b 1) P = 0)
    (hh : IsKHighest (fockColHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)))
      (fun c ↦ decide (t c = 1)) m
      (fun c ↦ (lowestKType (fun c ↦ decide (t c = 1)) m c : K) - γ' + card I / 2) P) :
    ∃ c : K, P = c • Φ := by
  obtain ⟨c, hc⟩ := hm.symm.exists_eq_smul_of_row_weight hgap hΦ.rename_swap
    (isRowTermwiseHarmonic_rename_swap_iff.2 hcol) (isColTermwiseHarmonic_rename_swap_iff.2 hrow)
    (isKHighest_fockColHom_iff.1 hh) fun a b hab hlt ↦ by
      rw [← rename_swap_fockRowHom, hraise a b hab hlt, map_zero]
  exact ⟨c, rename_injective _ Prod.swap_injective (by rw [hc, map_smul])⟩

end DiscreteSeries

end TauCeti
