/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing

/-!
# Heiermann's indices of inseparability of an Eisenstein polynomial

Let `R` be a discrete valuation ring with additive valuation `v = IsDiscreteValuationRing.addVal R`
and residue characteristic `p`, and let `φ = X ^ n + c_{n-1} X ^ (n-1) + ⋯ + c_0 ∈ R[X]` be an
Eisenstein polynomial of degree `n` with `ν = v_p(n)`. When `φ` is the minimal polynomial of a
uniformizer `π` of a totally ramified extension `L/K` of degree `n` of the fraction field `K` of
`R`, the valuation of `L` is `n v` on `K`, and Heiermann's *indices of inseparability* measure how
far the coefficients of `φ` are from those of `X ^ n - π_K` with respect to the `p`-adic size of
the exponents. Writing `\bar v_p(h) = min (v_p(h), ν)` (with `\bar v_p(0) = ν`), the auxiliary
indices are

`i_j^π = min { n v(c_h) + h - n : 0 ≤ h < n, \bar v_p(h) ≤ j }`,

and the indices of inseparability are their regularizations

`i_j = min { i_{j'}^π + (j' - j) e_L : j ≤ j' ≤ ν }`,

where `e_L = n v(p)` is the valuation of `p` in `L` (infinite in equal characteristic). The
condition `\bar v_p(h) ≤ j` is written `¬ (p ^ (j + 1) ∣ h ∧ p ^ (j + 1) ∣ n)`, which also covers
`h = 0`. In the local-field setting the indices `i_0 ≥ i_1 ≥ ⋯ ≥ i_ν = 0` start at the wild
exponent `i_0 = d(L/K) - n + 1` and bound the ramification polygon of `φ` from above at the
powers of `p`, with equality at its vertices.

## Main definitions

* `TauCeti.indexOfInseparabilityAt φ j`: the auxiliary index `i_j^π`.
* `TauCeti.indexOfInseparability φ j`: the `j`-th index of inseparability `i_j`, equal to `⊤` for
  `j > ν`.

## Main results

* `TauCeti.le_indexOfInseparability_iff`, `TauCeti.indexOfInseparability_le`,
  `TauCeti.exists_indexOfInseparability_eq`: the characterizing lower and upper bounds, and the
  attainment of a finite index by one regularized term.
* `TauCeti.antitoneOn_indexOfInseparability`: `i_{j'} ≤ i_j` for `j ≤ j' ≤ ν`.
* `TauCeti.indexOfInseparability_eq_zero_iff`: for an Eisenstein polynomial of positive degree,
  `i_j = 0` exactly at `j = ν`; in particular `0 = i_ν < i_{ν-1}`.
* `TauCeti.indexOfInseparability_X_pow_sub_C`: `i_j = (ν - j) n v(p)` for `X ^ n - π`.

## References

* V. Heiermann, *De nouveaux invariants numériques pour les extensions totalement ramifiées de
  corps locaux*, J. Number Theory 59 (1996), 159–202, Definition 3.13 and Lemma 3.16.
* M. Fried, *Arithmetical properties of function fields. II. The generalized Schur problem*,
  Acta Arith. 25 (1974), 225–258.
-/

public section
noncomputable section

open Polynomial IsDiscreteValuationRing IsLocalRing

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Heiermann's **auxiliary index of inseparability** `i_j^π` of `φ : R[X]` of degree `n`:
the minimum of `n v(φ_h) + h - n` over the exponents `0 ≤ h < n` with `\bar v_p(h) ≤ j`, where
`p` is the residue characteristic, `\bar v_p(h) = min (v_p(h), v_p(n))` and `\bar v_p(0) = v_p(n)`;
the condition is written `¬ (p ^ (j + 1) ∣ h ∧ p ^ (j + 1) ∣ n)`. It is `⊤` when no exponent
qualifies. -/
def indexOfInseparabilityAt (φ : R[X]) (j : ℕ) : ℕ∞ :=
  ((Finset.range φ.natDegree).filter fun h ↦
      ¬ (ringChar (ResidueField R) ^ (j + 1) ∣ h ∧
        ringChar (ResidueField R) ^ (j + 1) ∣ φ.natDegree)).inf
    fun h ↦ φ.natDegree * addVal R (φ.coeff h) + h - φ.natDegree

/-- The `j`-th **index of inseparability** `i_j` of `φ : R[X]` of degree `n`, after Heiermann:
`i_j = min { i_{j'}^π + (j' - j) n v(p) : j ≤ j' ≤ v_p(n) }`, where `i_{j'}^π` is
`TauCeti.indexOfInseparabilityAt φ j'` and `p` is the residue characteristic. For an Eisenstein
generator of a totally ramified extension `L` of degree `n`, `n v(p)` is the valuation of `p` in
`L`; it is `⊤` in equal characteristic. The index is `⊤` for `j > v_p(n)`. -/
def indexOfInseparability (φ : R[X]) (j : ℕ) : ℕ∞ :=
  (Finset.Icc j (padicValNat (ringChar (ResidueField R)) φ.natDegree)).inf fun j' ↦
    indexOfInseparabilityAt φ j' +
      (j' - j : ℕ) * (φ.natDegree * addVal R (ringChar (ResidueField R) : R))

variable {φ : R[X]} {j : ℕ}

/-- Unfolding `TauCeti.indexOfInseparabilityAt`. -/
theorem indexOfInseparabilityAt_def (φ : R[X]) (j : ℕ) :
    indexOfInseparabilityAt φ j =
      ((Finset.range φ.natDegree).filter fun h ↦
          ¬ (ringChar (ResidueField R) ^ (j + 1) ∣ h ∧
            ringChar (ResidueField R) ^ (j + 1) ∣ φ.natDegree)).inf
        fun h ↦ φ.natDegree * addVal R (φ.coeff h) + h - φ.natDegree :=
  (rfl)

/-- Unfolding `TauCeti.indexOfInseparability`. -/
theorem indexOfInseparability_def (φ : R[X]) (j : ℕ) :
    indexOfInseparability φ j =
      (Finset.Icc j (padicValNat (ringChar (ResidueField R)) φ.natDegree)).inf fun j' ↦
        indexOfInseparabilityAt φ j' +
          (j' - j : ℕ) * (φ.natDegree * addVal R (ringChar (ResidueField R) : R)) :=
  (rfl)

/-- A lower bound for `i_j^π` is a lower bound for every term `n v(φ_h) + h - n` it ranges over. -/
theorem le_indexOfInseparabilityAt_iff {a : ℕ∞} :
    a ≤ indexOfInseparabilityAt φ j ↔
      ∀ h < φ.natDegree, ¬ (ringChar (ResidueField R) ^ (j + 1) ∣ h ∧
          ringChar (ResidueField R) ^ (j + 1) ∣ φ.natDegree) →
        a ≤ φ.natDegree * addVal R (φ.coeff h) + h - φ.natDegree := by
  simp [indexOfInseparabilityAt_def]

/-- `i_j^π` is at most each term `n v(φ_h) + h - n` with `h < n` and `\bar v_p(h) ≤ j`. -/
theorem indexOfInseparabilityAt_le {h : ℕ} (hh : h < φ.natDegree)
    (hj : ¬ (ringChar (ResidueField R) ^ (j + 1) ∣ h ∧
      ringChar (ResidueField R) ^ (j + 1) ∣ φ.natDegree)) :
    indexOfInseparabilityAt φ j ≤ φ.natDegree * addVal R (φ.coeff h) + h - φ.natDegree :=
  le_indexOfInseparabilityAt_iff.mp le_rfl h hh hj

/-- The auxiliary indices `i_j^π` decrease as `j` grows, since more exponents qualify. -/
theorem antitone_indexOfInseparabilityAt (φ : R[X]) : Antitone (indexOfInseparabilityAt φ) := by
  intro j j' hjj'
  refine le_indexOfInseparabilityAt_iff.mpr fun h hh hj ↦ indexOfInseparabilityAt_le hh ?_
  exact fun ⟨h₁, h₂⟩ ↦ hj ⟨(pow_dvd_pow _ (by omega)).trans h₁, (pow_dvd_pow _ (by omega)).trans h₂⟩

/-- A lower bound for `i_j` is a lower bound for every regularized term
`i_{j'}^π + (j' - j) n v(p)` with `j ≤ j' ≤ v_p(n)`. -/
theorem le_indexOfInseparability_iff {a : ℕ∞} :
    a ≤ indexOfInseparability φ j ↔
      ∀ j', j ≤ j' → j' ≤ padicValNat (ringChar (ResidueField R)) φ.natDegree →
        a ≤ indexOfInseparabilityAt φ j' +
          (j' - j : ℕ) * (φ.natDegree * addVal R (ringChar (ResidueField R) : R)) := by
  simp [indexOfInseparability_def, and_imp]

/-- `i_j` is at most each regularized term `i_{j'}^π + (j' - j) n v(p)` with
`j ≤ j' ≤ v_p(n)`. -/
theorem indexOfInseparability_le {j' : ℕ} (hjj' : j ≤ j')
    (hj' : j' ≤ padicValNat (ringChar (ResidueField R)) φ.natDegree) :
    indexOfInseparability φ j ≤ indexOfInseparabilityAt φ j' +
      (j' - j : ℕ) * (φ.natDegree * addVal R (ringChar (ResidueField R) : R)) :=
  le_indexOfInseparability_iff.mp le_rfl j' hjj' hj'

/-- `i_j ≤ i_j^π` for `j ≤ v_p(n)`. -/
theorem indexOfInseparability_le_indexOfInseparabilityAt
    (hj : j ≤ padicValNat (ringChar (ResidueField R)) φ.natDegree) :
    indexOfInseparability φ j ≤ indexOfInseparabilityAt φ j := by
  simpa using indexOfInseparability_le (le_refl j) hj

/-- The indices of inseparability beyond `v_p(n)` are `⊤`. -/
theorem indexOfInseparability_eq_top
    (hj : padicValNat (ringChar (ResidueField R)) φ.natDegree < j) :
    indexOfInseparability φ j = ⊤ :=
  top_le_iff.mp (le_indexOfInseparability_iff.mpr fun _ hjj' hj' ↦ by omega)

/-- A finite index of inseparability is attained: `i_j = n v(φ_h) + h - n + (j' - j) n v(p)` for
some `j ≤ j' ≤ v_p(n)` and some exponent `h < n` with `\bar v_p(h) ≤ j'`. -/
theorem exists_indexOfInseparability_eq (hj : indexOfInseparability φ j ≠ ⊤) :
    ∃ j' h, j ≤ j' ∧ j' ≤ padicValNat (ringChar (ResidueField R)) φ.natDegree ∧
      h < φ.natDegree ∧ ¬ (ringChar (ResidueField R) ^ (j' + 1) ∣ h ∧
        ringChar (ResidueField R) ^ (j' + 1) ∣ φ.natDegree) ∧
      indexOfInseparability φ j = φ.natDegree * addVal R (φ.coeff h) + h - φ.natDegree +
        (j' - j : ℕ) * (φ.natDegree * addVal R (ringChar (ResidueField R) : R)) := by
  rw [indexOfInseparability_def] at hj ⊢
  obtain ⟨j', hj', hj'eq⟩ := Finset.exists_mem_eq_inf
    (Finset.Icc j (padicValNat (ringChar (ResidueField R)) φ.natDegree))
    (Finset.nonempty_of_ne_empty fun h ↦ hj (by rw [h, Finset.inf_empty])) fun j' ↦
      indexOfInseparabilityAt φ j' +
        (j' - j : ℕ) * (φ.natDegree * addVal R (ringChar (ResidueField R) : R))
  rw [hj'eq] at hj ⊢
  have hat : indexOfInseparabilityAt φ j' ≠ ⊤ := fun h ↦ hj (by rw [h, top_add])
  rw [indexOfInseparabilityAt_def] at hat ⊢
  obtain ⟨h, hh, hheq⟩ := Finset.exists_mem_eq_inf
    ((Finset.range φ.natDegree).filter fun h ↦
      ¬ (ringChar (ResidueField R) ^ (j' + 1) ∣ h ∧
        ringChar (ResidueField R) ^ (j' + 1) ∣ φ.natDegree))
    (Finset.nonempty_of_ne_empty fun h ↦ hat (by rw [h, Finset.inf_empty]))
    fun h ↦ φ.natDegree * addVal R (φ.coeff h) + h - φ.natDegree
  obtain ⟨hjj', hj'ν⟩ := Finset.mem_Icc.mp hj'
  obtain ⟨hhn, hadm⟩ := Finset.mem_filter.mp hh
  exact ⟨j', h, hjj', hj'ν, Finset.mem_range.mp hhn, hadm, by rw [hheq]⟩

/-- **Monotonicity of the indices of inseparability**: `i_{j'} ≤ i_j` for `j ≤ j' ≤ v_p(n)`. -/
theorem antitoneOn_indexOfInseparability (φ : R[X]) :
    AntitoneOn (indexOfInseparability φ)
      (Set.Iic (padicValNat (ringChar (ResidueField R)) φ.natDegree)) := by
  intro j _ j' hj' hjj'
  refine le_indexOfInseparability_iff.mpr fun k _ hk ↦ ?_
  rcases le_or_gt j' k with hj'k | hkj'
  · refine (indexOfInseparability_le hj'k hk).trans (add_le_add_right (mul_le_mul_left ?_ _) _)
    exact_mod_cast Nat.sub_le_sub_left hjj' k
  · exact (indexOfInseparability_le_indexOfInseparabilityAt hj').trans
      ((antitone_indexOfInseparabilityAt φ hkj'.le).trans le_self_add)

section Eisenstein

variable (hφ : φ.IsEisensteinAt (maximalIdeal R))
include hφ

/-- For an Eisenstein polynomial of positive degree, the last auxiliary index vanishes:
`i_ν^π = 0` for `ν = v_p(n)`, from the term `n v(φ_0) - n = 0` of the constant coefficient. -/
theorem indexOfInseparabilityAt_padicValNat (hn : 0 < φ.natDegree) :
    indexOfInseparabilityAt φ (padicValNat (ringChar (ResidueField R)) φ.natDegree) = 0 := by
  set p := ringChar (ResidueField R)
  refine le_antisymm ?_ zero_le
  have hndvd : ¬ p ^ (padicValNat p φ.natDegree + 1) ∣ φ.natDegree := by
    rcases CharP.char_is_prime_or_zero (ResidueField R) p with hp | hp
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.padicValNat_def]
      exact pow_succ_multiplicity_not_dvd hn.ne'
    · simpa [hp] using hn.ne'
  refine (indexOfInseparabilityAt_le hn fun h ↦ hndvd h.2).trans_eq ?_
  rw [addVal_uniformizer (hφ.irreducible_coeff_zero hn), mul_one, Nat.cast_zero, add_zero,
    tsub_self]

/-- For an Eisenstein polynomial of positive degree, the last index of inseparability vanishes:
`i_ν = 0` for `ν = v_p(n)`. -/
theorem indexOfInseparability_padicValNat (hn : 0 < φ.natDegree) :
    indexOfInseparability φ (padicValNat (ringChar (ResidueField R)) φ.natDegree) = 0 :=
  le_antisymm ((indexOfInseparability_le_indexOfInseparabilityAt le_rfl).trans_eq
    (indexOfInseparabilityAt_padicValNat hφ hn)) zero_le

/-- For an Eisenstein polynomial, the indices of inseparability before the last are positive:
`1 ≤ i_j` for `j < v_p(n)`. -/
theorem one_le_indexOfInseparability
    (hj : j < padicValNat (ringChar (ResidueField R)) φ.natDegree) :
    1 ≤ indexOfInseparability φ j := by
  set p := ringChar (ResidueField R)
  have hn : φ.natDegree ≠ 0 := fun h ↦ by simp [h, Nat.padicValNat_def] at hj
  refine le_indexOfInseparability_iff.mpr fun j' hjj' hj' ↦ ?_
  rcases eq_or_lt_of_le hjj' with rfl | hlt
  · rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine le_indexOfInseparabilityAt_iff.mpr fun h hh hadm ↦ ?_
    have hpn : p ^ (j + 1) ∣ φ.natDegree :=
      (pow_dvd_pow p hj).trans (Nat.padicValNat_def (p := p) ▸ pow_multiplicity_dvd p _)
    have h0 : h ≠ 0 := by
      rintro rfl
      exact hadm ⟨dvd_zero _, hpn⟩
    have hv := hφ.one_le_addVal_coeff hh
    calc (1 : ℕ∞) ≤ (φ.natDegree : ℕ∞) * 1 + h - φ.natDegree := by
            rw [mul_one]
            norm_cast
            omega
      _ ≤ _ := by gcongr
  · have hp : 1 ≤ addVal R (p : R) := by
      have hmem : (p : R) ∈ maximalIdeal R ^ 1 := by
        rw [pow_one, mem_maximalIdeal, mem_nonunits_iff, ← residue_ne_zero_iff_isUnit, not_not,
          map_natCast, ringChar.Nat.cast_ringChar]
      simpa using (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal
        (n := 1)).mp hmem
    refine le_add_left (le_trans ?_ (mul_le_mul' (Nat.one_le_cast.mpr (by omega))
      (mul_le_mul' (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)) hp)))
    simp

/-- **The vanishing index.** For an Eisenstein polynomial of positive degree, `i_j = 0` exactly
for `j = v_p(n)`. -/
theorem indexOfInseparability_eq_zero_iff (hn : 0 < φ.natDegree) :
    indexOfInseparability φ j = 0 ↔ j = padicValNat (ringChar (ResidueField R)) φ.natDegree := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ indexOfInseparability_padicValNat hφ hn⟩
  rcases lt_trichotomy j (padicValNat (ringChar (ResidueField R)) φ.natDegree) with hlt | heq | hgt
  · simpa [h] using one_le_indexOfInseparability hφ hlt
  · exact heq
  · simp [indexOfInseparability_eq_top hgt] at h

end Eisenstein

/-- **The pure polynomial `X ^ n - π`.** For a uniformizer `π` and `n > 0`, only the constant
coefficient of `X ^ n - π` contributes, so the indices of inseparability are
`i_j = (v_p(n) - j) n v(p)` for `j ≤ v_p(n)`: for `X ^ 4 - 2` over `ℤ_2` they are `8, 4, 0`. -/
theorem indexOfInseparability_X_pow_sub_C {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n)
    (hj : j ≤ padicValNat (ringChar (ResidueField R)) n) :
    indexOfInseparability (X ^ n - C π) j =
      (padicValNat (ringChar (ResidueField R)) n - j : ℕ) *
        (n * addVal R (ringChar (ResidueField R) : R)) := by
  set p := ringChar (ResidueField R)
  have hdeg : (X ^ n - C π).natDegree = n := natDegree_X_pow_sub_C π
  have hcoeff0 : (X ^ n - C π).coeff 0 = -π := by simp [coeff_X_pow, hn.ne]
  refine le_antisymm ?_ (le_indexOfInseparability_iff.mpr fun j' hjj' hj' ↦ ?_)
  · refine (indexOfInseparability_le hj (by rw [hdeg])).trans (le_of_eq ?_)
    rw [hdeg]
    have hndvd : ¬ p ^ (padicValNat p n + 1) ∣ n := by
      rcases CharP.char_is_prime_or_zero (ResidueField R) p with hp | hp
      · have : Fact p.Prime := ⟨hp⟩
        rw [Nat.padicValNat_def]
        exact pow_succ_multiplicity_not_dvd hn.ne'
      · simpa [hp] using hn.ne'
    have hat : indexOfInseparabilityAt (X ^ n - C π) (padicValNat p n) = 0 := by
      refine le_antisymm ((indexOfInseparabilityAt_le (h := 0) (by rw [hdeg]; exact hn)
        fun h ↦ hndvd (by have := h.2; rwa [hdeg] at this)).trans_eq ?_) zero_le
      rw [hcoeff0, AddValuation.map_neg, addVal_uniformizer hπ, hdeg, mul_one, Nat.cast_zero,
        add_zero, tsub_self]
    rw [hat, zero_add]
  · rw [hdeg] at hj' ⊢
    rcases eq_or_lt_of_le hj' with rfl | hlt
    · exact le_add_left le_rfl
    · have hat : indexOfInseparabilityAt (X ^ n - C π) j' = ⊤ := by
        refine top_le_iff.mp (le_indexOfInseparabilityAt_iff.mpr fun h hh hadm ↦ ?_)
        rw [hdeg] at hh hadm ⊢
        have hpn : p ^ (j' + 1) ∣ n :=
          (pow_dvd_pow p hlt).trans (Nat.padicValNat_def (p := p) ▸ pow_multiplicity_dvd p n)
        have h0 : h ≠ 0 := by
          rintro rfl
          exact hadm ⟨dvd_zero _, hpn⟩
        have hc : (X ^ n - C π).coeff h = 0 := by simp [coeff_X_pow, hh.ne, coeff_C, h0]
        rw [hc, addVal_zero, ENat.mul_top (Nat.cast_ne_zero.mpr hn.ne'), top_add,
          ENat.top_sub_natCast]
      rw [hat, top_add]
      exact le_top

end TauCeti
