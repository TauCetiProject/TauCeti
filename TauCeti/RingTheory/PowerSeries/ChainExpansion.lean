/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain
public import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Power series summed over weights, expanded over chains of sets

Let `E` be a finite set. Every weight `w : E → ℕ` is `∑_{F ∈ 𝓕} c_F 1_F` for a unique chain `𝓕` of
nonempty subsets of `E` and unique positive integers `c_F`; the members of `𝓕` are the sets
`{w ≥ t}` for `t > 0`. Suppose that `ψ w` depends on the coefficients only through a product of
powers, `ψ w = Φ 𝓕 ∏_{F ∈ 𝓕} a_F ^ c_F`. Then the power series of `ψ`, graded by the total weight
`|w| = ∑_{e ∈ E} w e`, is a finite sum of products of geometric series:

`∑_w ψ(w) X^|w| = ∑_𝓕 Φ(𝓕) ∏_{F ∈ 𝓕} a_F X^|F| / (1 - a_F X^|F|)`

(`PowerSeries.mk_sum_piAntidiag_eq_sum_chains`). Geometrically, the cones spanned by the indicators
of the members of a chain are unimodular and subdivide the orthant `ℕ^E`.
-/

public section

open Finset

namespace PowerSeries

variable {α R : Type*} [CommRing R]

/-- The total weight of `∑_{F ∈ 𝓕} c_F 1_F` on a finite set containing the members of `𝓕` is
`∑_{F ∈ 𝓕} |F| c_F`. -/
private theorem sum_sum_indicator_eq {E : Finset α} {𝓕 : Finset (Set α)} (hE : ∀ F ∈ 𝓕, F ⊆ E)
    (c : Set α → ℕ) :
    ∑ e ∈ E, (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) e = ∑ F ∈ 𝓕, F.ncard * c F := by
  classical
  simp only [Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun F hF ↦ ?_
  simp only [Set.indicator_apply]
  rw [← sum_filter, sum_const, smul_eq_mul, ← Set.ncard_coe_finset]
  congr 2
  ext e
  simpa using fun he ↦ hE F hF he

/-- The coefficients of `Φ ∏_{F ∈ 𝓕} a_F X^{m_F} / (1 - a_F X^{m_F})`, as sums over the positive
coefficients `l` on `𝓕` with `∑_F m_F l_F = n`. -/
private theorem coeff_C_mul_prod_eq (Φ : R) (𝓕 : Finset (Set α))
    (a : Set α → R) (m : Set α → ℕ+) (n : ℕ) :
    coeff n (C Φ * ∏ F ∈ 𝓕,
        (C (a F) * X ^ (m F : ℕ) * invOfUnit (1 - C (a F) * X ^ (m F : ℕ)) 1)) =
      ∑ l ∈ 𝓕.weightedFinsuppAntidiag m n with ∀ F ∈ 𝓕, l F ≠ 0, Φ * ∏ F ∈ 𝓕, a F ^ l F := by
  classical
  simp_rw [← expand_mk_ite_pow _ (m _).ne_zero]
  rw [coeff_C_mul, coeff_prod_expand, mul_sum, sum_filter]
  refine sum_congr rfl fun l _ ↦ ?_
  simp_rw [coeff_mk, ← ite_not (_ = 0)]
  rw [prod_ite_zero, mul_ite, mul_zero]

/-- A chain of nonempty sets with positive coefficients supported on it is determined by the
associated sum of indicators. -/
private theorem sigma_eq_of_sum_indicator_eq {𝓕 𝓖 : Finset (Set α)} {l l' : Set α →₀ ℕ}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (h𝓖 : IsChain (· ⊆ ·) (𝓖 : Set (Set α)))
    (hF : ∀ F ∈ 𝓕, F.Nonempty) (hG : ∀ F ∈ 𝓖, F.Nonempty)
    (hls : l.support ⊆ 𝓕) (hls' : l'.support ⊆ 𝓖)
    (hl : ∀ F ∈ 𝓕, l F ≠ 0) (hl' : ∀ F ∈ 𝓖, l' F ≠ 0)
    (h : ∑ F ∈ 𝓕, F.indicator (fun _ ↦ l F) = ∑ F ∈ 𝓖, F.indicator fun _ ↦ l' F) :
    (⟨𝓕, l⟩ : (_ : Finset (Set α)) × (Set α →₀ ℕ)) = ⟨𝓖, l'⟩ := by
  obtain rfl : 𝓕 = 𝓖 := h𝓕.eq_of_sum_indicator_eq h𝓖 hF hG
    (fun F h ↦ Nat.pos_of_ne_zero (hl F h)) (fun F h ↦ Nat.pos_of_ne_zero (hl' F h)) h
  obtain rfl : l = l' := by
    ext F
    by_cases hF𝓕 : F ∈ 𝓕
    · exact h𝓕.eqOn_of_sum_indicator_eq hF h hF𝓕
    · rw [Finsupp.notMem_support_iff.1 fun h' ↦ hF𝓕 (hls h'),
        Finsupp.notMem_support_iff.1 fun h' ↦ hF𝓕 (hls' h')]
  rfl

/-- Every weight on a finite set `E` is a sum of indicators over a chain of nonempty subsets of `E`,
with positive coefficients given by a finitely supported function on the chain. -/
private theorem exists_finsupp_sum_indicator_eq {E : Finset α} {w : α → ℕ}
    (hw : ∀ e, w e ≠ 0 → e ∈ E) :
    ∃ (𝓕 : Finset (Set α)) (l : Set α →₀ ℕ), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
      (∀ F ∈ 𝓕, F.Nonempty ∧ F ⊆ E) ∧ l.support ⊆ 𝓕 ∧ (∀ F ∈ 𝓕, l F ≠ 0) ∧
      ∑ F ∈ 𝓕, F.indicator (fun _ ↦ l F) = w := by
  classical
  obtain ⟨𝓕, c, hchain, hne, hsub, hc, hcw⟩ := Function.exists_isChain_sum_indicator_eq w
    (E.finite_toSet.subset hw)
  have hl : ∀ F ∈ 𝓕, Finsupp.indicator 𝓕 (fun F _ ↦ c F) F = c F := fun F hF ↦
    Finsupp.indicator_of_mem hF _
  refine ⟨𝓕, Finsupp.indicator 𝓕 fun F _ ↦ c F, hchain,
    fun F hF ↦ ⟨hne F hF, (hsub F hF).trans hw⟩, Finsupp.support_indicator_subset ..,
    fun F hF ↦ (hl F hF).symm ▸ (hc F hF).ne', ?_⟩
  rw [← hcw]
  exact sum_congr rfl fun F hF ↦ by simp only [hl F hF]

/-- **Expansion of a sum over weights along chains of sets.** Let `E` be a finite set and `S` the
finite set of all chains of nonempty subsets of `E`. Let `ψ` be a function of weights such that
`ψ (∑_{F ∈ 𝓕} c_F 1_F) = Φ 𝓕 ∏_{F ∈ 𝓕} a_F ^ c_F` for every chain `𝓕 ∈ S` and all positive integers
`c_F`. Then
`∑_w ψ(w) X^|w| = ∑_{𝓕 ∈ S} Φ(𝓕) ∏_{F ∈ 𝓕} a_F X^|F| / (1 - a_F X^|F|)`,
where `w` runs over the weights `α → ℕ` vanishing off `E` and `|w| = ∑_{e ∈ E} w e`. -/
theorem mk_sum_piAntidiag_eq_sum_chains [DecidableEq α] (E : Finset α)
    {S : Finset (Finset (Set α))}
    (hS : ∀ 𝓕, 𝓕 ∈ S ↔ IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧ ∀ F ∈ 𝓕, F.Nonempty ∧ F ⊆ E)
    (ψ : (α → ℕ) → R) (Φ : Finset (Set α) → R) (a : Set α → R)
    (h : ∀ 𝓕 ∈ S, ∀ c : Set α → ℕ, (∀ F ∈ 𝓕, 0 < c F) →
      ψ (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = Φ 𝓕 * ∏ F ∈ 𝓕, a F ^ c F) :
    mk (fun n ↦ ∑ w ∈ piAntidiag E n, ψ w) =
      ∑ 𝓕 ∈ S, C (Φ 𝓕) *
        ∏ F ∈ 𝓕, (C (a F) * X ^ F.ncard * invOfUnit (1 - C (a F) * X ^ F.ncard) 1) := by
  classical
  let m (F : Set α) : ℕ+ := F.ncard.toPNat'
  have hm {𝓕 : Finset (Set α)} (h𝓕 : 𝓕 ∈ S) {F : Set α} (hF : F ∈ 𝓕) : (m F : ℕ) = F.ncard := by
    obtain ⟨hne, hFE⟩ := ((hS 𝓕).1 h𝓕).2 F hF
    exact (Nat.toPNat'_coe _).trans
      (ite_eq_left ((Set.ncard_pos (E.finite_toSet.subset hFE)).2 hne))
  ext n
  have hcoeff (𝓕) (h𝓕 : 𝓕 ∈ S) := by
    have := coeff_C_mul_prod_eq (Φ 𝓕) 𝓕 a m n
    rwa [prod_congr rfl fun F hF ↦ by rw [hm h𝓕 hF]] at this
  rw [coeff_mk, map_sum, sum_congr rfl hcoeff, sum_sigma']
  symm
  refine sum_bij (fun x _ ↦ ∑ F ∈ x.1, F.indicator fun _ ↦ x.2 F) ?_ ?_ ?_ ?_
  · rintro ⟨𝓕, l⟩ hx
    simp only [mem_sigma, mem_filter, mem_weightedFinsuppAntidiag] at hx
    obtain ⟨h𝓕, ⟨-, hsum⟩, hl⟩ := hx
    have hE := fun F hF ↦ (((hS 𝓕).1 h𝓕).2 F hF).2
    refine mem_piAntidiag.2 ⟨?_, fun e he ↦ ?_⟩
    · rw [sum_sum_indicator_eq hE, ← hsum]
      exact sum_congr rfl fun F hF ↦ by rw [hm h𝓕 hF]
    · obtain ⟨F, hF, heF⟩ := (sum_indicator_apply_ne_zero_iff
        fun F hF ↦ Nat.pos_of_ne_zero (hl F hF)).1 he
      exact hE F hF heF
  · rintro ⟨𝓕, l⟩ hx ⟨𝓖, l'⟩ hy hxy
    simp only [mem_sigma, mem_filter, mem_weightedFinsuppAntidiag] at hx hy
    exact sigma_eq_of_sum_indicator_eq ((hS 𝓕).1 hx.1).1 ((hS 𝓖).1 hy.1).1
      (fun F h ↦ (((hS 𝓕).1 hx.1).2 F h).1) (fun F h ↦ (((hS 𝓖).1 hy.1).2 F h).1)
      hx.2.1.1 hy.2.1.1 hx.2.2 hy.2.2 hxy
  · intro w hw
    obtain ⟨hsum, hsupp⟩ := mem_piAntidiag.1 hw
    obtain ⟨𝓕, l, hchain, hF, hls, hl, hlw⟩ := exists_finsupp_sum_indicator_eq hsupp
    have h𝓕 : 𝓕 ∈ S := (hS 𝓕).2 ⟨hchain, hF⟩
    refine ⟨⟨𝓕, l⟩, ?_, hlw⟩
    simp only [mem_sigma, mem_filter, mem_weightedFinsuppAntidiag]
    refine ⟨h𝓕, ⟨hls, ?_⟩, hl⟩
    rw [← hsum, ← hlw, sum_sum_indicator_eq fun F h ↦ (hF F h).2]
    exact sum_congr rfl fun F hF ↦ by rw [hm h𝓕 hF]
  · rintro ⟨𝓕, l⟩ hx
    simp only [mem_sigma, mem_filter] at hx
    exact (h 𝓕 hx.1 l fun F hF ↦ Nat.pos_of_ne_zero (hx.2.2 F hF)).symm

end PowerSeries
