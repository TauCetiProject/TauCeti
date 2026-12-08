/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.Quotient
import TauCeti.RingTheory.WittVector.Teichmuller.Basic

/-!
# Teichmüller coordinates under a valuation

Let `R` be a perfect ring of characteristic `p`, let `w` be a valuation on `R`, and write a Witt
vector as its Teichmüller expansion `x = ∑ₙ [xₙ] pⁿ` (`WittVector.teichmullerCoeff`). This file
shows that bounds on the values `w(xₙ)` behave like a nonarchimedean norm on `W(R)`: if
`w(xₙ) ≤ γ` and `w(yₙ) ≤ γ'` for all `n ≤ N`, then for all `n ≤ N`

* `w((x + y)ₙ) ≤ γ` when `γ = γ'` (`WittVector.valuation_teichmullerCoeff_add_le`), and
* `w((x y)ₙ) ≤ γ γ'` (`WittVector.valuation_teichmullerCoeff_mul_le`).

So the sup norm `x ↦ supₙ w(xₙ)` on `W(R)`, where it exists, is ultrametric and submultiplicative.
No hypothesis is made on `R` beyond perfectness, and `w` may take values bigger than `1`. These
estimates control Fontaine's map `θ : W(A♭) → A` of a perfectoid ring `A` along a continuous
valuation of `A`, as in Česnavičius–Scholze's integral approximation lemma.

Over the ring of integers of a valued field the bounds describe the ideals `([c], p ^ (N + 1))`
(`Valuation.Integers.mem_span_teichmuller_pow_iff`). For general `R` they are moved to the residue
field `K` of the support of `w`, where `w` extends to a valuation. Once the coordinates of `x` with
`n ≤ N` are bounded by an attained value `w(c)` and the higher ones are discarded, the image of
`x` in `W(K)` is `[c]` times a Witt vector whose Witt coordinates lie in the valuation ring of `K`,
and such Witt vectors form a subring of `W(K)`.

## Main results

* `WittVector.valuation_teichmullerCoeff_add_le`: the ultrametric inequality for Teichmüller
  coordinates.
* `WittVector.valuation_teichmullerCoeff_mul_le`: submultiplicativity for Teichmüller coordinates.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, Ann. of Math. 199 (2024), proof of
  Lemma 2.3.1, where these bounds are used for the Teichmüller expansion in `W(A♭)`.
-/

public section

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation R Γ₀)

local notation "𝕎" => WittVector p

/-- The valuation induced by `w` on the residue field of its support. -/
private noncomputable def residueValuation : Valuation w.supp.ResidueField Γ₀ :=
  (w.onQuot le_rfl).extendToLocalization (S := nonZeroDivisors (R ⧸ w.supp))
    (fun _ hs ↦ by
      rw [Ideal.mem_primeCompl_iff, Valuation.supp_quot_supp]
      exact nonZeroDivisors.ne_zero hs) _

private theorem residueValuation_algebraMap (r : R) :
    residueValuation w (algebraMap R w.supp.ResidueField r) = w r := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ w.supp), residueValuation,
    Valuation.extendToLocalization_apply_map_apply]
  exact DFunLike.congr_fun (w.onQuot_comap_eq le_rfl) r

omit [CharP R p] [PerfectRing R p] in
/-- The Witt vectors over the residue field whose Witt coordinates lie in the valuation ring are
those coming from Witt vectors over the valuation ring. -/
private theorem mem_range_iff {y : 𝕎 w.supp.ResidueField} :
    y ∈ (map (residueValuation w).integer.subtype).range ↔
      ∀ n, residueValuation w (y.coeff n) ≤ 1 := by
  refine ⟨?_, fun h ↦ ⟨mk p fun n ↦ ⟨y.coeff n, h n⟩, ext fun n ↦ ?_⟩⟩
  · rintro ⟨z, rfl⟩ n
    rw [map_coeff]
    exact (z.coeff n).property
  · rw [map_coeff, coeff_mk]
    rfl

/-- If every Teichmüller coordinate of `x` has value at most `w c`, then the image of `x` over the
residue field is `[c]` times a Witt vector over the valuation ring. -/
private theorem exists_map_eq_teichmuller_mul {x : 𝕎 R} {c : R}
    (hx : ∀ n, w (x.teichmullerCoeff n) ≤ w c) :
    ∃ y ∈ (map (residueValuation w).integer.subtype).range,
      map (algebraMap R w.supp.ResidueField) x =
        teichmuller p (algebraMap R w.supp.ResidueField c) * y := by
  set ψ := algebraMap R w.supp.ResidueField
  -- the Witt coordinates of `x` are bounded by powers of `w c`
  have hcoeff (n : ℕ) : w (x.coeff n) ≤ w c ^ p ^ n := by
    rw [← teichmullerCoeff_pow, map_pow]
    exact pow_le_pow_left' (hx n) _
  by_cases hc : ψ c = 0
  · -- then `w c = 0`, and every Witt coordinate of `x` lies in the support of `w`
    have hwc : w c = 0 := by rw [← residueValuation_algebraMap, hc, map_zero]
    refine ⟨0, zero_mem _, ext fun n ↦ ?_⟩
    rw [map_coeff, mul_zero, zero_coeff, ← (residueValuation w).zero_iff,
      residueValuation_algebraMap]
    simpa [hwc, hp.out.ne_zero] using hcoeff n
  · refine ⟨teichmuller p (ψ c)⁻¹ * map ψ x, (mem_range_iff w).mpr fun n ↦ ?_, ?_⟩
    · rw [teichmuller_mul_coeff, map_coeff, map_mul, map_pow, Valuation.map_inv,
        residueValuation_algebraMap, residueValuation_algebraMap, inv_pow]
      have hwc : w c ^ p ^ n ≠ 0 := by
        rw [← residueValuation_algebraMap w, ← map_pow]
        exact (residueValuation w).ne_zero_iff.mpr (pow_ne_zero _ hc)
      exact inv_mul_le_one₀ (pos_iff_ne_zero.mpr hwc) |>.mpr (hcoeff n)
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

/-- Conversely, if the image of `z` over the residue field is `[c]` times a Witt vector over the
valuation ring, then every Teichmüller coordinate of `z` has value at most `w c`. -/
private theorem valuation_teichmullerCoeff_le_of_map_eq {z : 𝕎 R} {c : R}
    {y : 𝕎 w.supp.ResidueField} (hy : y ∈ (map (residueValuation w).integer.subtype).range)
    (h : map (algebraMap R w.supp.ResidueField) z =
      teichmuller p (algebraMap R w.supp.ResidueField c) * y) (n : ℕ) :
    w (z.teichmullerCoeff n) ≤ w c := by
  have hn := congrArg (coeff · n) h
  simp only [map_coeff, teichmuller_mul_coeff] at hn
  rw [← pow_le_pow_iff_left₀ zero_le zero_le (pow_ne_zero n hp.out.ne_zero), ← map_pow,
    teichmullerCoeff_pow, ← residueValuation_algebraMap, hn, map_mul, map_pow,
    residueValuation_algebraMap]
  exact mul_le_of_le_one_right' ((mem_range_iff w).mp hy n)

/-- Some Teichmüller coordinate with index at most `n` has the largest value among them. -/
private theorem exists_max_valuation_teichmullerCoeff (x : 𝕎 R) (n : ℕ) :
    ∃ i ≤ n, ∀ j ≤ n, w (x.teichmullerCoeff j) ≤ w (x.teichmullerCoeff i) := by
  obtain ⟨i, hi, hmax⟩ := (Finset.Iic n).exists_max_image (fun j ↦ w (x.teichmullerCoeff j))
    ⟨0, Finset.mem_Iic.mpr n.zero_le⟩
  exact ⟨i, Finset.mem_Iic.mp hi, fun j hj ↦ hmax j (Finset.mem_Iic.mpr hj)⟩

/-- Truncating the Teichmüller expansion of `x` after the index `n` keeps the bound `w c` on all
Teichmüller coordinates, provided the coordinates with index at most `n` satisfy it. -/
private theorem exists_pow_dvd_sub_forall_le {x : 𝕎 R} {n : ℕ} {c : R}
    (hx : ∀ i ≤ n, w (x.teichmullerCoeff i) ≤ w c) :
    ∃ x' : 𝕎 R, (p : 𝕎 R) ^ (n + 1) ∣ x - x' ∧ ∀ i, w (x'.teichmullerCoeff i) ≤ w c := by
  refine ⟨_, pow_dvd_sub_sum_teichmullerCoeff x n, fun i ↦ ?_⟩
  rw [teichmullerCoeff_sum_teichmuller_mul_pow]
  split_ifs with hi
  · exact hx i (Finset.mem_Iic.mp hi)
  · simp

/-- **The ultrametric inequality for Teichmüller coordinates.** If the Teichmüller coordinates of
`x` and `y` with index at most `n` all have value at most `γ`, so do those of `x + y`. -/
theorem valuation_teichmullerCoeff_add_le {x y : 𝕎 R} {n : ℕ} {γ : Γ₀}
    (hx : ∀ i ≤ n, w (x.teichmullerCoeff i) ≤ γ) (hy : ∀ i ≤ n, w (y.teichmullerCoeff i) ≤ γ) :
    ∀ i ≤ n, w ((x + y).teichmullerCoeff i) ≤ γ := by
  -- bound all these coordinates by the value of one of them, `w c ≤ γ`
  obtain ⟨c, hcγ, hxc, hyc⟩ : ∃ c : R, w c ≤ γ ∧ (∀ i ≤ n, w (x.teichmullerCoeff i) ≤ w c) ∧
      ∀ i ≤ n, w (y.teichmullerCoeff i) ≤ w c := by
    obtain ⟨i, hi, hxi⟩ := exists_max_valuation_teichmullerCoeff w x n
    obtain ⟨j, hj, hyj⟩ := exists_max_valuation_teichmullerCoeff w y n
    rcases le_total (w (x.teichmullerCoeff i)) (w (y.teichmullerCoeff j)) with h | h
    · exact ⟨_, hy j hj, fun k hk ↦ (hxi k hk).trans h, hyj⟩
    · exact ⟨_, hx i hi, hxi, fun k hk ↦ (hyj k hk).trans h⟩
  -- truncate, then compute over the residue field
  obtain ⟨x', hxx', hx'⟩ := exists_pow_dvd_sub_forall_le w hxc
  obtain ⟨y', hyy', hy'⟩ := exists_pow_dvd_sub_forall_le w hyc
  obtain ⟨a, ha, hax⟩ := exists_map_eq_teichmuller_mul w hx'
  obtain ⟨b, hb, hby⟩ := exists_map_eq_teichmuller_mul w hy'
  intro i hi
  have hsum : (x + y).teichmullerCoeff i = (x' + y').teichmullerCoeff i :=
    pow_dvd_sub_iff_forall_teichmullerCoeff_eq.mp
      (by simpa only [add_sub_add_comm] using dvd_add hxx' hyy') i hi
  rw [hsum]
  refine (valuation_teichmullerCoeff_le_of_map_eq w (add_mem ha hb) ?_ i).trans hcγ
  rw [map_add, hax, hby, mul_add]

/-- **Submultiplicativity for Teichmüller coordinates.** If the Teichmüller coordinates of `x`
with index at most `n` have value at most `γ` and those of `y` at most `γ'`, then those of `x * y`
have value at most `γ * γ'`. -/
theorem valuation_teichmullerCoeff_mul_le {x y : 𝕎 R} {n : ℕ} {γ γ' : Γ₀}
    (hx : ∀ i ≤ n, w (x.teichmullerCoeff i) ≤ γ) (hy : ∀ i ≤ n, w (y.teichmullerCoeff i) ≤ γ') :
    ∀ i ≤ n, w ((x * y).teichmullerCoeff i) ≤ γ * γ' := by
  obtain ⟨i, hi, hxi⟩ := exists_max_valuation_teichmullerCoeff w x n
  obtain ⟨j, hj, hyj⟩ := exists_max_valuation_teichmullerCoeff w y n
  obtain ⟨x', hxx', hx'⟩ := exists_pow_dvd_sub_forall_le w hxi
  obtain ⟨y', hyy', hy'⟩ := exists_pow_dvd_sub_forall_le w hyj
  obtain ⟨a, ha, hax⟩ := exists_map_eq_teichmuller_mul w hx'
  obtain ⟨b, hb, hby⟩ := exists_map_eq_teichmuller_mul w hy'
  intro k hk
  have hprod : (x * y).teichmullerCoeff k = (x' * y').teichmullerCoeff k := by
    refine pow_dvd_sub_iff_forall_teichmullerCoeff_eq.mp ?_ k hk
    have : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hyy' _) (dvd_mul_of_dvd_left hxx' _)
  rw [hprod]
  refine (valuation_teichmullerCoeff_le_of_map_eq w (c := x.teichmullerCoeff i *
    y.teichmullerCoeff j) (mul_mem ha hb) ?_ k).trans ?_
  · rw [map_mul, hax, hby, map_mul, map_mul]
    ring
  · rw [map_mul]
    exact mul_le_mul' (hx i hi) (hy j hj)

end WittVector
