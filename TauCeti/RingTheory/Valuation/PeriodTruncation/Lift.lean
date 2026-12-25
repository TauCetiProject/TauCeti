/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PeriodTruncation.Solutions
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.LinearAlgebra.Matrix.Valuation.Integer
import TauCeti.RingTheory.AdicCompletion.Newton
import TauCeti.RingTheory.Valuation.Irreducible

/-!
# Unique lifts of Fontaine's truncated period solutions

Let `L` be an invertible matrix over the integers `𝒪` of a valuation `v` with `0 < v p < 1`,
and let `w` be weights in `[0, r]` with `r < p`. Fontaine's exact solutions are the tuples `x`
over `𝒪` with `x t ^ p = (-p) ^ w t * (Lᵀ *ᵥ x) t` for every `t`
(`Valuation.exactPeriodSolutions`). This file shows that each solution modulo the period ideal
`𝔟 = {x | v₀ x > r / (p - 1)}` lifts uniquely to an exact one.

* Uniqueness holds over every valuation ring: two exact solutions congruent modulo `𝔟` are
  equal (`Valuation.eq_of_mem_exactPeriodSolutions`).
* Existence holds when `𝒪` is a complete discrete valuation ring, as for a finite extension of
  `Frac W(k)`: every tuple solving the equations modulo `𝔟` after division by `(-p) ^ w t` is
  congruent modulo `𝔟` to an exact solution (`Valuation.exists_mem_exactPeriodSolutions`).

Both rest on the contraction estimate `Valuation.map_add_pow_sub_pow_lt`: if `v₀ y ≥ w / p` and
`v₀ d ≥ δ > w / (p - 1)`, then `v₀ ((y + d) ^ p - y ^ p) > w + δ`. Thus `x ↦ x ^ p / (-p) ^ w`
strictly improves congruences finer than `𝔟`, and invertibility of `L` carries this back to
the tuple. Over a complete discrete valuation ring with uniformizer `ϖ` and `𝔟 = (ϖ ^ (k + 1))`,
this makes `x ↦ ϖ ^ k • (Lᵀ *ᵥ x - x ^ p / (-p) ^ w)`, with quotients chosen by
`Valuation.frobLift`, satisfy the hypotheses of Newton's method
`TauCeti.IsAdicComplete.existsUnique_eq_zero_of_mul_eq_pow_smul`.

For a module `M` killed by `p` with an adapted basis and a permitted lift `L` of its divided
Frobenius matrix, `Valuation.PeriodTruncation.reduceExactSolution` reduces exact solutions to
filtered Frobenius morphisms `M ⟶ A` into the truncation. It is injective for invertible `L`,
and bijective when `𝒪` is moreover a complete discrete valuation ring
(`Valuation.PeriodTruncation.exactPeriodSolutionsEquiv`). In particular, over a complete
discrete valuation ring the number of exact solutions does not depend on the choice of invertible
permitted lift.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference
  on Geometry (1993), §3.4, Lemma 2 and its sublemma.
-/

public section

open CategoryTheory TauCeti FilteredFrobeniusModule Matrix IsLocalRing

universe u

namespace Valuation

variable {E : Type u} {Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation E Γ₀} {p r : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℕ} {L : Matrix ι ι v.integer}

/-- The value of `(-p) ^ i * z` for an integer `z`. -/
private lemma valuation_neg_pow_mul_le {i : ℕ} (z : v.integer) :
    v (((-(p : v.integer)) ^ i * z : v.integer) : E) ≤ v (p : E) ^ i := by
  push_cast
  rw [map_mul, map_pow, map_neg]
  exact mul_le_of_le_one_right' z.property

private lemma valuation_pow_le_of_pow_eq {i : ℕ} {x z : v.integer}
    (h : x ^ p = (-(p : v.integer)) ^ i * z) : v (x : E) ^ p ≤ v (p : E) ^ i := by
  rw [← map_pow, ← SubmonoidClass.coe_pow, h]
  exact valuation_neg_pow_mul_le z

/-- The divided Frobenius `x ↦ x ^ p / (-p) ^ i` contracts congruences finer than the period
ideal. -/
private lemma valuation_sub_lt_of_pow_eq [Fact p.Prime] (hp1 : v (p : E) < 1) (hr : r < p)
    {i : ℕ} (hi : i ≤ r) {x y zx zy : v.integer} (hx : x ^ p = (-(p : v.integer)) ^ i * zx)
    (hy : y ^ p = (-(p : v.integer)) ^ i * zy) {D : Γ₀} (hD0 : D ≠ 0)
    (hD : D ^ (p - 1) < v (p : E) ^ r) (hxy : v ((x - y : v.integer) : E) ≤ D) :
    v ((zx - zy : v.integer) : E) < D := by
  have hD' : D ^ (p - 1) < v (p : E) ^ i :=
    hD.trans_le (pow_le_pow_right_of_le_one (v.map_natCast_le_one p) hi)
  have hpow : v (p : E) ^ i * v ((zx - zy : v.integer) : E) =
      v (((y : E) + ((x - y : v.integer) : E)) ^ p - (y : E) ^ p) := by
    have h := congrArg (fun a : v.integer => v (a : E)) (show
      (-(p : v.integer)) ^ i * (zx - zy) = (y + (x - y)) ^ p - y ^ p by
        rw [add_sub_cancel, hx, hy]; ring)
    push_cast at h ⊢
    rw [← h, map_mul, map_pow, map_neg]
  have hvp : 0 < v (p : E) ^ i := zero_le.trans_lt hD'
  refine (mul_lt_mul_iff_of_pos_left hvp).1 ?_
  rw [hpow]
  exact map_add_pow_sub_pow_lt hp1 (hi.trans_lt hr) (valuation_pow_le_of_pow_eq hy) hxy hD0 hD'

/-- **Uniqueness of exact lifts.** Two of Fontaine's exact solutions for an invertible matrix
`L` that agree modulo the period ideal are equal. No completeness of `v` is needed. -/
theorem eq_of_mem_exactPeriodSolutions [Fact p.Prime] [DecidableEq ι] (hp0 : (p : E) ≠ 0)
    (hp1 : v (p : E) < 1) (hr : r < p) (hw : ∀ t, w t ≤ r) (hL : IsUnit L)
    {x y : ι → v.integer} (hx : x ∈ v.exactPeriodSolutions p w L)
    (hy : y ∈ v.exactPeriodSolutions p w L) (hxy : ∀ t, x t - y t ∈ v.periodIdeal p r) :
    x = y := by
  have hx' := mem_exactPeriodSolutions_iff_mulVec.1 hx
  have hy' := mem_exactPeriodSolutions_iff_mulVec.1 hy
  by_contra hne
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 hne
  have : Nonempty ι := ⟨t₀⟩
  -- Compare with the coordinate where `x - y` has the largest valuation.
  obtain ⟨s, hs⟩ := Finite.exists_max fun t => v ((x t - y t : v.integer) : E)
  have hD0 : v ((x s - y s : v.integer) : E) ≠ 0 := by
    refine ne_of_gt ((pos_iff_ne_zero.2 ?_).trans_le (hs t₀))
    rw [Ne, Valuation.zero_iff, ZeroMemClass.coe_eq_zero, sub_eq_zero]
    exact ht₀
  have hD := (mem_periodIdeal hp0).1 (hxy s)
  have key (t : ι) :
      v (((Lᵀ *ᵥ (x - y)) t : v.integer) : E) < v ((x s - y s : v.integer) : E) := by
    rw [mulVec_sub, Pi.sub_apply]
    exact valuation_sub_lt_of_pow_eq hp1 hr (hw t) (hx' t) (hy' t) hD0 hD (hs t)
  exact (v.map_lt_of_forall_map_mulVec_lt ((isUnit_transpose _).2 hL) key s).false

/-- The Newton step for Fontaine's equations: if `ϖ ^ n` lies in the period ideal and
`x' ≡ x` modulo `ϖ ^ n`, then `x ↦ ϖ ^ k • (Lᵀ *ᵥ x - x ^ p / (-p) ^ w)` is linearised by
`ϖ ^ k • Lᵀ` modulo `ϖ ^ (n + k + 1)`. -/
private lemma pow_dvd_sub_sub_mulVec_frobLift [Fact p.Prime] (hp0 : (p : E) ≠ 0)
    (hp1 : v (p : E) < 1) (hr : r < p) {ϖ : v.integer} (hϖ : Irreducible ϖ) (k : ℕ) {n : ℕ}
    (hn : ϖ ^ n ∈ v.periodIdeal p r) {x x' : ι → v.integer} {t : ι} (hw : w t ≤ r)
    (hx : x t ∈ v.periodFiltrationIdeal p (w t)) (hx' : x' t ∈ v.periodFiltrationIdeal p (w t))
    (hxx' : ϖ ^ n ∣ x' t - x t) :
    ϖ ^ (n + k + 1) ∣ (ϖ ^ k • (Lᵀ *ᵥ x' - fun s => frobLift p (w s) (x' s))) t -
      (ϖ ^ k • (Lᵀ *ᵥ x - fun s => frobLift p (w s) (x s))) t - ((ϖ ^ k • Lᵀ) *ᵥ (x' - x)) t := by
  have hd : ϖ ^ n ∣ x t - x' t := by rw [← neg_sub, dvd_neg]; exact hxx'
  have hlt := valuation_sub_lt_of_pow_eq hp1 hr hw (frobLift_spec hx).symm
    (frobLift_spec hx').symm
    (by rw [Ne, Valuation.zero_iff, ZeroMemClass.coe_eq_zero]; exact pow_ne_zero n hϖ.ne_zero)
    ((mem_periodIdeal hp0).1 hn)
    (by simpa [Algebra.algebraMap_ofSubsemiring_apply] using (integer.integers v).le_of_dvd hd)
  rw [show (ϖ ^ k • (Lᵀ *ᵥ x' - fun s => frobLift p (w s) (x' s))) t -
      (ϖ ^ k • (Lᵀ *ᵥ x - fun s => frobLift p (w s) (x s))) t - ((ϖ ^ k • Lᵀ) *ᵥ (x' - x)) t =
      ϖ ^ k * (frobLift p (w t) (x t) - frobLift p (w t) (x' t)) by
    simp only [smul_mulVec, mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
    show n + k + 1 = k + (n + 1) by ring, pow_add, pow_succ']
  exact mul_dvd_mul_left _ (mul_dvd_of_valuation_lt hϖ hlt)

/-- **Existence of exact lifts.** If the integers of `v` form a complete discrete valuation
ring and `L` is invertible, every tuple `x₀` solving Fontaine's equations modulo the period ideal
after division by `(-p) ^ w t` is congruent modulo the period ideal to an exact solution. -/
theorem exists_mem_exactPeriodSolutions [Fact p.Prime] [DecidableEq ι]
    [IsDiscreteValuationRing v.integer] [IsPrecomplete (maximalIdeal v.integer) v.integer]
    (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r < p) (hw : ∀ t, w t ≤ r) (hL : IsUnit L)
    {x₀ : ι → v.integer} (hx₀ : ∀ t, ∃ z : v.integer, x₀ t ^ p = (-(p : v.integer)) ^ w t * z ∧
      z - (Lᵀ *ᵥ x₀) t ∈ v.periodIdeal p r) :
    ∃ x ∈ v.exactPeriodSolutions p w L, ∀ t, x t - x₀ t ∈ v.periodIdeal p r := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible v.integer
  have hϖm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  -- The period ideal is `(ϖ ^ (k + 1))` for some `k`.
  obtain ⟨N, hN⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (periodIdeal_ne_bot hp0 hp1) hϖ
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h =>
    periodIdeal_ne_top hp0 (by simpa [h] using hN)
  have hmem {a : v.integer} : a ∈ v.periodIdeal p r ↔ ϖ ^ (k + 1) ∣ a := by
    rw [hN, Ideal.mem_span_singleton]
  have : IsAdicComplete (Ideal.span {ϖ}) v.integer :=
    hϖm ▸ { toIsHausdorff := inferInstance, toIsPrecomplete := inferInstance }
  have hdet : IsUnit Lᵀ.det := (isUnit_iff_isUnit_det _).1 ((isUnit_transpose _).2 hL)
  -- On the class of `x₀` modulo the period ideal, `x ^ p` is divisible by `(-p) ^ w`.
  have hfil {x : ι → v.integer} (hx : ∀ t, ϖ ^ (k + 1) ∣ x t - x₀ t) (t : ι) :
      x t ∈ v.periodFiltrationIdeal p (w t) := by
    obtain ⟨z, hz, -⟩ := hx₀ t
    rw [← sub_add_cancel (x t) (x₀ t)]
    exact add_mem (periodIdeal_le_periodFiltrationIdeal (hw t) (hmem.2 (hx t)))
      (mem_periodFiltrationIdeal.2 (valuation_pow_le_of_pow_eq hz))
  -- Fontaine's equations are the zeros of `A x = ϖ ^ k • (Lᵀ *ᵥ x - x ^ p / (-p) ^ w)`, to which
  -- Newton's method applies with Jacobian `ϖ ^ k • Lᵀ`, inverse up to `ϖ ^ k` by `Lᵀ⁻¹`.
  have ht (t : ι) :
      ϖ ^ (2 * k + 1) ∣ (ϖ ^ k • (Lᵀ *ᵥ x₀ - fun s => frobLift p (w s) (x₀ s))) t := by
    obtain ⟨z, hz, hzx⟩ := hx₀ t
    rw [show 2 * k + 1 = k + (k + 1) by ring, pow_add, Pi.smul_apply, smul_eq_mul]
    refine mul_dvd_mul_left _ ?_
    rw [Pi.sub_apply, ← neg_sub, dvd_neg,
      mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 (natCast_ne_zero hp0)))
        ((frobLift_spec (hfil (fun _ => by simp) t)).trans hz)]
    exact hmem.1 hzx
  obtain ⟨x, ⟨hxx₀, hAx⟩, -⟩ := IsAdicComplete.existsUnique_eq_zero_of_mul_eq_pow_smul
    (fun _ _ h => mul_left_cancel₀ hϖ.ne_zero h)
    (fun x => ϖ ^ k • (Lᵀ *ᵥ x - fun s => frobLift p (w s) (x s)))
    (by rw [Matrix.mul_smul, nonsing_inv_mul _ hdet]) x₀ ht
    fun x x' hx hx' n hn hxx' t => pow_dvd_sub_sub_mulVec_frobLift hp0 hp1 hr hϖ k
      (hmem.2 (pow_dvd_pow ϖ hn)) (hw t) (hfil hx t) (hfil hx' t) (hxx' t)
  refine ⟨x, mem_exactPeriodSolutions_iff_mulVec.2 fun t => ?_, fun t => hmem.2 (hxx₀ t)⟩
  have h := congrFun hAx t
  rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, Pi.sub_apply, sub_eq_zero] at h
  rw [← frobLift_spec (hfil hxx₀ t), h.resolve_left (pow_ne_zero _ hϖ.ne_zero)]

namespace PeriodTruncation

variable [Fact p.Prime] [DecidableEq ι] {W : Type*} [CommRing W] {σ : W →+* W}
  [Algebra W v.integer]
  (hσ : DeltaRing.IsFrobeniusLift p σ) (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  (hr : r + 1 < p)

local notation "A" => filteredFrobeniusModule v p r hσ hp0 hp1 hr

variable {M : FilteredFrobeniusModule.{u} σ (p : W)} {k : Type*} [CommSemiring k]
  [Module k M] [Algebra k (v.PeriodTruncation p r)]
  [LinearMap.CompatibleSMul M (v.PeriodTruncation p r) W k]
  (b : Module.Basis ι k M) (hw : ∀ t, w t ≤ r)
  (hfil : ∀ i, M.fil i = Submodule.span W (b '' {t | i ≤ (w t : ℤ)}))
  (hL : ∀ s t, Ideal.Quotient.mk (v.periodIdeal p r) (L s t) =
    algebraMap k (v.PeriodTruncation p r) (b.repr (M.phi (w t)
      ⟨b t, mem_fil_of_fil_eq_span hfil t⟩) s))

/-- Reduction of exact solutions to filtered Frobenius morphisms into the truncation is
injective when the lifted Frobenius matrix is invertible. -/
theorem reduceExactSolution_injective (hLu : IsUnit L) :
    Function.Injective (reduceExactSolution hσ hp0 hp1 hr b hw hfil hL) := by
  intro x y hxy
  refine Subtype.ext (eq_of_mem_exactPeriodSolutions hp0 hp1 (by omega) hw hLu x.property
    y.property fun t => Ideal.Quotient.eq.1 ?_)
  rw [← reduceExactSolution_hom_apply hσ hp0 hp1 hr b hw hfil hL x t, hxy,
    reduceExactSolution_hom_apply]

/-- Over a complete discrete valuation ring, every filtered Frobenius morphism into the
truncation is the reduction of an exact solution, for an invertible lifted Frobenius matrix. -/
theorem reduceExactSolution_surjective [IsDiscreteValuationRing v.integer]
    [IsPrecomplete (maximalIdeal v.integer) v.integer] (hLu : IsUnit L) :
    Function.Surjective (reduceExactSolution hσ hp0 hp1 hr b hw hfil hL) := by
  intro f
  choose x₀ hx₀ using fun t => Ideal.Quotient.mk_surjective (I := v.periodIdeal p r) (f.hom (b t))
  have happrox := (existsUnique_hom_apply_eq_mk_iff hσ hp0 hp1 hr b hw hfil hL x₀).1
    ⟨f, fun t => (hx₀ t).symm, fun g hg => FilteredFrobeniusModule.hom_ext_of_span_range_eq_top
      (FilteredFrobeniusModule.span_range_eq_top_of_fil_eq_span hfil)
      fun t => (hg t).trans (hx₀ t)⟩
  obtain ⟨x, hx, hxx₀⟩ := exists_mem_exactPeriodSolutions hp0 hp1 (by omega) hw hLu happrox
  refine ⟨⟨x, hx⟩, (reduceExactSolution_eq_iff hσ hp0 hp1 hr b hw hfil hL _ f).2 fun t => ?_⟩
  rw [← hx₀ t]
  exact Ideal.Quotient.eq.2 (by simpa using neg_mem (hxx₀ t))

/-- **Fontaine's unique lifting.** Over a complete discrete valuation ring and for an invertible
lifted Frobenius matrix, reduction identifies exact solutions with filtered Frobenius morphisms
into the truncation. -/
noncomputable def exactPeriodSolutionsEquiv [IsDiscreteValuationRing v.integer]
    [IsPrecomplete (maximalIdeal v.integer) v.integer] (hLu : IsUnit L) :
    v.exactPeriodSolutions p w L ≃ (M ⟶ A) :=
  Equiv.ofBijective (reduceExactSolution hσ hp0 hp1 hr b hw hfil hL)
    ⟨reduceExactSolution_injective hσ hp0 hp1 hr b hw hfil hL hLu,
      reduceExactSolution_surjective hσ hp0 hp1 hr b hw hfil hL hLu⟩

@[simp]
theorem exactPeriodSolutionsEquiv_apply [IsDiscreteValuationRing v.integer]
    [IsPrecomplete (maximalIdeal v.integer) v.integer] (hLu : IsUnit L)
    (x : v.exactPeriodSolutions p w L) :
    exactPeriodSolutionsEquiv hσ hp0 hp1 hr b hw hfil hL hLu x =
      reduceExactSolution hσ hp0 hp1 hr b hw hfil hL x :=
  (rfl)

include hw hL in
/-- The number of exact solutions is the number of filtered Frobenius morphisms into the
truncation; in particular it does not depend on the choice of invertible permitted lift `L`.
When `M` is generating, every permitted lift is invertible
(`Valuation.PeriodTruncation.isUnit_of_mk_eq_repr_phi`). -/
theorem natCard_exactPeriodSolutions [IsDiscreteValuationRing v.integer]
    [IsPrecomplete (maximalIdeal v.integer) v.integer] (hLu : IsUnit L) :
    Nat.card (v.exactPeriodSolutions p w L) = Nat.card (M ⟶ A) :=
  Nat.card_congr (exactPeriodSolutionsEquiv hσ hp0 hp1 hr b hw hfil hL hLu)

end PeriodTruncation

end Valuation
