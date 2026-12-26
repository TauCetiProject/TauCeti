/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PeriodTruncation.Solutions
public import Mathlib.RingTheory.Henselian
import TauCeti.RingTheory.Henselian.AffineSystem
import TauCeti.RingTheory.Valuation.FinsetDvd
import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Unique lifting of Fontaine's period solutions

In a Henselian valuation ring, every approximate period solution for an invertible lifted
Frobenius matrix admits a unique exact lift in its class modulo the period ideal. Thus
reduction identifies the exact integral solutions with filtered Frobenius morphisms into
the period truncation, independently of the permitted coefficient lifts.

For a generating module the bijection `reduceExactSolution_bijective` gives an equivalence
`e` by `Equiv.ofBijective`. Transport the vector space structure on the morphisms using
`e.addCommGroup` and `e.addEquiv.module (ZMod p)` from Mathlib's transfer API. Addition
of exact solutions need not agree with addition of their coordinates.

For nonzero error, choose a nonzero common divisor `d` in the period ideal. On writing the new
tuple as `x + d • y` and dividing the equations by `d` and the respective powers of `-p`,
the correction system reduces to an invertible affine system in `y`. The strict cutoff
makes the leading coefficients vanish in the residue field. The mixed terms vanish by
divisibility of the binomial coefficients by `p`. This argument uses multivariate Hensel
lifting and does not require discreteness or completeness of the extension field.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French
  Conference on Geometry (1993), §3.4, Lemma 2 and sublemma.
-/

public section

open IsLocalRing Matrix MvPolynomial

universe u

namespace Valuation

variable {E : Type u} {Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation E Γ₀} {p r : ℕ} [hp : Fact p.Prime] {ι : Type*}

namespace PeriodTruncation

variable (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  {i : ℕ} {x d : v.integer}

include hp0 hp1 in
private lemma mixed_term_lt (hi : i < p) (hx : x ∈ v.periodFiltrationIdeal p i)
    (hd : d ∈ v.periodFiltrationIdeal p i) {k : ℕ} (hk : k < p) :
    v (x : E) ^ k * v (d : E) ^ (p - 1 - k) * v (p : E) < v (p : E) ^ i := by
  have hpos := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hp0)
  rw [mem_periodFiltrationIdeal] at hx hd
  -- After taking p-th powers the mixed monomial contributes at most (v p ^ i) ^ (p - 1).
  apply (pow_lt_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).mp
  rw [mul_pow, mul_pow, pow_right_comm _ k, pow_right_comm _ (p - 1 - k)]
  calc
    _ ≤ (v (p : E) ^ i) ^ k * (v (p : E) ^ i) ^ (p - 1 - k) * v (p : E) ^ p :=
      mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le hx _) (pow_le_pow_left₀ zero_le hd _))
        le_rfl
    _ < (v (p : E) ^ i) ^ (p - 1) * v (p : E) ^ i := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ p - 1)]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hpos hp1 hi)
        (pow_pos (pow_pos hpos _) _)
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]

include hp0 hp1 in
private lemma exists_scaled_coeff (hi : i ≤ r) (hir : i < p)
    (hx : x ∈ v.periodFiltrationIdeal p i) (hd : d ∈ v.periodIdeal p r)
    (k : ℕ) (hk : k < p) :
    ∃ c : v.integer, residue _ c = 0 ∧
      x ^ k * d ^ (p - 1 - k) * (p.choose k : v.integer) = (-(p : v.integer)) ^ i * c := by
  have hlt : v (x : E) ^ k * v (d : E) ^ (p - 1 - k) * v (p.choose k : E) < v (p : E) ^ i := by
    by_cases hk0 : k = 0
    · simp only [hk0, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        map_one, mul_one]
      exact ((mem_periodIdeal hp0).mp hd).trans_le
        (pow_le_pow_right_of_le_one hp1.le hi)
    have hchoose : v (p.choose k : E) ≤ v (p : E) := by
      obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp.out hk0 hk
      rw [hm, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right zero_le (v.map_natCast_le_one m)
    exact (mul_le_mul_right hchoose _).trans_lt
      (mixed_term_lt hp0 hp1 hir hx (periodIdeal_le_periodFiltrationIdeal hi hd) hk)
  have hdiv : DvdNotUnit ((-(p : v.integer)) ^ i)
      (x ^ k * d ^ (p - 1 - k) * (p.choose k : v.integer)) :=
    (integer.integers v).dvdNotUnit_iff_lt.mpr (by
      simpa [Algebra.algebraMap_ofSubsemiring_apply] using hlt)
  obtain ⟨-, c, hc, heq⟩ := hdiv
  exact ⟨c, (residue_eq_zero_iff _).mpr hc, heq⟩

include hp0 hp1 in
private lemma exists_correctionPolynomial (hi : i ≤ r) (hir : i < p)
    (hx : x ∈ v.periodFiltrationIdeal p i) (hd : d ∈ v.periodIdeal p r) (t : ι) :
    ∃ q : MvPolynomial ι v.integer, MvPolynomial.map (residue _) q = 0 ∧
      ∀ y : ι → v.integer, (x + d * y t) ^ p =
        x ^ p + (-(p : v.integer)) ^ i * d * eval y q := by
  choose! c hc heq using exists_scaled_coeff hp0 hp1 hi hir hx hd
  refine ⟨∑ k ∈ Finset.range p, C (c k) * X t ^ (p - k), ?_, fun y ↦ ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by simp [hc k (Finset.mem_range.mp hk)]
  rw [add_pow, Finset.sum_range_succ, add_comm]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, map_sum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkp := Finset.mem_range.mp hk
  have hd' : d ^ (p - k) = d ^ (p - 1 - k) * d := by
    rw [← pow_succ, show p - 1 - k + 1 = p - k by omega]
  rw [map_mul, eval_C, map_pow, eval_X, mul_pow, hd']
  linear_combination d * y t ^ (p - k) * heq k hkp

variable [Fintype ι] {w : ι → ℕ} {L : Matrix ι ι v.integer}
  (hr : r < p) (hw : ∀ t, w t ≤ r)

include hp0 hp1 hr hw in
private lemma exists_correction_system {x e : ι → v.integer} (hd : d ∈ v.periodIdeal p r)
    (hd0 : d ≠ 0)
    (hx : ∀ t, x t ^ p = (-(p : v.integer)) ^ w t * ((Lᵀ *ᵥ x) t + d * e t)) :
    ∃ f : ι → MvPolynomial ι v.integer,
      (∀ t, MvPolynomial.map (residue _) (f t) =
        (Lᵀ.map (residue _)).toMvPolynomial t - C (residue _ (e t))) ∧
      ∀ y : ι → v.integer, x + d • y ∈ v.exactPeriodSolutions p w L ↔
        ∀ t, eval y (f t) = 0 := by
  have hfil (t : ι) : x t ∈ v.periodFiltrationIdeal p (w t) := by
    rw [mem_periodFiltrationIdeal]
    have h := (integer.integers v).le_of_dvd (dvd_of_mul_right_eq _ (hx t).symm)
    simpa [Algebra.algebraMap_ofSubsemiring_apply] using h
  choose q hq hq' using fun t ↦
    exists_correctionPolynomial hp0 hp1 (hw t) ((hw t).trans_lt hr) (hfil t) hd t
  refine ⟨fun t ↦ Lᵀ.toMvPolynomial t - C (e t) - q t, fun t ↦ ?_, fun y ↦ ?_⟩
  · simp [hq, Matrix.toMvPolynomial_map]
  have hpne : (p : v.integer) ≠ 0 :=
    fun h ↦ hp0 (by simpa using congrArg (fun z : v.integer ↦ (z : E)) h)
  rw [mem_exactPeriodSolutions]
  simp only [← Matrix.transpose_apply L, ← Matrix.mulVec_apply_eq_sum]
  refine forall_congr' fun t ↦ ?_
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq' t, hx t,
    _root_.map_sub, eval_C, Matrix.toMvPolynomial_eval_eq_apply]
  rw [← mul_eq_zero_iff_left
    (mul_ne_zero (pow_ne_zero (w t) (neg_ne_zero.mpr hpne)) hd0)]
  constructor <;> intro h <;> linear_combination -h

section Matrix

variable [DecidableEq ι]

include hp0 hp1 hr hw in
/-- Exact solutions agreeing modulo the strict period ideal are equal, even without
a Henselian hypothesis. -/
theorem eq_of_mk_eq_of_mem_exactPeriodSolutions (hL : IsUnit L)
    {x z : ι → v.integer} (hx : x ∈ v.exactPeriodSolutions p w L)
    (hz : z ∈ v.exactPeriodSolutions p w L)
    (heq : ∀ t, Ideal.Quotient.mk (v.periodIdeal p r) (z t) = Ideal.Quotient.mk _ (x t)) :
    z = x := by
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := TauCeti.PreValuationRing.exists_forall_dvd fun t ↦ z t - x t
  let d := z j - x j
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (sub_ne_zero.mpr hi) (hj i)
  choose y hy using hj
  have hyj : y j = 1 := mul_left_cancel₀ hd0 ((hy j).symm.trans (mul_one d).symm)
  have hxy : x + d • y = z := by
    funext t
    exact (eq_add_of_sub_eq' (hy t)).symm
  obtain ⟨f, hf, hf'⟩ := exists_correction_system hp0 hp1 hr hw (L := L) (x := x)
    (e := 0) (Ideal.Quotient.eq.mp (heq j)) hd0 (fun t ↦ by
      simpa [mulVec_apply_eq_sum] using (mem_exactPeriodSolutions.mp hx t))
  have hroot := (hf' y).mp (hxy.symm ▸ hz)
  have hB : IsUnit (Lᵀ.map (residue _)) := by simpa using hL
  have hzero : residue _ ∘ y = 0 := by
    apply mulVec_injective_of_isUnit hB
    rw [mulVec_zero]
    funext t
    have ht := congrArg (residue _) (hroot t)
    rw [eval₂_comp, eval₂_eq_eval_map, hf] at ht
    simpa [toMvPolynomial_eval_eq_apply] using ht
  simpa [hyj] using congrFun hzero j

include hp0 hp1 hr hw in
/-- The divided equations modulo the period ideal have unique integral lifts when the
lifted matrix is invertible. The coordinates are prescribed modulo the full period ideal,
which need not be principal. -/
theorem existsUnique_exactPeriodSolution [HenselianLocalRing v.integer] (hL : IsUnit L)
    (x : ι → v.integer)
    (hx : ∀ t, ∃ z : v.integer, x t ^ p = (-(p : v.integer)) ^ w t * z ∧
      z - (Lᵀ *ᵥ x) t ∈ v.periodIdeal p r) :
    ∃! z : v.exactPeriodSolutions p w L,
      ∀ t, Ideal.Quotient.mk (v.periodIdeal p r) (z.val t) = Ideal.Quotient.mk _ (x t) := by
  refine existsUnique_of_exists_of_unique ?_ fun z z' hz hz' ↦
    Subtype.ext (eq_of_mk_eq_of_mem_exactPeriodSolutions hp0 hp1 hr hw hL z'.property z.property
      (fun t ↦ (hz t).trans (hz' t).symm))
  choose a ha herr using hx
  by_cases he : ∀ t, a t = (Lᵀ *ᵥ x) t
  · refine ⟨⟨x, mem_exactPeriodSolutions.mpr fun t ↦ ?_⟩, fun _ ↦ rfl⟩
    simpa [he, mulVec_apply_eq_sum] using ha t
  push Not at he
  obtain ⟨i, hi⟩ := he
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := TauCeti.PreValuationRing.exists_forall_dvd fun t ↦ a t - (Lᵀ *ᵥ x) t
  have hd0 := ne_zero_of_dvd_ne_zero (sub_ne_zero.mpr hi) (hj i)
  choose e he using hj
  obtain ⟨f, hf, hf'⟩ := exists_correction_system hp0 hp1 hr hw
    (L := L) (x := x) (e := e) (herr j) hd0 fun t ↦ by rw [ha, ← eq_add_of_sub_eq' (he t)]
  have hB : IsUnit (Lᵀ.map (residue _)) := by simpa using hL
  obtain ⟨y, hy, -⟩ :=
    TauCeti.HenselianLocalRing.existsUnique_eval_eq_zero_of_map_eq_affine hB hf
  refine ⟨⟨_, (hf' y).mpr hy⟩, fun t ↦ Ideal.Quotient.eq.mpr ?_⟩
  simp only [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (herr j)

end Matrix

open CategoryTheory TauCeti FilteredFrobeniusModule

section Reduction

variable {W : Type*} [CommRing W] {σ : W →+* W} [Algebra W v.integer]
  (hσ : DeltaRing.IsFrobeniusLift p σ) (hr' : r + 1 < p)
  {M : FilteredFrobeniusModule.{u} σ (p : W)} {k : Type*} [CommRing k]
  [Algebra W k] [Module k M] [IsScalarTower W k M]
  [Algebra k (v.PeriodTruncation p r)]
  [LinearMap.CompatibleSMul M (v.PeriodTruncation p r) W k]
  (b : Module.Basis ι k M)
  (hfil : ∀ i, M.fil i = Submodule.span W (b '' {t | i ≤ (w t : ℤ)}))
  (hL : ∀ s t, Ideal.Quotient.mk (v.periodIdeal p r) (L s t) =
    algebraMap k (v.PeriodTruncation p r) (b.repr (M.phi (w t)
      ⟨b t, mem_fil_of_fil_eq_span hfil t⟩) s))

/-- For a generating filtered module and any permitted lift of its Frobenius matrix, reduction
is a bijection from exact integral solutions to filtered Frobenius morphisms. In particular,
two choices of coefficient lifts give equinumerous solution sets. -/
theorem reduceExactSolution_bijective [HenselianLocalRing v.integer] (h : M.IsGenerating) :
    Function.Bijective (reduceExactSolution hσ hp0 hp1 hr' b hw hfil hL) := by
  classical
  rw [Function.bijective_iff_existsUnique]
  intro f
  choose x hx using fun t ↦ Ideal.Quotient.mk_surjective
    (f.hom (b t) : v.PeriodTruncation p r)
  have happ := (existsUnique_hom_apply_eq_mk_iff hσ hp0 hp1 hr' b hw hfil hL x).mp
    ⟨f, fun t ↦ (hx t).symm, fun _ hg ↦
      hom_ext_of_span_range_eq_top (span_range_eq_top_of_fil_eq_span hfil)
        fun t ↦ (hg t).trans (hx t)⟩
  have hu := isUnit_of_mk_eq_repr_phi hp0 h b hfil hL
  refine (existsUnique_congr fun z ↦ ?_).mpr
    (existsUnique_exactPeriodSolution hp0 hp1 (by omega) hw hu x happ)
  rw [reduceExactSolution_eq_iff]
  exact forall_congr' fun t ↦ by rw [hx]; exact eq_comm

end Reduction

end PeriodTruncation

end Valuation
