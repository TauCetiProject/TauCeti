/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PeriodTruncation.Solutions
public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RingTheory.Henselian.AffineSystem
import TauCeti.RingTheory.Valuation.FinsetDvd
import TauCeti.RingTheory.Valuation.PowSubPow

/-!
# Unique lifts of Fontaine's truncated period solutions

Let `L` be an invertible matrix over the integers `𝒪` of a valuation `v` with `0 < v p < 1`,
and let `w` be weights in `[0, r]` with `r < p`. Fontaine's exact solutions are the tuples `x`
over `𝒪` with `x t ^ p = (-p) ^ w t * (Lᵀ *ᵥ x) t` for every `t`
(`Valuation.exactPeriodSolutions`). We study lifts of solutions of the divided equations
modulo the period ideal `𝔟 = {x | v₀ x > r / (p - 1)}`.

* Uniqueness holds over every valuation ring: two exact solutions congruent modulo `𝔟` are
  equal (`Valuation.eq_of_mem_exactPeriodSolutions`).
  The contraction estimate `Valuation.map_add_pow_sub_pow_lt` shows that divided Frobenius
  strictly improves congruences finer than `𝔟`, while the invertible matrix preserves them.
* Over a Henselian valuation ring, each tuple solving the divided equations modulo `𝔟` is
  congruent to a unique exact solution (`Valuation.existsUnique_exactPeriodSolutions_mk_eq`).
  Choose a divided error `d` dividing all the others. Substitution of `x + d • y` gives a
  correction system whose reduction is affine in `y` with invertible linear part `Lᵀ` modulo
  the maximal ideal. The strict cutoff and divisibility of the mixed binomial coefficients
  by `p` make the nonlinear terms vanish. Multivariate Hensel lifting then yields a correction.

For reduction to filtered Frobenius morphisms, assume `r + 1 < p`.
For a module `M` killed by `p` with an adapted basis and a permitted lift `L` of its divided
Frobenius matrix, `Valuation.PeriodTruncation.reduceExactSolution` reduces exact solutions to
filtered Frobenius morphisms `M ⟶ A` into the truncation. It is injective for invertible `L`,
and bijective when `𝒪` is moreover Henselian
(`Valuation.PeriodTruncation.exactPeriodSolutionsEquiv`). Thus the number of exact solutions
is independent of the invertible permitted lift. For a generating module every permitted lift
is invertible (`Valuation.PeriodTruncation.isUnit_of_mk_eq_repr_phi`), so over a Henselian
valuation ring reduction is bijective for every permitted lift
(`Valuation.PeriodTruncation.reduceExactSolution_bijective`). If `p` generates a maximal ideal of
the coefficient ring, then for every finite generating module `M` killed by `p` and supported in
`[0, r]` there are weights at most `r` and a matrix over the coefficient ring, invertible over `𝒪`,
whose exact solutions over a Henselian `𝒪` biject with the morphisms `M ⟶ A`; the coordinates of a
solution give the values of the morphism on a family spanning `M`
(`Valuation.PeriodTruncation.exists_exactPeriodSolutions_bijective`).

Transport the vector space structure on morphisms along this equivalence `e` using
`e.addCommGroup` and `e.addEquiv.module (ZMod p)` from Mathlib's transfer API. Addition
of exact solutions need not agree with addition of their coordinates.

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
  exact map_add_pow_sub_pow_lt hp1 (hi.trans_lt hr)
    (mem_periodFiltrationIdeal.mp (mem_periodFiltrationIdeal_iff_dvd.mpr ⟨zy, hy⟩)) hxy hD0 hD'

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
  obtain ⟨g, hg⟩ := (isUnit_transpose _).2 hL
  refine (((integer.integers v).forall_map_mulVec_lt_iff g
    (u := algebraMap v.integer E ∘ (x - y))).1 (fun t ↦ ?_) s).false
  rw [GeneralLinearGroup.val_map_apply, hg, ← RingHom.map_mulVec]
  simpa only [Function.comp_apply, Pi.sub_apply, Algebra.algebraMap_ofSubsemiring_apply] using key t

section Henselian

open MvPolynomial

variable [hp : Fact p.Prime] (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  {i : ℕ} {x d : v.integer}

include hp0 hp1 in
private lemma mixed_term_lt (hi : i < p) (hx : x ∈ v.periodFiltrationIdeal p i)
    (hd : d ∈ v.periodFiltrationIdeal p i) {k : ℕ} (hk : k < p) :
    v (x : E) ^ k * v (d : E) ^ (p - 1 - k) * v (p : E) < v (p : E) ^ i := by
  have hpos := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hp0)
  have h := pow_mul_pow_le_of_mem_periodFiltrationIdeal hx hd k (p - 1 - k)
  rw [Nat.add_sub_of_le (by omega : k ≤ p - 1)] at h
  rw [mul_comm]
  exact mul_lt_pow_of_pow_le hp1 hi (pow_pos hpos i) h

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

omit [Fintype ι] in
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

variable [DecidableEq ι] (hr : r < p) (hw : ∀ t, w t ≤ r)

include hp0 hp1 hr hw in
/-- Over a Henselian valuation ring, if the lifted matrix `L` is invertible, each tuple solving
the divided equations modulo the period ideal has a unique exact lift in its congruence class. -/
theorem existsUnique_exactPeriodSolutions_mk_eq [HenselianLocalRing v.integer] (hL : IsUnit L)
    (x : ι → v.integer)
    (hx : ∀ t, ∃ z : v.integer, x t ^ p = (-(p : v.integer)) ^ w t * z ∧
      z - (Lᵀ *ᵥ x) t ∈ v.periodIdeal p r) :
    ∃! z : v.exactPeriodSolutions p w L,
      ∀ t, Ideal.Quotient.mk (v.periodIdeal p r) (z.val t) = Ideal.Quotient.mk _ (x t) := by
  refine existsUnique_of_exists_of_unique ?_ fun z z' hz hz' ↦
    Subtype.ext (eq_of_mem_exactPeriodSolutions hp0 hp1 hr hw hL z.property z'.property
      fun t ↦ Ideal.Quotient.eq.mp ((hz t).trans (hz' t).symm))
  choose a ha herr using hx
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨⟨x, mem_exactPeriodSolutions_iff_mulVec.mpr (isEmptyElim ·)⟩, fun _ ↦ rfl⟩
  obtain ⟨j, hj⟩ := PreValuationRing.exists_forall_dvd fun t ↦ a t - (Lᵀ *ᵥ x) t
  let d := a j - (Lᵀ *ᵥ x) j
  have hd : d ∈ v.periodIdeal p r := herr j
  choose e he using hj
  have hfil (t : ι) : x t ∈ v.periodFiltrationIdeal p (w t) :=
    mem_periodFiltrationIdeal_iff_dvd.mpr ⟨a t, ha t⟩
  choose q hq hq' using fun t ↦
    exists_correctionPolynomial hp0 hp1 (hw t) ((hw t).trans_lt hr) (hfil t) hd t
  let f := fun t ↦ Lᵀ.toMvPolynomial t - C (e t) - q t
  have hf (t : ι) : MvPolynomial.map (residue _) (f t) =
      (Lᵀ.map (residue _)).toMvPolynomial t - C (residue _ (e t)) := by
    simp [f, hq, Matrix.toMvPolynomial_map]
  have hB : IsUnit (Lᵀ.map (residue _)) := by simpa using hL
  obtain ⟨y, hy, -⟩ :=
    TauCeti.HenselianLocalRing.existsUnique_eval_eq_zero_of_map_eq_affine hB hf
  refine ⟨⟨x + d • y, mem_exactPeriodSolutions_iff_mulVec.mpr fun t ↦ ?_⟩, fun t ↦ ?_⟩
  · have ht := hy t
    simp only [f, _root_.map_sub, eval_C, Matrix.toMvPolynomial_eval_eq_apply] at ht
    have hat : a t = (Lᵀ *ᵥ x) t + d * e t := eq_add_of_sub_eq' (he t)
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq' t, ha, hat]
    linear_combination -((-(p : v.integer)) ^ w t * d) * ht
  · simp only [Ideal.Quotient.eq, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hd

end Henselian

namespace PeriodTruncation

variable [Fact p.Prime] {W : Type*} [CommRing W] {σ : W →+* W}
  [Algebra W v.integer]
  (hσ : DeltaRing.IsFrobeniusLift p σ) (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  (hr : r + 1 < p)

local notation "A" => filteredFrobeniusModule v p r hσ hp0 hp1 hr

variable {M : FilteredFrobeniusModule.{u} σ (p : W)}

section Invertible

variable [DecidableEq ι] {k : Type*} [CommSemiring k]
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

/-- Over a Henselian valuation ring, every filtered Frobenius morphism into the
truncation is the reduction of an exact solution, for an invertible lifted Frobenius matrix. -/
theorem reduceExactSolution_surjective [HenselianLocalRing v.integer] (hLu : IsUnit L) :
    Function.Surjective (reduceExactSolution hσ hp0 hp1 hr b hw hfil hL) := by
  intro f
  choose x₀ hx₀ using fun t => Ideal.Quotient.mk_surjective (I := v.periodIdeal p r) (f.hom (b t))
  have happrox := (existsUnique_hom_apply_eq_mk_iff hσ hp0 hp1 hr b hw hfil hL x₀).1
    ⟨f, fun t => (hx₀ t).symm, fun g hg => FilteredFrobeniusModule.hom_ext_of_span_range_eq_top
      (FilteredFrobeniusModule.span_range_eq_top_of_fil_eq_span hfil)
      fun t => (hg t).trans (hx₀ t)⟩
  obtain ⟨x, hxx₀, -⟩ :=
    existsUnique_exactPeriodSolutions_mk_eq hp0 hp1 (by omega) hw hLu x₀ happrox
  exact ⟨x, (reduceExactSolution_eq_iff hσ hp0 hp1 hr b hw hfil hL x f).2
    fun t => (hx₀ t).symm.trans (hxx₀ t).symm⟩

/-- **Fontaine's unique lifting.** Over a Henselian valuation ring and for an invertible
lifted Frobenius matrix, reduction identifies exact solutions with filtered Frobenius morphisms
into the truncation. -/
noncomputable def exactPeriodSolutionsEquiv [HenselianLocalRing v.integer] (hLu : IsUnit L) :
    v.exactPeriodSolutions p w L ≃ (M ⟶ A) :=
  Equiv.ofBijective (reduceExactSolution hσ hp0 hp1 hr b hw hfil hL)
    ⟨reduceExactSolution_injective hσ hp0 hp1 hr b hw hfil hL hLu,
      reduceExactSolution_surjective hσ hp0 hp1 hr b hw hfil hL hLu⟩

@[simp]
theorem exactPeriodSolutionsEquiv_apply [HenselianLocalRing v.integer] (hLu : IsUnit L)
    (x : v.exactPeriodSolutions p w L) :
    exactPeriodSolutionsEquiv hσ hp0 hp1 hr b hw hfil hL hLu x =
      reduceExactSolution hσ hp0 hp1 hr b hw hfil hL x :=
  (rfl)

include hw hL in
/-- Over a Henselian valuation ring, the number of exact solutions equals the number of
filtered Frobenius morphisms into the truncation, independently of the invertible permitted lift.
When `M` is generating, every permitted lift is invertible
(`Valuation.PeriodTruncation.isUnit_of_mk_eq_repr_phi`). -/
theorem natCard_exactPeriodSolutions [HenselianLocalRing v.integer] (hLu : IsUnit L) :
    Nat.card (v.exactPeriodSolutions p w L) = Nat.card (M ⟶ A) :=
  Nat.card_congr (exactPeriodSolutionsEquiv hσ hp0 hp1 hr b hw hfil hL hLu)

end Invertible

section Generating

variable {k : Type*} [CommRing k] [Algebra W k] [Module k M] [IsScalarTower W k M]
  [Algebra k (v.PeriodTruncation p r)] [LinearMap.CompatibleSMul M (v.PeriodTruncation p r) W k]
  (b : Module.Basis ι k M) (hw : ∀ t, w t ≤ r)
  (hfil : ∀ i, M.fil i = Submodule.span W (b '' {t | i ≤ (w t : ℤ)}))
  (hL : ∀ s t, Ideal.Quotient.mk (v.periodIdeal p r) (L s t) =
    algebraMap k (v.PeriodTruncation p r) (b.repr (M.phi (w t)
      ⟨b t, mem_fil_of_fil_eq_span hfil t⟩) s))

/-- Over a Henselian valuation ring, reduction is bijective for every permitted lift of the
Frobenius matrix of a generating filtered module. -/
theorem reduceExactSolution_bijective [HenselianLocalRing v.integer] (h : M.IsGenerating) :
    Function.Bijective (reduceExactSolution hσ hp0 hp1 hr b hw hfil hL) := by
  classical
  have hu := isUnit_of_mk_eq_repr_phi hp0 h b hfil hL
  -- The forward map of the equivalence is definitionally reduction.
  exact (exactPeriodSolutionsEquiv hσ hp0 hp1 hr b hw hfil hL hu).bijective

/-- **Exact solutions for a module killed by `p`.** Let `p` generate a maximal ideal of `W`, as in
`W(k)`, and let `M` be a finite generating filtered Frobenius module over `W`, killed by `p` and
supported in `[0, r]`. Then there are weights and an integral matrix over `W` for which reduction
of exact solutions over a henselian valuation ring is a bijection onto the period solutions. The
coordinates give the values on a family spanning `M`. -/
theorem exists_exactPeriodSolutions_bijective [HenselianLocalRing v.integer]
    (hWp : (Ideal.span {(p : W)}).IsMaximal) [Module.Finite W M] (hM : M.IsGenerating)
    (hpM : ∀ m : M, (p : W) • m = 0) (hsupp : M.IsSupportedIn 0 r) :
    ∃ (n : ℕ) (wt : Fin n → ℕ) (L : Matrix (Fin n) (Fin n) W) (e : Fin n → M)
      (Φ : v.exactPeriodSolutions p wt (L.map (algebraMap W v.integer)) → (M ⟶ A)),
      (∀ t, wt t ≤ r) ∧ IsUnit (L.map (algebraMap W v.integer)) ∧
      Submodule.span W (Set.range e) = ⊤ ∧ Function.Bijective Φ ∧
      ∀ x t, (Φ x).hom (e t) = Ideal.Quotient.mk (v.periodIdeal p r) (x.val t) := by
  let k := W ⧸ Ideal.span {(p : W)}
  let _ : Field k := Ideal.Quotient.field _
  let _ : Module k M := Module.IsTorsionBy.module (r := (p : W)) fun m => hpM m
  have : IsScalarTower W k M := Module.IsTorsionBySet.isScalarTower _
  have : Module.Finite k M := Module.Finite.of_restrictScalars_finite W k M
  let _ : Algebra k (v.PeriodTruncation p r) := Ideal.Quotient.algebraQuotientOfLEComap (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact natCast_mem_periodIdeal hp0 hp1 hr)
  have : IsScalarTower W k (v.PeriodTruncation p r) := .of_algebraMap_eq fun c => by
    -- `algebraQuotientOfLEComap` defines its algebra map as the `Ideal.quotientMap` of
    -- `algebraMap W v.integer`.
    change _ = Ideal.quotientMap (v.periodIdeal p r) (algebraMap W v.integer) _ (algebraMap W k c)
    rw [Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk, Ideal.Quotient.mk_algebraMap]
  obtain ⟨b, wt, hwt, hfil⟩ := hsupp.exists_basis_fil_eq_span (k := k) Ideal.Quotient.mk_surjective
  choose L hL using fun s t => Ideal.Quotient.mk_surjective
    (b.repr (M.phi (wt t) ⟨b t, mem_fil_of_fil_eq_span hfil t⟩) s)
  have hL' (s t) : Ideal.Quotient.mk (v.periodIdeal p r)
      ((Matrix.of L).map (algebraMap W v.integer) s t) =
      algebraMap k (v.PeriodTruncation p r)
        (b.repr (M.phi (wt t) ⟨b t, mem_fil_of_fil_eq_span hfil t⟩) s) := by
    rw [← hL, Matrix.map_apply, Matrix.of_apply, Ideal.Quotient.mk_algebraMap,
      ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  exact ⟨_, wt, Matrix.of L, b, reduceExactSolution hσ hp0 hp1 hr b hwt hfil hL', hwt,
    isUnit_of_mk_eq_repr_phi hp0 hM b hfil hL', span_range_eq_top_of_fil_eq_span hfil,
    reduceExactSolution_bijective hσ hp0 hp1 hr b hwt hfil hL' hM,
    reduceExactSolution_hom_apply hσ hp0 hp1 hr b hwt hfil hL'⟩

end Generating

end PeriodTruncation

end Valuation
