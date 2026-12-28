/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Reduction
public import TauCeti.RingTheory.Perfectoid.AMax.Theta
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Contraction
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic

import TauCeti.Algebra.Divisibility.Hom
import TauCeti.RingTheory.AdicCompletion.Quotient
import TauCeti.RingTheory.Ideal.Span.Pair
import TauCeti.RingTheory.Perfectoid.AMax.Frobenius.Twist
import TauCeti.RingTheory.Perfectoid.Ainf
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Regular.PrimePair

/-!
# Descent and contraction for `A_inf ⊆ A_max ⊆ B⁺_max`

Let `S` be a perfect ring of characteristic `p`, let `ε : S` and `ξ = xi p ε`, and suppose that `ξ`
is regular modulo `p` in `W(S)`. This file proves that divisibility by `p ^ k` in `A_max` and by
`ξ ^ n` in `B⁺_max` can be tested in `W(S)`, and that an element of `B⁺_max` lies in `A_max` if its
product with a monic polynomial in `ξ / p` does.

If moreover `W(S)` is `(p, ξ)`-adically precomplete, it deduces the contraction principle for
Frobenius `φ`. Let `u ∈ W(S)` and let `V` be a subset of `B⁺_max` contained in the image of `A_max`.
If every `v ∈ V` satisfies `ξ ^ n v = u φ(w)` for some `w ∈ V`, then `p ^ (n + 1) V` lies in the
image of `W(S)`.

## Main results

* `TauCeti.Perfectoid.AMax.natCast_pow_dvd_algebraMap_iff`: for `a ∈ W(S)`, `p ^ k` divides `a` in
  `A_max` exactly when `a ∈ (p, ξ) ^ k`.
* `TauCeti.Perfectoid.BMaxPlus.algebraMap_xi_pow_dvd_algebraMap_iff`: for `a ∈ W(S)`, `ξ ^ n`
  divides `a` in `B⁺_max` exactly when it does so in `W(S)`.
* `TauCeti.Perfectoid.BMaxPlus.mem_range_of_aeval_mul_mem_range`: if `F` is a monic polynomial over
  `W(S)` and `F(ξ / p) z` lies in `A_max`, then so does `z`.
* `TauCeti.Perfectoid.BMaxPlus.exists_algebraMap_eq_natCast_pow_mul_of_frobenius`: the contraction
  principle, when `W(S)` is `(p, ξ)`-adically precomplete, and
  `TauCeti.Perfectoid.BMaxPlus.exists_algebraMap_eq_natCast_pow_mul_of_frobenius_of_ne_one`, its
  case `S = R♭` for a `p`-adically complete valuation ring `R` with `p ≠ 0` in which every nonzero
  element divides some power of every nonunit, such as the valuation ring of a nonarchimedean
  field or `𝓞_ℂ_[p]`, where `ε ≠ 1` is the only condition on `ε`.
* `TauCeti.Perfectoid.BMaxPlus.natCast_pow_mul_mem_range_of_dvd_mu`: if `e ∣ μ` and `e ^ n y` lies
  in `A_max`, then so does `p ^ (2 n) y`.
* `TauCeti.Perfectoid.BMaxPlus.exists_forall_natCast_pow_mul_mem_range_of_mulVec_eq`: if
  `e ∣ μ`, the solutions `w` of `U y = e ^ n w` with `y` over `A_max` have bounded denominators.
* `TauCeti.Perfectoid.BMaxPlus.algebraMap_wittVector_injective`: `W(S) → B⁺_max` is injective when
  `W(S)` is `(p, ξ)`-adically separated, and
  `TauCeti.Perfectoid.BMaxPlus.algebraMap_wittVector_injective_of_isPrimitiveRoot`, its case
  `S = O_C♭` when the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity.

## Provenance

Adapted from `New.Period.Amax.mem_span_pow_of_p_pow_dvd`,
`New.Period.xi_pow_dvd_of_algebraMap_BPlus_dvd`, `New.Period.exists_Ainf_eq_of_contraction` and
`New.Period.amaxImage.p_pow_mul_mem_of_dvd_mu` in
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean, and
from `New.Lift.Chart.exists_p_pow_mul_mem_amaxImage` in
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` of the same project. There `S` is the tilt of
`O_C`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
-/

public section

open _root_.WittVector Polynomial
open scoped Matrix

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime]

section Regular

variable {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)
  (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε))

include hξ

/-- If `ξ` is regular modulo `p` in `W(S)`, then for `a ∈ W(S)`, `p ^ k` divides `a` in `A_max` if
and only if `a ∈ (p, ξ) ^ k`. -/
theorem AMax.natCast_pow_dvd_algebraMap_iff {k : ℕ} {a : WittVector p S} :
    (p : AMax p ε) ^ k ∣ algebraMap (WittVector p S) (AMax p ε) a ↔
      a ∈ Ideal.span {(p : WittVector p S), xi p ε} ^ k := by
  refine ⟨fun h ↦ ?_, natCast_pow_dvd_algebraMap_of_mem_span_pow p ε⟩
  induction k with
  | zero => simp
  | succ k ih =>
    -- `a = ∑ c i p ^ (k - i) ξ ^ i` is `p ^ k P(ξ / p)` in `A_max`, where `P = ∑ c i X ^ i`
    obtain ⟨c, rfl⟩ := Ideal.mem_span_pair_pow_iff.mp (ih ((pow_dvd_pow _ k.le_succ).trans h))
    set P : (WittVector p S)[X] := ∑ i ∈ Finset.range (k + 1), C (c i) * X ^ i with hPdef
    have hP : algebraMap (WittVector p S) (AMax p ε)
        (∑ i ∈ Finset.range (k + 1), c i * (p : WittVector p S) ^ (k - i) * xi p ε ^ i) =
          (p : AMax p ε) ^ k * aeval (xiDivP p ε) P := by
      simp only [hPdef, map_sum, map_mul, map_pow, map_natCast, aeval_C, aeval_X, Finset.mul_sum,
        ← natCast_mul_xiDivP]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_pow, ← pow_sub_mul_pow (p : AMax p ε) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      ring
    -- so `p` divides `P(ξ / p)`, and the coefficients of `P` lie in `(p, ξ)`
    have hdvd : (p : AMax p ε) ∣ aeval (xiDivP p ε) P := by
      obtain ⟨d, hd⟩ := h
      rw [hP, pow_succ, mul_assoc] at hd
      exact ⟨d, (mul_cancel_left_mem_nonZeroDivisors
        (pow_mem (natCast_mem_nonZeroDivisors p ε) k)).mp hd⟩
    rw [natCast_dvd_iff_reductionModP_eq_zero p ε hξ, reductionModP_aeval] at hdvd
    rw [pow_succ']
    refine Ideal.sum_mul_pow_sub_mul_pow_mem_mul_span_pair_pow _ _ fun i hi ↦ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hcoeff := congrArg (fun q : (WittVector p S ⧸
      Ideal.span {(p : WittVector p S), xi p ε})[X] ↦ q.coeff i) hdvd
    simpa [hPdef, coeff_X_pow, Nat.lt_succ_iff.mpr hi] using hcoeff

namespace BMaxPlus

/-- If `ξ` is regular modulo `p` in `W(S)`, `F` is a monic polynomial over `W(S)` and `F(ξ / p) z`
lies in the image of `A_max`, then so does `z ∈ B⁺_max`. -/
theorem mem_range_of_aeval_mul_mem_range {F : (WittVector p S)[X]} (hF : F.Monic)
    {z : BMaxPlus p ε}
    (h : algebraMap (AMax p ε) (BMaxPlus p ε) (aeval (AMax.xiDivP p ε) F) * z ∈
      (algebraMap (AMax p ε) (BMaxPlus p ε)).range) :
    z ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (p : AMax p ε) z
  have hcb : (p : AMax p ε) ^ m * c = aeval (AMax.xiDivP p ε) F * b := by
    apply algebraMap_injective p ε
    rw [map_mul, map_mul, map_pow, hc, ← hb]
    ring
  obtain ⟨d, rfl⟩ := AMax.natCast_pow_dvd_of_dvd_aeval_mul p ε hξ hF ⟨c, hcb.symm⟩
  refine ⟨d, ((IsLocalization.Away.algebraMap_isUnit (S := BMaxPlus p ε)
    (p : AMax p ε)).pow m).mul_left_cancel ?_⟩
  rw [mul_comm _ z, hb, map_mul, map_pow]

/-- If `ξ` is regular modulo `p` in `W(S)`, `e ∈ W(S)` divides `μ` and `e ^ n y` lies in the image
of `A_max`, then so does `p ^ (2 n) y`, for `y ∈ B⁺_max`. -/
theorem natCast_pow_mul_mem_range_of_dvd_mu {e : WittVector p S} (he : e ∣ mu p ε) {n : ℕ}
    {y : BMaxPlus p ε}
    (h : algebraMap (WittVector p S) (BMaxPlus p ε) e ^ n * y ∈
      (algebraMap (AMax p ε) (BMaxPlus p ε)).range) :
    (p : BMaxPlus p ε) ^ (2 * n) * y ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range :=
  exists_algebraMap_eq_pow_mul_of_dvd_mu (AMax.natCast_mul_xiDivP p ε).symm he
    (fun _ hF _ hz ↦ mem_range_of_aeval_mul_mem_range p ε hξ hF hz) h

/-- **Bounded denominators of solutions of a linear system.** Let `ξ` be regular modulo `p` in
`W(S)` and let `e` divide `μ`. For every matrix `U` over `B⁺_max` and every `n` there is a `k` such
that `U y = e ^ n w` with `y` over the image of `A_max` puts `p ^ k w` over the image of `A_max`. -/
theorem exists_forall_natCast_pow_mul_mem_range_of_mulVec_eq {l d : Type*} [Finite l] [Fintype d]
    (U : Matrix l d (BMaxPlus p ε)) {e : WittVector p S} (he : e ∣ mu p ε) (n : ℕ) :
    ∃ k : ℕ, ∀ {y : d → BMaxPlus p ε} {w : l → BMaxPlus p ε},
      U *ᵥ y = algebraMap (WittVector p S) (BMaxPlus p ε) e ^ n • w →
      (∀ i, y i ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range) →
      ∀ i, (p : BMaxPlus p ε) ^ k * w i ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range := by
  -- `p ^ m` clears the denominators of `U`, and removing `e ^ n` costs a further `p ^ (2 n)`
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (p : AMax p ε)) fun ij : l × d ↦ U ij.1 ij.2
  have hU (i : l) (j : d) :
      (p : BMaxPlus p ε) ^ m * U i j ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range := by
    obtain ⟨a, ha⟩ := hm (i, j)
    exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
  refine ⟨2 * n + m, fun {y w} h hy i ↦ ?_⟩
  rw [pow_add, mul_assoc]
  refine natCast_pow_mul_mem_range_of_dvd_mu p ε hξ he ?_
  have hi := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul] at hi
  rw [mul_left_comm, ← hi, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact sum_mem fun j _ ↦ by rw [← mul_assoc]; exact mul_mem (hU i j) (hy j)

/-- If `ξ` is regular modulo `p` and `W(S)` is `(p, ξ)`-adically separated, then
`W(S) → B⁺_max` is injective. -/
theorem algebraMap_wittVector_injective
    [IsHausdorff (Ideal.span {(p : WittVector p S), xi p ε}) (WittVector p S)] :
    Function.Injective (algebraMap (WittVector p S) (BMaxPlus p ε)) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ IsHausdorff.haus'
    (I := Ideal.span {(p : WittVector p S), xi p ε}) a fun n ↦ ?_
  -- `a` vanishes in `A_max`, so `p ^ n ∣ a` there, that is, `a ∈ (p, ξ) ^ n`
  have h0 : algebraMap (WittVector p S) (AMax p ε) a = 0 :=
    algebraMap_injective p ε (by rw [← IsScalarTower.algebraMap_apply, ha, map_zero])
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact (AMax.natCast_pow_dvd_algebraMap_iff p ε hξ).mp (h0 ▸ dvd_zero _)

end BMaxPlus

end Regular

namespace BMaxPlus

section Descent

variable {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)
  (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε))

include hξ

/-- If `ξ` is regular modulo `p` in `W(S)`, then `ξ ^ n` divides `a ∈ W(S)` in `B⁺_max` if and only
if it does so in `W(S)`. -/
theorem algebraMap_xi_pow_dvd_algebraMap_iff {n : ℕ} {a : WittVector p S} :
    algebraMap (WittVector p S) (BMaxPlus p ε) (xi p ε) ^ n ∣
      algebraMap (WittVector p S) (BMaxPlus p ε) a ↔ xi p ε ^ n ∣ a := by
  refine ⟨fun h ↦ pow_dvd_of_map_pow_dvd _ (isRegular_iff_mem_nonZeroDivisors.mpr
    (algebraMap_xi_mem_nonZeroDivisors p ε hξ)) (fun b hb ↦ ?_) h, fun h ↦ ?_⟩
  · -- `W(S) ⧸ (ξ)` is `p`-adically complete, so `W(S) → W(S) ⧸ (ξ)` extends to `A_max` by
    -- `ξ / p ↦ 0`
    have hcomplete : IsAdicComplete (Ideal.span {(p : WittVector p S ⧸ Ideal.span {xi p ε})})
        (WittVector p S ⧸ Ideal.span {xi p ε}) := by
      have := IsAdicComplete.quotient_span_singleton (I := Ideal.span {(p : WittVector p S)})
        (ξ := xi p ε) fun k x hx ↦ by
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
          exact pow_dvd_of_pow_dvd_mul_left_of_isSMulRegular_quotient
            WittVector.isRegular_natCast.left hξ hx
      rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this
    let f := AMax.lift p ε hξ (Ideal.Quotient.mk (Ideal.span {xi p ε})) 0 (by simp)
    -- `p ^ m b = ξ z` with `z ∈ A_max`, so `ξ ∣ p ^ m b` in `W(S)`, and `ξ ∣ b`
    obtain ⟨y, hy⟩ := hb
    obtain ⟨m, z, hz⟩ := IsLocalization.Away.surj (p : AMax p ε) y
    have hbz : algebraMap (WittVector p S) (AMax p ε) (p ^ m * b) =
        algebraMap (WittVector p S) (AMax p ε) (xi p ε) * z := by
      apply algebraMap_injective p ε
      simp only [map_mul, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply, hy, ← hz]
      ring
    have hf := congrArg f hbz
    simp only [f, map_mul f, AMax.lift_algebraMap, Ideal.Quotient.mk_singleton_self,
      zero_mul] at hf
    exact dvd_of_dvd_pow_mul_of_isSMulRegular_quotient WittVector.isRegular_natCast.left hξ
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf))
  · simpa only [map_pow] using map_dvd (algebraMap _ (BMaxPlus p ε)) h

/-- **Contraction.** Let `ξ` be regular modulo `p` in `W(S)` and let `W(S)` be `(p, ξ)`-adically
precomplete. Let `V` be a subset of `B⁺_max` contained in the image of `A_max`, and `u ∈ W(S)`,
such that every `v ∈ V` satisfies `ξ ^ n v = u φ(w)` for some `w ∈ V`. Then `p ^ (n + 1) v` lies in
the image of `W(S)` for every `v ∈ V`. -/
theorem exists_algebraMap_eq_natCast_pow_mul_of_frobenius
    [IsPrecomplete (Ideal.span {(p : WittVector p S), xi p ε}) (WittVector p S)]
    {n : ℕ} {u : WittVector p S} {V : Set (BMaxPlus p ε)}
    (hV : V ⊆ Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
    (hφ : ∀ v ∈ V, ∃ w ∈ V, algebraMap (WittVector p S) (BMaxPlus p ε) (xi p ε) ^ n * v =
      algebraMap (WittVector p S) (BMaxPlus p ε) u * frobenius p ε w)
    {v : BMaxPlus p ε} (hv : v ∈ V) :
    ∃ a : WittVector p S,
      algebraMap (WittVector p S) (BMaxPlus p ε) a = (p : BMaxPlus p ε) ^ (n + 1) * v := by
  have hp : algebraMap (WittVector p S) (AMax p ε) p = p := map_natCast _ p
  have : IsHausdorff (Ideal.span {algebraMap (WittVector p S) (AMax p ε) p}) (AMax p ε) :=
    hp ▸ inferInstance
  have h := exists_algebraMap_eq_pow_mul_of_frobenius_contracting
    (τ := (frobeniusEquiv p S).symm (mu p ε))
    (frobeniusEquiv p S : WittVector p S →+* _) (AMax.frobenius p ε)
    (frobenius p ε) (AMax.frobenius_algebraMap p ε) (frobenius_algebraMap p ε)
    (p := (p : WittVector p S)) (X := AMax.xiDivP p ε)
    (by rw [hp, AMax.natCast_mul_xiDivP]) (map_natCast _ p)
    (((frobeniusEquiv p _).apply_symm_apply _).trans (mu_eq_xi_mul_frobeniusEquiv_symm p ε))
    (algebraMap_injective p ε)
    (isRegular_iff_mem_nonZeroDivisors.mpr (algebraMap_xi_mem_nonZeroDivisors p ε hξ)).left
    (fun a ↦ (algebraMap_xi_pow_dvd_algebraMap_iff p ε hξ).mp)
    (fun {k a} h ↦ (AMax.natCast_pow_dvd_algebraMap_iff p ε hξ).mp (by simpa only [hp] using h))
    hV (fun _ _ y _ ↦ ?_) hφ hv
  · simpa only [map_natCast] using h
  · obtain ⟨a, z, hz⟩ := AMax.exists_natCast_pow_mul_eq_algebraMap_add p ε
      (ν := (frobeniusEquiv p S).symm (mu p ε)) (b := 1)
      (by rw [mul_one]; exact frobeniusEquiv_symm_mu_dvd_xi_sub_natCast p ε) (n + 1) y
    exact ⟨a, z, by rw [hp, hz]; ring⟩

end Descent

section RankOne

variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- **Contraction over a rank-one valuation ring.** Let `R` be a `p`-adically complete valuation
ring with `p ≠ 0` in which every nonzero element divides some power of every nonunit, and let
`ε ≠ 1` in `R♭`. Let `V` be a subset of `B⁺_max` contained in the image of `A_max`, and
`u ∈ A_inf`, such that every `v ∈ V` satisfies `ξ ^ n v = u φ(w)` for some `w ∈ V`. Then
`p ^ (n + 1) v` lies in the image of `A_inf` for every `v ∈ V`. -/
theorem exists_algebraMap_eq_natCast_pow_mul_of_frobenius_of_ne_one
    (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n) (hpR : (p : R) ≠ 0)
    {ε : PreTilt R p} (hε : ε ≠ 1)
    {n : ℕ} {u : WittVector p (PreTilt R p)} {V : Set (BMaxPlus p ε)}
    (hV : V ⊆ Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
    (hφ : ∀ v ∈ V, ∃ w ∈ V,
      algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p ε) (xi p ε) ^ n * v =
        algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p ε) u * frobenius p ε w)
    {v : BMaxPlus p ε} (hv : v ∈ V) :
    ∃ a : WittVector p (PreTilt R p),
      algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p ε) a =
        (p : BMaxPlus p ε) ^ (n + 1) * v := by
  have hnp : ¬IsUnit (p : WittVector p (PreTilt R p)) := fun h ↦
    (Fact.out : ¬IsUnit (p : R)) (by simpa using h.map (fontaineTheta R p))
  have : IsPrecomplete (Ideal.span {(p : WittVector p (PreTilt R p)), xi p ε})
      (WittVector p (PreTilt R p)) := by
    by_cases hu : IsUnit (xi p ε)
    · rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) hu]
      infer_instance
    · have := PreTilt.isAdicComplete_span_pair_of_not_isUnit hR hpR hnp hu
      infer_instance
  refine exists_algebraMap_eq_natCast_pow_mul_of_frobenius p ε (isSMulRegular_xi p ε
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr fun h ↦ hε ?_))) hV hφ hv
  rw [← (_root_.frobeniusEquiv (PreTilt R p) p).apply_symm_apply ε, h, map_one]

end RankOne

section Field

open scoped _root_.NormedField Valued

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

/-- If the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity, then
`A_inf = W(O_C♭) → B⁺_max` is injective. -/
theorem algebraMap_wittVector_injective_of_isPrimitiveRoot {ε : PreTilt (𝒪[C]) p}
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p) :
    Function.Injective (algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε)) := by
  have hpu : ¬IsUnit (p : WittVector p (PreTilt (𝒪[C]) p)) := fun h ↦
    (Fact.out : ¬IsUnit (p : 𝒪[C])) (by simpa using h.map (fontaineTheta (𝒪[C]) p))
  have hξu : ¬IsUnit (xi p ε) := fun h ↦ by
    simpa [PreTilt.fontaineTheta_xi_eq_zero ε hε] using h.map (fontaineTheta (𝒪[C]) p)
  have hp : (p : 𝒪[C]) ≠ 0 := fun h ↦
    PreTilt.natCast_ne_zero_of_isPrimitiveRoot_untilt ε hε (by simpa using congrArg Subtype.val h)
  have := PreTilt.isAdicComplete_span_pair_of_not_isUnit
    (fun _ _ ↦ (Valuation.integer.integers
      (NormedField.valuation (K := C))).exists_dvd_pow_of_not_isUnit) hp hpu hξu
  exact algebraMap_wittVector_injective p ε
    (PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt))

end Field

end BMaxPlus

end TauCeti.Perfectoid
