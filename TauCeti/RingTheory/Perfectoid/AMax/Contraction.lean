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
import TauCeti.RingTheory.Ideal.Span.Pair
import TauCeti.RingTheory.Perfectoid.AMax.FrobeniusTwist
import TauCeti.RingTheory.Perfectoid.Ainf
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Regular.PrimePair

/-!
# Descent and contraction for `A_inf ⊆ A_max ⊆ B⁺_max`

Let `S` be a perfect ring of characteristic `p`, let `ε : S` and `ξ = xi p ε`, and suppose that `ξ`
is regular modulo `p` in `W(S)`. This file proves that divisibility and integrality in `A_max` and
`B⁺_max` can be tested on smaller rings, and deduces the contraction principle for Frobenius: a
subset of `A_max` on which `ξ ^ n` divides a fixed multiple of Frobenius lies in
`p ^ (-n - 1) W(S)`.

## Main results

* `TauCeti.Perfectoid.AMax.natCast_pow_dvd_algebraMap_iff`: for `a ∈ W(S)`, `p ^ k` divides `a` in
  `A_max` exactly when `a ∈ (p, ξ) ^ k`.
* `TauCeti.Perfectoid.BMaxPlus.xi_pow_dvd_algebraMap_iff`: for `a ∈ W(A♭)`, `ξ ^ n` divides `a` in
  `B⁺_max` exactly when it does so in `W(A♭)`, if `ξ` generates the kernel of Fontaine's map.
* `TauCeti.Perfectoid.BMaxPlus.mem_range_of_aeval_mul_mem_range`: if `F` is a monic polynomial over
  `W(S)` and `F(ξ / p) z` lies in `A_max`, then so does `z`.
* `TauCeti.Perfectoid.BMaxPlus.exists_algebraMap_eq_natCast_pow_mul_of_frobenius`: the contraction
  principle, and
  `TauCeti.Perfectoid.BMaxPlus.exists_algebraMap_eq_natCast_pow_mul_of_frobenius_of_isPrimitiveRoot`
  its case over a perfectoid field, where the hypotheses on `ξ` hold.
* `TauCeti.Perfectoid.BMaxPlus.natCast_pow_mul_mem_range_of_dvd_mu`: if `e ∣ μ` and `e ^ n y` lies
  in `A_max`, then so does `p ^ (2 n) y`.

## Provenance

Adapted from `New.Period.Amax.mem_span_pow_of_p_pow_dvd`,
`New.Period.xi_pow_dvd_of_algebraMap_BPlus_dvd`, `New.Period.exists_Ainf_eq_of_contraction` and
`New.Period.amaxImage.p_pow_mul_mem_of_dvd_mu` in
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
where `S` is the tilt of `O_C`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
-/

public section

open _root_.WittVector Polynomial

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
      rw [mul_pow, ← Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), pow_add,
        Nat.add_sub_cancel]
      ring
    -- so `p` divides `P(ξ / p)`, and the coefficients of `P` lie in `(p, ξ)`
    have hdvd : (p : AMax p ε) ∣ aeval (xiDivP p ε) P := by
      obtain ⟨d, hd⟩ := h
      rw [hP, pow_succ, mul_assoc] at hd
      exact ⟨d, (mul_cancel_left_mem_nonZeroDivisors
        (pow_mem (natCast_mem_nonZeroDivisors p ε) k)).mp hd⟩
    rw [natCast_dvd_iff_reductionModP_eq_zero p ε hξ, reductionModP_aeval] at hdvd
    refine sum_mem fun i hi ↦ ?_
    have hci : c i ∈ Ideal.span {(p : WittVector p S), xi p ε} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hcoeff := congrArg (fun q : (WittVector p S ⧸
        Ideal.span {(p : WittVector p S), xi p ε})[X] ↦ q.coeff i) hdvd
      simpa [hPdef, coeff_X_pow, Finset.mem_range.mp hi] using hcoeff
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, pow_succ']
    refine Ideal.mul_mem_mul hci ?_
    exact Ideal.mem_span_pair_pow_iff.mpr
      ⟨Pi.single i 1, by simp [Pi.single_apply, hik]⟩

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

end BMaxPlus

end Regular

namespace BMaxPlus

section Descent

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
  (ε : PreTilt A p)
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
    (xi p ε))
  (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε})

include hξ hker

/-- If `ξ` generates the kernel of Fontaine's map on `W(A♭)` and is regular modulo `p`, then
`ξ ^ n` divides `a ∈ W(A♭)` in `B⁺_max` if and only if it does so in `W(A♭)`. -/
theorem xi_pow_dvd_algebraMap_iff {n : ℕ} {a : WittVector p (PreTilt A p)} :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (xi p ε) ^ n ∣
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a ↔ xi p ε ^ n ∣ a := by
  have hker' (b : WittVector p (PreTilt A p)) : fontaineTheta A p b = 0 ↔ xi p ε ∣ b := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
  refine ⟨fun h ↦ pow_dvd_of_map_pow_dvd _ (isRegular_iff_mem_nonZeroDivisors.mpr
    (algebraMap_xi_mem_nonZeroDivisors p ε hξ)) (fun b hb ↦ ?_) h, fun h ↦ ?_⟩
  · -- `θ b` dies in `A[1/p]`, so `p ^ k θ b = 0`, and `ξ ∣ p ^ k b` gives `ξ ∣ b`
    have hθ := (hker' _).mpr dvd_rfl
    rw [← Ideal.mem_span_singleton, ← ker_theta p ε hξ hθ hker, RingHom.mem_ker,
      theta_algebraMap_wittVector] at hb
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : A)) _ _).mp hb
    exact dvd_of_dvd_pow_mul_of_isSMulRegular_quotient WittVector.isRegular_natCast.left hξ
      ((hker' _).mp (by simpa only [map_mul, map_pow, map_natCast] using hk))
  · simpa only [map_pow] using map_dvd (algebraMap _ (BMaxPlus p ε)) h

/-- **Contraction.** Let `ξ` generate the kernel of Fontaine's map on `W(A♭)` and be regular modulo
`p`, and let `W(A♭)` be `(p, ξ)`-adically precomplete. Let `V` be a subset of `B⁺_max` contained in
the image of `A_max`, and `u ∈ W(A♭)`, such that every `v ∈ V` satisfies `ξ ^ n v = u φ(w)` for
some `w ∈ V`. Then `p ^ (n + 1) v` lies in the image of `W(A♭)` for every `v ∈ V`. -/
theorem exists_algebraMap_eq_natCast_pow_mul_of_frobenius
    [IsPrecomplete (Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
      (WittVector p (PreTilt A p))]
    {n : ℕ} {u : WittVector p (PreTilt A p)} {V : Set (BMaxPlus p ε)}
    (hV : V ⊆ Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
    (hφ : ∀ v ∈ V, ∃ w ∈ V, algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (xi p ε) ^ n *
      v = algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) u * frobenius p ε w)
    {v : BMaxPlus p ε} (hv : v ∈ V) :
    ∃ a : WittVector p (PreTilt A p), algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a =
      (p : BMaxPlus p ε) ^ (n + 1) * v := by
  have hp : algebraMap (WittVector p (PreTilt A p)) (AMax p ε) p = p := map_natCast _ p
  have : IsHausdorff (Ideal.span {algebraMap (WittVector p (PreTilt A p)) (AMax p ε) p})
      (AMax p ε) := hp ▸ inferInstance
  have h := exists_algebraMap_eq_pow_mul_of_frobenius_contracting
    (τ := (frobeniusEquiv p (PreTilt A p)).symm (mu p ε))
    (frobeniusEquiv p (PreTilt A p) : WittVector p (PreTilt A p) →+* _) (AMax.frobenius p ε)
    (frobenius p ε) (AMax.frobenius_algebraMap p ε) (frobenius_algebraMap p ε)
    (p := (p : WittVector p (PreTilt A p))) (X := AMax.xiDivP p ε)
    (by rw [hp, AMax.natCast_mul_xiDivP]) (map_natCast _ p)
    (((frobeniusEquiv p _).apply_symm_apply _).trans (mu_eq_xi_mul_frobeniusEquiv_symm p ε))
    (algebraMap_injective p ε)
    (isRegular_iff_mem_nonZeroDivisors.mpr (algebraMap_xi_mem_nonZeroDivisors p ε hξ)).left
    (fun a ↦ (xi_pow_dvd_algebraMap_iff p ε hξ hker).mp)
    (fun {k a} h ↦ (AMax.natCast_pow_dvd_algebraMap_iff p ε hξ).mp (by simpa only [hp] using h))
    hV (fun _ _ y _ ↦ ?_) hφ hv
  · simpa only [map_natCast] using h
  · obtain ⟨a, z, hz⟩ := AMax.exists_natCast_pow_mul_eq_algebraMap_add p ε
      (ν := (frobeniusEquiv p (PreTilt A p)).symm (mu p ε)) (b := 1)
      (by rw [mul_one]; exact frobeniusEquiv_symm_mu_dvd_xi_sub_natCast p ε) (n + 1) y
    exact ⟨a, z, by rw [hp, hz]; ring⟩

end Descent

section PerfectoidField

open scoped _root_.NormedField Valued

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
  [IsPerfectoidTateRing p C] [Fact ¬IsUnit (p : 𝒪[C])]
  [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

/-- **Contraction over a perfectoid field.** Let `C` be a complete perfectoid nonarchimedean field
and `ε` an element of `O_C♭` whose `p`-th root untilts to a primitive `p`-th root of unity. Let `V`
be a subset of `B⁺_max` contained in the image of `A_max`, and `u ∈ A_inf`, such that every `v ∈ V`
satisfies `ξ ^ n v = u φ(w)` for some `w ∈ V`. Then `p ^ (n + 1) v` lies in the image of `A_inf` for
every `v ∈ V`. -/
theorem exists_algebraMap_eq_natCast_pow_mul_of_frobenius_of_isPrimitiveRoot
    {ε : PreTilt (𝒪[C]) p} (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    {n : ℕ} {u : WittVector p (PreTilt (𝒪[C]) p)} {V : Set (BMaxPlus p ε)}
    (hV : V ⊆ Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
    (hφ : ∀ v ∈ V, ∃ w ∈ V,
      algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε) (xi p ε) ^ n * v =
        algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε) u * frobenius p ε w)
    {v : BMaxPlus p ε} (hv : v ∈ V) :
    ∃ a : WittVector p (PreTilt (𝒪[C]) p),
      algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε) a =
        (p : BMaxPlus p ε) ^ (n + 1) * v := by
  have hpC : (p : C) ≠ 0 := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have := hε.neZero'
    exact fun h ↦ NeZero.ne (p : 𝒪[C]) (Subtype.ext (by simpa using h))
  have hnp : ¬IsUnit (p : WittVector p (PreTilt (𝒪[C]) p)) := fun h ↦
    (Fact.out : ¬IsUnit (p : 𝒪[C])) (by simpa using h.map (fontaineTheta (𝒪[C]) p))
  have hnξ : ¬IsUnit (xi p ε) := fun h ↦
    not_isUnit_zero (M₀ := 𝒪[C]) (ε.fontaineTheta_xi_eq_zero hε ▸ h.map (fontaineTheta (𝒪[C]) p))
  have := PreTilt.isAdicComplete_span_pair_of_not_isUnit hpC hnp hnξ
  exact exists_algebraMap_eq_natCast_pow_mul_of_frobenius p ε
    (ε.isSMulRegular_xi_of_untilt_ne_one (hε.ne_one (Fact.out : p.Prime).one_lt))
    (ε.ker_fontaineTheta_eq_span_xi hε) hV hφ hv

end PerfectoidField

end BMaxPlus

end TauCeti.Perfectoid
