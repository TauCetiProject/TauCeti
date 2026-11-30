/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import TauCeti.RingTheory.Ideal.HilbertSamuel
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.RingTheory.Ideal.ArtinRees
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.Length.Support
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.LocalRing.SystemOfParameters

/-!
# Hilbert–Samuel degree and multiplicity via support dimension

For a finite module `M` over a noetherian local ring `(R, 𝔪)` and any ideal `I`, the degree of the
Hilbert–Samuel polynomial `I.hilbertSamuelPoly M` is bounded above by `Module.supportDim R M`
(`Ideal.degree_hilbertSamuelPoly_le_of_supportDim_le`, using the `0` convention when `M / IM` does
not have finite length). When moreover `I ≤ 𝔪` and `M / IM` has finite length, the degree equals
`Module.supportDim R M` (`Ideal.degree_hilbertSamuelPoly_eq_of_supportDim_eq` and
`Ideal.natDegree_hilbertSamuelPoly_eq_of_supportDim_eq`).

From this dimension comparison, the normalized Hilbert–Samuel multiplicity `I.hilbertSamuelMult M d`
vanishes for `d > Module.supportDim R M`, is a nonnegative integer for `d ≥ Module.supportDim R M`,
is strictly positive at `d = Module.supportDim R M` when `I ≤ 𝔪` and `M / IM` has finite length, and
is additive along short exact sequences of finite modules with `M₂ / IM₂` of finite length for
`d ≥ Module.supportDim R M₂`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 11.
* H. Matsumura, *Commutative Ring Theory*, Sections 13–14, Theorem 13.4.
* The Stacks Project, [Tag 00KD](https://stacks.math.columbia.edu/tag/00KD) (Section 10.60,
  Dimension of support and Hilbert–Samuel degree).
-/

public section

open Filter IsLocalRing
open scoped Pointwise

namespace Ideal

section SupportDim

/-- Antitonicity of Hilbert–Samuel polynomial degree in the ideal: if `J ≤ I` with `J` finitely
generated and `M / JM` of finite length, then `deg P_I(M) ≤ deg P_J(M)` (using the `P_I(M) = 0`
convention if `I` is not finitely generated). -/
theorem degree_hilbertSamuelPoly_anti {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I J : Ideal R} (hJI : J ≤ I) (hJ : J.FG)
    (hMJ : IsFiniteLength R (M ⧸ (J • (⊤ : Submodule R M)))) :
    (I.hilbertSamuelPoly M).degree ≤ (J.hilbertSamuelPoly M).degree := by
  by_cases hI : I.FG
  · have hMI : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))) :=
      Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr hMJ)
        (TauCeti.length_quotient_anti (Submodule.smul_mono_left hJI)))
    refine Polynomial.degree_le_of_eventually_natCast_le
      ((I.eventually_eval_hilbertSamuelPoly_eq_length hI hMI).mono fun _ hn ↦
        hn ▸ Nat.cast_nonneg _) ?_
    filter_upwards [I.eventually_eval_hilbertSamuelPoly_eq_length hI hMI,
      J.eventually_eval_hilbertSamuelPoly_eq_length hJ hMJ] with n hnI hnJ
    have hfinJ : Module.length R (M ⧸ (J ^ (n + 1) • (⊤ : Submodule R M))) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (J.isFiniteLength_quotient_pow_smul_top hJ hMJ (n + 1))
    rw [hnI, hnJ]
    exact_mod_cast ENat.toNat_le_toNat
      (TauCeti.length_quotient_anti (Submodule.smul_mono_left (Ideal.pow_right_mono hJI (n + 1))))
      hfinJ
  · simp [I.hilbertSamuelPoly_eq_zero_of_not_fg M hI]

private theorem exists_span_pow_systemOfParameters_le {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] {I : Ideal A} (hI : I.radical = maximalIdeal A) :
    ∃ (n : ℕ) (y : Fin n → A), (n : WithBot ℕ∞) ≤ ringKrullDim A ∧ (∀ i, y i ∈ I) ∧
      (Ideal.span (Set.range y)).radical = maximalIdeal A := by
  obtain ⟨xs, hxs⟩ := TauCeti.exists_isSystemOfParameters A
  choose k hk using fun i : Fin xs.length ↦
    Ideal.mem_radical_iff.mp (hI ▸ hxs.mem_maximalIdeal (List.getElem_mem ..))
  let y : Fin xs.length → A := fun i ↦ xs[i] ^ k i
  let J : Ideal A := Ideal.span (Set.range y)
  have hJ_le : J ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hk)
  refine ⟨xs.length, y, hxs.length_eq.le, hk, le_antisymm
    ((IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical_le_iff.mpr
      (hJ_le.trans (hI ▸ Ideal.le_radical))) ?_⟩
  rw [← hxs.radical_ofList_eq]
  refine (Ideal.radical_mono ?_).trans_eq (Ideal.radical_idem J)
  rw [Ideal.ofList, Ideal.span_le]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact Ideal.mem_radical_iff.mpr ⟨k ⟨i, hi⟩, Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩⟩

/-- **Dimension upper bound on the Hilbert–Samuel degree.** For a finite module `M` over a
noetherian local ring `R` and any ideal `I`, every natural number `d ≥ Module.supportDim R M`
bounds `(I.hilbertSamuelPoly M).degree` (using the `0` convention when `M / IM` does not have
finite length; compare Stacks §10.60,
[Tag 00KD](https://stacks.math.columbia.edu/tag/00KD), and Matsumura §§13–14). -/
theorem degree_hilbertSamuelPoly_le_of_supportDim_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {d : ℕ} (hd : Module.supportDim R M ≤ d) :
    (I.hilbertSamuelPoly M).degree ≤ d := by
  by_cases hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))
  · by_cases hM0 : Subsingleton M
    · have : Subsingleton (M ⧸ (I • (⊤ : Submodule R M))) :=
        (Submodule.mkQ_surjective _).subsingleton
      rw [hilbertSamuelPoly_eq_zero_of_subsingleton]
      simp
    by_cases hI : I ≤ maximalIdeal R
    · -- Pass to `A := R / Ann(M)` and bound `P_{I_A}(M)` by a powered s.o.p. in `I_A`.
      have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM0
      let A := R ⧸ Module.annihilator R M
      let _ : IsLocalRing A :=
        TauCeti.isLocalRing_quotient (Module.annihilator_eq_top_iff.not.mpr hM0)
      let _ : Module A M := Module.quotientAnnihilator (R := R) (M := M)
      have _ : IsScalarTower R A M := (Module.isTorsionBySet_annihilator R M).isScalarTower
      have _ : Module.Finite A M := Module.Finite.of_restrictScalars_finite R A M
      let π := Ideal.Quotient.mk (Module.annihilator R M)
      let I_A : Ideal A := I.map π
      have hIA_rad : I_A.radical = maximalIdeal A :=
        Module.radical_map_quotientAnnihilator_eq_maximalIdeal hI hM
      obtain ⟨n, y, hn_dim, hy_mem, hy_rad⟩ := exists_span_pow_systemOfParameters_le hIA_rad
      let J : Ideal A := Ideal.span (Set.range y)
      have hMJ : IsFiniteLength A (M ⧸ (J • (⊤ : Submodule A M))) :=
        J.isFiniteLength_quotient_smul_top_of_isMaximal_radical
          (hy_rad ▸ IsLocalRing.maximalIdeal.isMaximal A) M
      have hdeg_J : (J.hilbertSamuelPoly M).degree ≤ d := by
        have h1 := degree_hilbertSamuelPoly_le (I := J) (M := M) (a := y)
          (fun i ↦ Ideal.subset_span ⟨i, rfl⟩) le_rfl hMJ
        rw [Fintype.card_fin] at h1
        have hnd : n ≤ d := by
          rw [← Module.supportDim_eq_ringKrullDim_quotient_annihilator] at hn_dim
          exact_mod_cast hn_dim.trans hd
        exact h1.trans (WithBot.coe_le_coe.mpr hnd)
      have hI_fg : I.FG := IsNoetherian.noetherian I
      have hdeg_IA := degree_hilbertSamuelPoly_anti
        (Ideal.span_le.mpr (Set.range_subset_iff.mpr hy_mem)) (IsNoetherian.noetherian J) hMJ
      rw [← hilbertSamuelPoly_map_quotientAnnihilator I hI_fg]
      exact hdeg_IA.trans hdeg_J
    · rw [not_not.mp fun hne ↦ hI (le_maximalIdeal hne), hilbertSamuelPoly_top]
      simp
  · simp [I.hilbertSamuelPoly_eq_zero_of_not_isFiniteLength M hM]

/-- **Dimension upper bound on `natDegree` of the Hilbert–Samuel polynomial.** For a finite module
`M` over a noetherian local ring `R` and any ideal `I`, every natural number
`d ≥ Module.supportDim R M` bounds `(I.hilbertSamuelPoly M).natDegree` (using the `0` convention
when `M / IM` does not have finite length). -/
theorem natDegree_hilbertSamuelPoly_le_of_supportDim_le {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {d : ℕ} (hd : Module.supportDim R M ≤ d) :
    (I.hilbertSamuelPoly M).natDegree ≤ d :=
  Polynomial.natDegree_le_of_degree_le (degree_hilbertSamuelPoly_le_of_supportDim_le hd)

private theorem supportDim_le_zero_of_natDegree_hilbertSamuelPoly_eq_zero {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R} (hI : I ≤ maximalIdeal R) {N : Type*}
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : IsFiniteLength R (N ⧸ (I • (⊤ : Submodule R N))))
    (hdeg : (I.hilbertSamuelPoly N).natDegree = 0) :
    Module.supportDim R N ≤ 0 := by
  have hI_fg : I.FG := IsNoetherian.noetherian I
  have hC : I.hilbertSamuelPoly N = Polynomial.C ((I.hilbertSamuelPoly N).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg
  obtain ⟨k, hk⟩ := eventually_atTop.mp (I.eventually_eval_hilbertSamuelPoly_eq_length hI_fg hN)
  have htoNat : (Module.length R (N ⧸ (I ^ (k + 1) • (⊤ : Submodule R N)))).toNat =
      (Module.length R (N ⧸ (I ^ (k + 2) • (⊤ : Submodule R N)))).toNat := by
    have hk1 := hk k le_rfl
    have hk2 := hk (k + 1) (Nat.le_succ k)
    rw [hC, Polynomial.eval_C] at hk1 hk2
    exact_mod_cast hk1.symm.trans hk2
  have hfin1 : Module.length R (N ⧸ (I ^ (k + 1) • (⊤ : Submodule R N))) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI_fg hN (k + 1))
  have hfin2 : Module.length R (N ⧸ (I ^ (k + 2) • (⊤ : Submodule R N))) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI_fg hN (k + 2))
  have hlen_eq : Module.length R (N ⧸ (I ^ (k + 1) • (⊤ : Submodule R N))) =
      Module.length R (N ⧸ (I ^ (k + 2) • (⊤ : Submodule R N))) := by
    rw [← ENat.natCast_toNat hfin1, ← ENat.natCast_toNat hfin2, htoNat]
  have hsucc := I.length_quotient_pow_succ_smul_top (M := N) (k + 1)
  rw [show k + 1 + 1 = k + 2 from rfl, ← hlen_eq] at hsucc
  have hsmul_top : (I • (⊤ : Submodule R ↥(I ^ (k + 1) • (⊤ : Submodule R N)))) = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp (Module.length_eq_zero_iff.mp
      (WithTop.add_right_cancel hfin1 (hsucc.symm.trans (zero_add _).symm)))
  have hle_smul : I ^ (k + 1) • (⊤ : Submodule R N) ≤ I • (I ^ (k + 1) • (⊤ : Submodule R N)) :=
    fun x hx ↦ by
      have hx' : (⟨x, hx⟩ : ↥(I ^ (k + 1) • (⊤ : Submodule R N))) ∈
          (⊤ : Submodule R ↥(I ^ (k + 1) • (⊤ : Submodule R N))) := Submodule.mem_top
      rw [← hsmul_top] at hx'
      exact (Submodule.mem_smul_top_iff I _ _).mp hx'
  have hbot : I ^ (k + 1) • (⊤ : Submodule R N) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson I _ (IsNoetherian.noetherian _) hle_smul
      (hI.trans_eq (ringJacobson_eq_maximalIdeal (R := R)).symm)
  refine Module.isFiniteLength_iff_supportDim_le_zero.mp ?_
  rw [← Module.length_ne_top_iff, (Submodule.quotEquivOfEqBot _ hbot).symm.length_eq]
  exact hfin1

private theorem exists_associatedPrime_quotient_natDegree_le {R : Type*} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] (hN : IsFiniteLength R (N ⧸ (I • (⊤ : Submodule R N))))
    {q : PrimeSpectrum R} (hq : q ∈ Module.support R N) :
    ∃ p : Ideal R, p.IsPrime ∧ p ≤ q.asIdeal ∧
      IsFiniteLength R ((R ⧸ p) ⧸ (I • (⊤ : Submodule R (R ⧸ p)))) ∧
      (I.hilbertSamuelPoly (R ⧸ p)).natDegree ≤ (I.hilbertSamuelPoly N).natDegree := by
  obtain ⟨p, hp_min, hp_le⟩ :=
    Ideal.exists_minimalPrimes_le (Module.mem_support_iff_of_finite.mp hq)
  obtain ⟨hp_prime, f, hf⟩ := (_root_.isAssociatedPrime_iff_exists_injective_linearMap p N).mp
    (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R N hp_min)
  have hD : IsFiniteLength R ((R ⧸ p) ⧸ (I • (⊤ : Submodule R (R ⧸ p)))) :=
    I.isFiniteLength_quotient_smul_top_of_injective hf hN
  have hdeg_max := I.degree_hilbertSamuelPoly_eq_max_of_exact hf
    (LinearMap.range f).mkQ_surjective (LinearMap.exact_iff.mpr (LinearMap.range f).ker_mkQ) hN
  have hD_deg : (I.hilbertSamuelPoly (R ⧸ p)).natDegree ≤ (I.hilbertSamuelPoly N).natDegree :=
    Polynomial.natDegree_le_of_degree_le
      ((le_max_left _ _).trans (hdeg_max.symm.trans_le Polynomial.degree_le_natDegree))
  exact ⟨p, hp_prime, hp_le, hD, hD_deg⟩

private theorem tail_ltSeries_le_supportDim_quot_lsmul {R : Type*} [CommRing R]
    {p : Ideal R} {x : R} (l : LTSeries (Module.support R (R ⧸ p)))
    (hl0 : l.length ≠ 0) (hx : x ∈ (l 1).val.asIdeal) :
    ((l.length - 1 : ℕ) : WithBot ℕ∞) ≤
      Module.supportDim R ((R ⧸ p) ⧸ LinearMap.range (LinearMap.lsmul R (R ⧸ p) x)) := by
  let D := R ⧸ p
  let l_tail_rel : LTSeries (Module.support R D) := l.tail hl0
  let l_tail : LTSeries (Set.Ici (l 1)) :=
    { length := l_tail_rel.length
      toFun := fun i ↦ ⟨l_tail_rel i,
        l.head_tail hl0 ▸ l_tail_rel.monotone (Fin.zero_le i)⟩
      step := l_tail_rel.step }
  let lQ : LTSeries (Module.support R (QuotSMulTop x D)) :=
    l_tail.map (fun q ↦ ⟨q.val.val, by
      rw [Module.support_quotSMulTop]
      exact ⟨q.val.property, by simpa using q.property hx⟩⟩) fun _ _ h ↦ h
  rw [Module.supportDim_eq_of_equiv
    (Submodule.quotEquivOfEq _ _ (TauCeti.range_lsmul_eq_smul_top x))]
  exact le_iSup (fun s : LTSeries (Module.support R (QuotSMulTop x D)) ↦
    (s.length : WithBot ℕ∞)) lQ

private theorem quot_lsmul_natDegree_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {p : Ideal R} (hp_prime : p.IsPrime) {x : R} (hxp : x ∉ p)
    (hD : IsFiniteLength R ((R ⧸ p) ⧸ (I • (⊤ : Submodule R (R ⧸ p))))) {d : ℕ}
    (hD_le_succ : (I.hilbertSamuelPoly (R ⧸ p)).natDegree ≤ d + 1) :
    let μ := LinearMap.lsmul R (R ⧸ p) x
    IsFiniteLength R (((R ⧸ p) ⧸ LinearMap.range μ) ⧸
        (I • (⊤ : Submodule R ((R ⧸ p) ⧸ LinearMap.range μ)))) ∧
      (I.hilbertSamuelPoly ((R ⧸ p) ⧸ LinearMap.range μ)).natDegree ≤ d := by
  let D := R ⧸ p
  let μ : D →ₗ[R] D := LinearMap.lsmul R D x
  have hμ_inj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hp_prime.mem_or_mem hy).resolve_left hxp)
  let Q := D ⧸ LinearMap.range μ
  have hQ : IsFiniteLength R (Q ⧸ (I • (⊤ : Submodule R Q))) :=
    I.isFiniteLength_quotient_smul_top_of_surjective (LinearMap.range μ).mkQ_surjective hD
  have hQ_deg_max := I.degree_hilbertSamuelPoly_eq_max_of_exact hμ_inj
    (LinearMap.range μ).mkQ_surjective (LinearMap.exact_iff.mpr (LinearMap.range μ).ker_mkQ) hD
  have hQ_nat_le : (I.hilbertSamuelPoly Q).natDegree ≤ d + 1 :=
    Polynomial.natDegree_le_of_degree_le ((le_max_right _ _).trans (hQ_deg_max.symm.trans_le
      (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hD_le_succ))))
  have hadd := I.hilbertSamuelMult_eq_add_of_exact hμ_inj (LinearMap.range μ).mkQ_surjective
    (LinearMap.exact_iff.mpr (LinearMap.range μ).ker_mkQ) hD hD_le_succ
  have hcoeff0 : (I.hilbertSamuelPoly Q).coeff (d + 1) = 0 := by
    have hmultQ0 : I.hilbertSamuelMult Q (d + 1) = 0 := by linarith
    rw [hilbertSamuelMult_def, mul_eq_zero] at hmultQ0
    exact hmultQ0.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  refine ⟨hQ, Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
  · exact hcoeff0
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_nat_le hgt)

private theorem supportDim_le_of_natDegree_le_aux {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∀ (n : ℕ) {I : Ideal R}, I ≤ maximalIdeal R →
    ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
      IsFiniteLength R (N ⧸ (I • (⊤ : Submodule R N))) →
      (I.hilbertSamuelPoly N).natDegree ≤ n →
      Module.supportDim R N ≤ n
  | 0, _, hI, N, _, _, _, hN, hdeg =>
    supportDim_le_zero_of_natDegree_hilbertSamuelPoly_eq_zero hI hN (Nat.eq_zero_of_le_zero hdeg)
  | d + 1, I, hI, N, _, _, _, hN, hdeg => by
    -- Pass from a chain `l` in `Supp N` to a minimal prime quotient `D = R / p`, then divide `D`
    -- by a nonzero element `x ∈ l 1 \ p` to drop degree and induct on `D / xD`.
    rw [Module.supportDim, Order.krullDim]
    refine iSup_le fun l ↦ ?_
    by_cases hl0 : l.length = 0
    · rw [hl0]
      exact WithBot.coe_le_coe.mpr (by simp)
    have hl_pos : 0 < l.length := Nat.pos_of_ne_zero hl0
    obtain ⟨p, hp_prime, hp_le, hD, hD_deg⟩ :=
      exists_associatedPrime_quotient_natDegree_le hN (l 0).property
    let D := R ⧸ p
    have hD_le_succ : (I.hilbertSamuelPoly D).natDegree ≤ d + 1 := hD_deg.trans hdeg
    by_cases hD_le : (I.hilbertSamuelPoly D).natDegree ≤ d
    · exact (Module.length_ltSeries_le_supportDim_quotient l hp_le).trans
        ((supportDim_le_of_natDegree_le_aux d hI D hD hD_le).trans
          (WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.le_succ d)))
    · obtain ⟨x, hx₁, hxp⟩ :=
        Set.exists_of_ssubset (lt_of_le_of_lt hp_le (l.step ⟨0, hl_pos⟩))
      obtain ⟨hQ, hQ_le⟩ := quot_lsmul_natDegree_le hp_prime hxp hD hD_le_succ
      let lD : LTSeries (Module.support R D) :=
        { length := l.length
          toFun := fun i ↦ ⟨(l i).val, Module.mem_support_iff_of_finite.mpr
            (by rw [Ideal.annihilator_quotient]; exact hp_le.trans (l.monotone (Fin.zero_le i)))⟩
          step := l.step }
      have h1 : (1 : Fin (l.length + 1)) = ⟨1, Nat.succ_lt_succ hl_pos⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ hl_pos))
      have hx1D : x ∈ (lD 1).val.asIdeal := by
        dsimp only [lD]
        rw [h1]
        exact hx₁
      have hlen_sub : ((l.length - 1 : ℕ) : WithBot ℕ∞) ≤ d :=
        (tail_ltSeries_le_supportDim_quot_lsmul lD hl0 hx1D).trans
          (supportDim_le_of_natDegree_le_aux d hI _ hQ hQ_le)
      have hlen_nat : l.length - 1 ≤ d := by exact_mod_cast hlen_sub
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast (by omega : l.length ≤ d + 1))

/-- **Dimension lower bound on the Hilbert–Samuel degree.** For a finite module `M` over a
noetherian local ring `(R, 𝔪)` and an ideal `I ≤ 𝔪` with `M / IM` of finite length,
`Module.supportDim R M ≤ (I.hilbertSamuelPoly M).natDegree` (compare Stacks §10.60,
[Tag 00KD](https://stacks.math.columbia.edu/tag/00KD), and Matsumura Theorem 13.4). -/
theorem supportDim_le_natDegree_hilbertSamuelPoly {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hI : I ≤ maximalIdeal R) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    Module.supportDim R M ≤ (I.hilbertSamuelPoly M).natDegree := by
  by_cases hM0 : Subsingleton M
  · simp [Module.supportDim_eq_bot_of_subsingleton]
  rw [Module.supportDim, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  obtain ⟨p, _, hp_le, hD, hD_deg⟩ :=
    exists_associatedPrime_quotient_natDegree_le hM (l 0).property
  exact (Module.length_ltSeries_le_supportDim_quotient l hp_le).trans
    (supportDim_le_of_natDegree_le_aux (I.hilbertSamuelPoly M).natDegree hI (R ⧸ p) hD hD_deg)

/-- **Hilbert–Samuel degree equals support dimension.** For a finite module `M` over a noetherian
local ring `(R, 𝔪)` and an ideal `I ≤ 𝔪` with `M / IM` of finite length,
`deg P_I(M) = Module.supportDim R M` in `WithBot ℕ∞` (including `⊥ = ⊥` when `M = 0`). -/
theorem degree_hilbertSamuelPoly_eq_of_supportDim_eq {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hI : I ≤ maximalIdeal R)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    WithBot.map (Nat.cast : ℕ → ℕ∞) (I.hilbertSamuelPoly M).degree = Module.supportDim R M := by
  by_cases hM0 : Subsingleton M
  · have : Subsingleton (M ⧸ (I • (⊤ : Submodule R M))) := (Submodule.mkQ_surjective _).subsingleton
    rw [hilbertSamuelPoly_eq_zero_of_subsingleton, Module.supportDim_eq_bot_of_subsingleton]
    rfl
  · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM0
    obtain ⟨d, hd⟩ := Module.exists_supportDim_eq_natCast (R := R) (M := M)
    have hne := I.hilbertSamuelPoly_ne_zero_of_le_jacobson (IsNoetherian.noetherian I)
      (hI.trans_eq (ringJacobson_eq_maximalIdeal (R := R)).symm) hM
    have hnat : (I.hilbertSamuelPoly M).natDegree = d := by
      refine le_antisymm (natDegree_hilbertSamuelPoly_le_of_supportDim_le hd.le) ?_
      have hle := supportDim_le_natDegree_hilbertSamuelPoly hI hM
      rw [hd] at hle
      exact_mod_cast hle
    rw [Polynomial.degree_eq_natDegree hne, hnat, hd]
    rfl

/-- **Hilbert–Samuel `natDegree` equals support dimension.** For a finite module `M` over a
noetherian local ring `(R, 𝔪)` and an ideal `I ≤ 𝔪` with `M / IM` of finite length, if
`Module.supportDim R M = d` for `d : ℕ`, then `(I.hilbertSamuelPoly M).natDegree = d`. -/
@[stacks 00KD]
theorem natDegree_hilbertSamuelPoly_eq_of_supportDim_eq {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hI : I ≤ maximalIdeal R)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {d : ℕ} (hd : Module.supportDim R M = d) :
    (I.hilbertSamuelPoly M).natDegree = d := by
  have hdeg := degree_hilbertSamuelPoly_eq_of_supportDim_eq hI hM
  rw [hd] at hdeg
  have hne : I.hilbertSamuelPoly M ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.degree_zero] at hdeg
    exact absurd hdeg (by simp)
  simpa [Polynomial.degree_eq_natDegree hne] using hdeg

section MultiplicitySupportDim

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- For a finite module `M` over a noetherian local ring and any ideal `I`, the normalized
multiplicity vanishes in degrees strictly above `Module.supportDim R M` (using the `0` convention
when `M / IM` does not have finite length). -/
theorem hilbertSamuelMult_eq_zero_of_supportDim_lt
    {d : ℕ} (hd : Module.supportDim R M < d) :
    I.hilbertSamuelMult M d = 0 := by
  refine hilbertSamuelMult_eq_zero_of_degree_lt ?_
  by_cases hM0 : Subsingleton M
  · have : Subsingleton (M ⧸ (I • (⊤ : Submodule R M))) := (Submodule.mkQ_surjective _).subsingleton
    simp [hilbertSamuelPoly_eq_zero_of_subsingleton]
  · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM0
    obtain ⟨k, hk⟩ := Module.exists_supportDim_eq_natCast (R := R) (M := M)
    rw [hk] at hd
    exact (degree_hilbertSamuelPoly_le_of_supportDim_le hk.le).trans_lt
      (WithBot.coe_lt_coe.mpr (by exact_mod_cast hd))

/-- For a finite module `M` over a noetherian local ring and any ideal `I`, the normalized
multiplicity is nonnegative in every degree `d ≥ Module.supportDim R M` (using the `0` convention
when `M / IM` does not have finite length). -/
theorem hilbertSamuelMult_nonneg_of_supportDim_le
    {d : ℕ} (hd : Module.supportDim R M ≤ d) :
    0 ≤ I.hilbertSamuelMult M d :=
  hilbertSamuelMult_nonneg (natDegree_hilbertSamuelPoly_le_of_supportDim_le hd)

/-- For a finite module `M` over a noetherian local ring `(R, 𝔪)` and an ideal `I ≤ 𝔪` with
`M / IM` of finite length, the normalized multiplicity is strictly positive in degree
`d = Module.supportDim R M`. -/
theorem hilbertSamuelMult_pos_of_supportDim_eq (hI : I ≤ maximalIdeal R)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {d : ℕ} (hd : Module.supportDim R M = d) :
    0 < I.hilbertSamuelMult M d := by
  have : Nontrivial M :=
    (Module.supportDim_ne_bot_iff_nontrivial R M).mp (by rw [hd]; exact WithBot.natCast_ne_bot d)
  have hP := I.hilbertSamuelPoly_ne_zero_of_le_jacobson (IsNoetherian.noetherian I)
    (hI.trans_eq (ringJacobson_eq_maximalIdeal (R := R)).symm) hM
  exact hilbertSamuelMult_pos_of_natDegree_eq_of_ne_zero hP
    (natDegree_hilbertSamuelPoly_eq_of_supportDim_eq hI hM hd)

variable (I M) in
/-- For a finite module `M` over a noetherian local ring and any ideal `I`, the normalized
multiplicity `I.hilbertSamuelMult M d` is an integer for every `d ≥ Module.supportDim R M`
(using the `0` convention when `M / IM` does not have finite length). -/
theorem exists_int_hilbertSamuelMult_of_supportDim_le
    {d : ℕ} (hd : Module.supportDim R M ≤ d) :
    ∃ m : ℤ, I.hilbertSamuelMult M d = m :=
  exists_int_hilbertSamuelMult I M (natDegree_hilbertSamuelPoly_le_of_supportDim_le hd)

variable (I M) in
/-- For a finite module `M` over a noetherian local ring and any ideal `I`, the normalized
multiplicity `I.hilbertSamuelMult M d` is a natural number for every `d ≥ Module.supportDim R M`
(using the `0` convention when `M / IM` does not have finite length). -/
theorem exists_natCast_hilbertSamuelMult_of_supportDim_le
    {d : ℕ} (hd : Module.supportDim R M ≤ d) :
    ∃ m : ℕ, I.hilbertSamuelMult M d = m :=
  exists_natCast_hilbertSamuelMult I M (natDegree_hilbertSamuelPoly_le_of_supportDim_le hd)

end MultiplicitySupportDim

/-- **Artin–Rees additivity of multiplicity under a support-dimension bound.** For a short exact
sequence `0 → M₁ → M₂ → M₃ → 0` of finite modules over a noetherian local ring with `M₂ / IM₂` of
finite length, the degree-`d` normalized multiplicity is additive whenever
`Module.supportDim R M₂ ≤ d`. -/
theorem hilbertSamuelMult_eq_add_of_exact_of_supportDim_le {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂))))
    {d : ℕ} (hd : Module.supportDim R M₂ ≤ d) :
    I.hilbertSamuelMult M₂ d = I.hilbertSamuelMult M₁ d + I.hilbertSamuelMult M₃ d :=
  I.hilbertSamuelMult_eq_add_of_exact hf hg hex hM₂
    (natDegree_hilbertSamuelPoly_le_of_supportDim_le hd)

end SupportDim

end Ideal
