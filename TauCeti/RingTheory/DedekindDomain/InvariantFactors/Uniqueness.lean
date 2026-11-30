/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Local
import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Semilocal
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Localization.AsSubring

/-!
# Uniqueness of invariant factors and quotient decomposition

Any two simultaneous pseudo-bases of a pair `(M, N)` of full lattices over a Dedekind domain `R`
with antitone fractional invariant factors `𝔟 i * (𝔞 i)⁻¹` yield the same invariant factors
(`Submodule.invariantFactor_eq_of_pseudoBasis_pair`), proved by scaling to `N ≤ M`, localizing at
each height-one prime `v`, and reducing to
`Submodule.associated_of_span_eq_of_isDiscreteValuationRing`.
For `N ≤ M`, a simultaneous pseudo-basis also decomposes the torsion quotient `M ⧸ N` as
`∏ i, (R ⧸ 𝔡 i)` (`Submodule.nonempty_quotient_linearEquiv_pi_quotient`).

## Main results

* `Submodule.invariantFactor_eq_of_pseudoBasis_pair`: uniqueness of the fractional invariant factors
  `𝔟 i * (𝔞 i)⁻¹` of a simultaneous pseudo-basis.
* `Submodule.invariantFactor_ideal_eq_of_pseudoBasis_pair`: uniqueness of the integral invariant
  factors `𝔡 i` when `N ≤ M`.
* `Submodule.nonempty_quotient_linearEquiv_pi_quotient`: decomposition of `M ⧸ N` as
  `∏ i, (R ⧸ 𝔡 i)`.

## References

* H. Cohen, *Advanced Topics in Computational Number Theory*, Graduate Texts in Mathematics 193,
  Springer, 2000, Section 1.7 (Smith normal form and invariant factors over Dedekind domains).
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021, §9.3.
-/

public section

open IsDedekindDomain Module Submodule
open scoped nonZeroDivisors

namespace Submodule

section Uniqueness

variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- **Uniqueness of invariant factors of a simultaneous pseudo-basis.** Any two simultaneous
pseudo-bases of `(M, N)` with antitone fractional invariant factors `𝔟 i * (𝔞 i)⁻¹` and
`𝔟' i * (𝔞' i)⁻¹` have the same invariant factors. -/
theorem invariantFactor_eq_of_pseudoBasis_pair {n : ℕ} (M N : Submodule R V)
    (b b' : Basis (Fin n) K V)
    (𝔞 𝔟 𝔞' 𝔟' : Fin n → FractionalIdeal R⁰ K)
    (h𝔞0 : ∀ i, 𝔞 i ≠ 0) (h𝔟0 : ∀ i, 𝔟 i ≠ 0)
    (h𝔞'0 : ∀ i, 𝔞' i ≠ 0) (h𝔟'0 : ∀ i, 𝔟' i ≠ 0)
    (hanti : Antitone fun i ↦ 𝔟 i * (𝔞 i)⁻¹)
    (hanti' : Antitone fun i ↦ 𝔟' i * (𝔞' i)⁻¹)
    (hM : ∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i)
    (hN : ∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ 𝔟 i)
    (hM' : ∀ x, x ∈ M ↔ ∀ i, b'.repr x i ∈ 𝔞' i)
    (hN' : ∀ x, x ∈ N ↔ ∀ i, b'.repr x i ∈ 𝔟' i) :
    ∀ i, 𝔟 i * (𝔞 i)⁻¹ = 𝔟' i * (𝔞' i)⁻¹ := by
  classical
  choose c₁ hc₁_mem hc₁ using fun i ↦ (𝔟 i * (𝔞 i)⁻¹).isFractional
  choose c₂ hc₂_mem hc₂ using fun i ↦ (𝔟' i * (𝔞' i)⁻¹).isFractional
  let c : R := ∏ i : Fin n, (c₁ i : R) * (c₂ i : R)
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    mul_ne_zero (nonZeroDivisors.ne_zero (hc₁_mem i)) (nonZeroDivisors.ne_zero (hc₂_mem i))
  have hcK0 : algebraMap R K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc0
  let cI : FractionalIdeal R⁰ K := FractionalIdeal.spanSingleton R⁰ (algebraMap R K c)
  have hcI0 : cI ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hcK0
  have hle_c (I : FractionalIdeal R⁰ K) {d : R}
      (hd : ∀ x ∈ I, IsLocalization.IsInteger R (d • x)) (hdc : d ∣ c) : cI * I ≤ 1 := by
    rw [FractionalIdeal.spanSingleton_mul_le_iff]
    intro x hx
    obtain ⟨q, hq⟩ := hdc
    obtain ⟨r, hr⟩ := hd x hx
    refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨q * r, ?_⟩
    rw [map_mul, hr, Algebra.smul_def, hq, map_mul]
    ring
  have hle₁ (i : Fin n) : cI * (𝔟 i * (𝔞 i)⁻¹) ≤ 1 :=
    hle_c _ (hc₁ i) ((dvd_mul_right _ _).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  have hle₂ (i : Fin n) : cI * (𝔟' i * (𝔞' i)⁻¹) ≤ 1 :=
    hle_c _ (hc₂ i) ((dvd_mul_left _ _).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  choose 𝔡 h𝔡 using fun i ↦ FractionalIdeal.le_one_iff_exists_coeIdeal.mp (hle₁ i)
  choose 𝔡' h𝔡' using fun i ↦ FractionalIdeal.le_one_iff_exists_coeIdeal.mp (hle₂ i)
  have h𝔡0 (i : Fin n) : 𝔡 i ≠ ⊥ := fun h0 ↦ by
    have hmul0 : cI * (𝔟 i * (𝔞 i)⁻¹) = 0 := by rw [← h𝔡 i, h0, FractionalIdeal.coeIdeal_bot]
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · exact hcI0 h1
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · exact h𝔟0 i h3
      · exact inv_ne_zero (h𝔞0 i) h4
  have h𝔡'0 (i : Fin n) : 𝔡' i ≠ ⊥ := fun h0 ↦ by
    have hmul0 : cI * (𝔟' i * (𝔞' i)⁻¹) = 0 := by rw [← h𝔡' i, h0, FractionalIdeal.coeIdeal_bot]
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · exact hcI0 h1
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · exact h𝔟'0 i h3
      · exact inv_ne_zero (h𝔞'0 i) h4
  have h𝔡chain : ∀ ⦃i j : Fin n⦄, i ≤ j → 𝔡 i ∣ 𝔡 j := fun i j hij ↦ by
    rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal K, h𝔡 i, h𝔡 j]
    exact mul_le_mul_right (hanti hij) cI
  have h𝔡'chain : ∀ ⦃i j : Fin n⦄, i ≤ j → 𝔡' i ∣ 𝔡' j := fun i j hij ↦ by
    rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal K, h𝔡' i, h𝔡' j]
    exact mul_le_mul_right (hanti' hij) cI
  let cN : Submodule R V := N.map (Algebra.lsmul R R V c)
  have hcN_b (x : V) : x ∈ cN ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i := by
    have hmul (i : Fin n) : (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i = cI * 𝔟 i := by
      rw [h𝔡 i]
      simp only [mul_assoc, inv_mul_cancel₀ (h𝔞0 i), mul_one]
    simp only [hmul]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩ i
      have hcy : b.repr (Algebra.lsmul R R V c y) i = algebraMap R K c * b.repr y i := by
        change b.repr (c • y) i = _
        rw [← algebraMap_smul K c, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hcy]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ _)
        ((hN y).mp hy i)
    · refine ⟨(algebraMap R K c)⁻¹ • x, (hN _).mpr fun i ↦ ?_, ?_⟩
      · have hmem := FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self R⁰ (algebraMap R K c)⁻¹) (h i)
        have heq : FractionalIdeal.spanSingleton R⁰ (algebraMap R K c)⁻¹ * (cI * 𝔟 i) = 𝔟 i := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcK0, map_one, one_mul]
        rw [heq] at hmem
        simpa [map_smul, smul_eq_mul] using hmem
      · change c • ((algebraMap R K c)⁻¹ • x) = x
        rw [← algebraMap_smul K c, smul_smul, mul_inv_cancel₀ hcK0, one_smul]
  have hcN_b' (x : V) : x ∈ cN ↔ ∀ i, b'.repr x i ∈ (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i := by
    have hmul (i : Fin n) : (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i = cI * 𝔟' i := by
      rw [h𝔡' i]
      simp only [mul_assoc, inv_mul_cancel₀ (h𝔞'0 i), mul_one]
    simp only [hmul]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩ i
      have hcy : b'.repr (Algebra.lsmul R R V c y) i = algebraMap R K c * b'.repr y i := by
        change b'.repr (c • y) i = _
        rw [← algebraMap_smul K c, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hcy]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ _)
        ((hN' y).mp hy i)
    · refine ⟨(algebraMap R K c)⁻¹ • x, (hN' _).mpr fun i ↦ ?_, ?_⟩
      · have hmem := FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self R⁰ (algebraMap R K c)⁻¹) (h i)
        have heq :
            FractionalIdeal.spanSingleton R⁰ (algebraMap R K c)⁻¹ * (cI * 𝔟' i) = 𝔟' i := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcK0, map_one, one_mul]
        rw [heq] at hmem
        simpa [map_smul, smul_eq_mul] using hmem
      · change c • ((algebraMap R K c)⁻¹ • x) = x
        rw [← algebraMap_smul K c, smul_smul, mul_inv_cancel₀ hcK0, one_smul]
  have hd_eq (i : Fin n) : 𝔡 i = 𝔡' i := by
    apply FractionalIdeal.coeIdeal_injective' (P := K) le_rfl
    rw [FractionalIdeal.eq_iff_forall_count_eq
      (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡0 i))
      (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡'0 i))]
    intro v
    let O := Localization.subalgebra.ofField K v.asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
    have : IsDiscreteValuationRing O :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot O
    have : IsFractionRing O K := Localization.subalgebra.isFractionRing_ofField K _ _
    choose a ha0 hspan_a using fun j ↦ v.exists_span_atPrime_eq_span_singleton (𝔞 j) (h𝔞0 j)
    choose a' ha'0 hspan_a' using fun j ↦ v.exists_span_atPrime_eq_span_singleton (𝔞' j) (h𝔞'0 j)
    choose d_O hdO0 hspan_d using fun j ↦
      v.exists_span_coeIdeal_atPrime_eq_span_singleton K (𝔡 j) (h𝔡0 j)
    choose d'_O hd'O0 hspan_d' using fun j ↦
      v.exists_span_coeIdeal_atPrime_eq_span_singleton K (𝔡' j) (h𝔡'0 j)
    let ub : Basis (Fin n) K V := b.unitsSMul fun j ↦ Units.mk0 (a j) (ha0 j)
    let ub' : Basis (Fin n) K V := b'.unitsSMul fun j ↦ Units.mk0 (a' j) (ha'0 j)
    have hub (j : Fin n) : ub j = a j • b j := by
      dsimp only [ub]
      rw [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
    have hub' (j : Fin n) : ub' j = a' j • b' j := by
      dsimp only [ub']
      rw [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
    have hM_O : Submodule.span O (Set.range ub) = Submodule.span O (Set.range ub') := by
      have h1 := span_subalgebra_eq_span_range O M b 𝔞 hM a hspan_a
      have h2 := span_subalgebra_eq_span_range O M b' 𝔞' hM' a' hspan_a'
      simpa [← hub, ← hub'] using h1.symm.trans h2
    have hcN_O : Submodule.span O (Set.range fun j ↦ d_O j • ub j) =
        Submodule.span O (Set.range fun j ↦ d'_O j • ub' j) := by
      have hmul₁ (j : Fin n) :
          Submodule.span O (((𝔡 j : FractionalIdeal R⁰ K) * 𝔞 j : FractionalIdeal R⁰ K) : Set K) =
            Submodule.span O {algebraMap O K (d_O j) * a j} :=
        FractionalIdeal.span_mul_eq_span_singleton O (𝔡 j : FractionalIdeal R⁰ K) (𝔞 j)
          (hspan_d j) (hspan_a j)
      have hmul₂ (j : Fin n) :
          Submodule.span O
              (((𝔡' j : FractionalIdeal R⁰ K) * 𝔞' j : FractionalIdeal R⁰ K) : Set K) =
            Submodule.span O {algebraMap O K (d'_O j) * a' j} :=
        FractionalIdeal.span_mul_eq_span_singleton O (𝔡' j : FractionalIdeal R⁰ K) (𝔞' j)
          (hspan_d' j) (hspan_a' j)
      have h1 := span_subalgebra_eq_span_range O cN b
        (fun j ↦ (𝔡 j : FractionalIdeal R⁰ K) * 𝔞 j) hcN_b
        (fun j ↦ algebraMap O K (d_O j) * a j) hmul₁
      have h2 := span_subalgebra_eq_span_range O cN b'
        (fun j ↦ (𝔡' j : FractionalIdeal R⁰ K) * 𝔞' j) hcN_b'
        (fun j ↦ algebraMap O K (d'_O j) * a' j) hmul₂
      have hrange₁ : (Set.range fun j ↦ (algebraMap O K (d_O j) * a j) • b j) =
          Set.range fun j ↦ d_O j • ub j := by
        refine congrArg Set.range (funext fun j ↦ ?_)
        rw [hub, Subalgebra.smul_def, smul_smul]
        rfl
      have hrange₂ : (Set.range fun j ↦ (algebraMap O K (d'_O j) * a' j) • b' j) =
          Set.range fun j ↦ d'_O j • ub' j := by
        refine congrArg Set.range (funext fun j ↦ ?_)
        rw [hub', Subalgebra.smul_def, smul_smul]
        rfl
      rw [hrange₁] at h1
      rw [hrange₂] at h2
      exact h1.symm.trans h2
    have hdO_chain : ∀ ⦃j k : Fin n⦄, j ≤ k → d_O j ∣ d_O k := fun j k hjk ↦ by
      have hle : (𝔡 k : FractionalIdeal R⁰ K) ≤ (𝔡 j : FractionalIdeal R⁰ K) :=
        (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp (h𝔡chain hjk))
      have hk_mem : algebraMap O K (d_O k) ∈ Submodule.span O {algebraMap O K (d_O j)} := by
        rw [← hspan_d j]
        exact span_mono hle (hspan_d k ▸ subset_span (Set.mem_singleton _))
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hk_mem
      exact ⟨q, IsFractionRing.injective O K (by rw [← hq, Algebra.smul_def, map_mul, mul_comm])⟩
    have hd'O_chain : ∀ ⦃j k : Fin n⦄, j ≤ k → d'_O j ∣ d'_O k := fun j k hjk ↦ by
      have hle : (𝔡' k : FractionalIdeal R⁰ K) ≤ (𝔡' j : FractionalIdeal R⁰ K) :=
        (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp (h𝔡'chain hjk))
      have hk_mem : algebraMap O K (d'_O k) ∈ Submodule.span O {algebraMap O K (d'_O j)} := by
        rw [← hspan_d' j]
        exact span_mono hle (hspan_d' k ▸ subset_span (Set.mem_singleton _))
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hk_mem
      exact ⟨q, IsFractionRing.injective O K (by rw [← hq, Algebra.smul_def, map_mul, mul_comm])⟩
    have hassoc := associated_of_span_eq_of_isDiscreteValuationRing ub ub' d_O d'_O hdO0 hd'O0
      hdO_chain hd'O_chain hM_O hcN_O i
    obtain ⟨u, hu⟩ := hassoc
    have hcnt₁ := v.count_eq_count_spanSingleton_of_span_atPrime_eq
      (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡0 i))
      ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hdO0 i)) (hspan_d i)
    have hcnt₂ := v.count_eq_count_spanSingleton_of_span_atPrime_eq
      (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡'0 i))
      ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hd'O0 i)) (hspan_d' i)
    rw [hcnt₁, hcnt₂, FractionalIdeal.count_spanSingleton_eq_neg_log_valuation,
      FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
    have hint : (v.valuation K).Integers O := v.integers_valuation_of_isLocalizationAtPrime O
    have hval :
        v.valuation K (algebraMap O K (d'_O i)) = v.valuation K (algebraMap O K (d_O i)) := by
      rw [← hu, map_mul, map_mul, hint.valuation_unit u, mul_one]
    rw [hval]
  intro i
  have hci : cI * (𝔟 i * (𝔞 i)⁻¹) = cI * (𝔟' i * (𝔞' i)⁻¹) := by
    rw [← h𝔡 i, ← h𝔡' i, hd_eq i]
  have hmul := congrArg (fun x ↦ cI⁻¹ * x) hci
  simpa [← mul_assoc, inv_mul_cancel₀ hcI0] using hmul

/-- **Uniqueness of integral invariant factors.** For `N ≤ M`, any two simultaneous pseudo-bases
with divisibility chains `𝔡 0 ∣ ⋯ ∣ 𝔡 (n - 1)` and `𝔡' 0 ∣ ⋯ ∣ 𝔡' (n - 1)` determine the same
invariant factor ideals `𝔡 = 𝔡'`. -/
theorem invariantFactor_ideal_eq_of_pseudoBasis_pair {n : ℕ} (M N : Submodule R V)
    (b b' : Basis (Fin n) K V) (𝔞 𝔞' : Fin n → FractionalIdeal R⁰ K)
    (𝔡 𝔡' : Fin n → Ideal R) (h𝔞0 : ∀ i, 𝔞 i ≠ 0) (h𝔡0 : ∀ i, 𝔡 i ≠ ⊥)
    (h𝔞'0 : ∀ i, 𝔞' i ≠ 0) (h𝔡'0 : ∀ i, 𝔡' i ≠ ⊥)
    (hchain : ∀ ⦃i j⦄, i ≤ j → 𝔡 i ∣ 𝔡 j) (hchain' : ∀ ⦃i j⦄, i ≤ j → 𝔡' i ∣ 𝔡' j)
    (hM : ∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i)
    (hN : ∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i)
    (hM' : ∀ x, x ∈ M ↔ ∀ i, b'.repr x i ∈ 𝔞' i)
    (hN' : ∀ x, x ∈ N ↔ ∀ i, b'.repr x i ∈ (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i) :
    𝔡 = 𝔡' := by
  have heq := invariantFactor_eq_of_pseudoBasis_pair M N b b' 𝔞
    (fun i ↦ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) 𝔞' (fun i ↦ (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i)
    h𝔞0 (fun i ↦ mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡0 i)) (h𝔞0 i))
    h𝔞'0 (fun i ↦ mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡'0 i)) (h𝔞'0 i))
    (fun i j hij ↦ by
      simpa [mul_assoc, mul_inv_cancel₀ (h𝔞0 i), mul_inv_cancel₀ (h𝔞0 j)] using
        (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp (hchain hij)))
    (fun i j hij ↦ by
      simpa [mul_assoc, mul_inv_cancel₀ (h𝔞'0 i), mul_inv_cancel₀ (h𝔞'0 j)] using
        (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp (hchain' hij)))
    hM hN hM' hN'
  funext i
  have hi := heq i
  simp only [mul_assoc, mul_inv_cancel₀ (h𝔞0 i), mul_inv_cancel₀ (h𝔞'0 i), mul_one] at hi
  exact FractionalIdeal.coeIdeal_injective' (P := K) le_rfl hi

/-- **Quotient decomposition from a simultaneous pseudo-basis.** If `M = ⊕ i, 𝔞 i • b i` and
`N = ⊕ i, 𝔡 i • 𝔞 i • b i` for nonzero fractional ideals `𝔞 i` and nonzero integral ideals
`𝔡 i`, then `M ⧸ N` is `R`-linearly isomorphic to `∏ i, (R ⧸ 𝔡 i)`. -/
theorem nonempty_quotient_linearEquiv_pi_quotient {κ : Type*} [Finite κ]
    (M N : Submodule R V) (b : Basis κ K V) (𝔞 : κ → FractionalIdeal R⁰ K) (𝔡 : κ → Ideal R)
    (h𝔞0 : ∀ i, 𝔞 i ≠ 0) (h𝔡0 : ∀ i, 𝔡 i ≠ ⊥)
    (hM : ∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i)
    (hN : ∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) :
    Nonempty ((M ⧸ N.submoduleOf M) ≃ₗ[R] (i : κ) → (R ⧸ 𝔡 i)) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let eM : M ≃ₗ[R] ((i : κ) → (𝔞 i : Submodule R K)) :=
    { toFun := fun x i ↦ ⟨b.repr (x : V) i, (hM (x : V)).mp x.property i⟩
      invFun := fun f ↦ ⟨∑ i : κ, (f i : K) • b i, (hM _).mpr fun j ↦ by
        rw [← b.coord_apply, map_sum]
        have hterm (i : κ) : b.coord j ((f i : K) • b i) = if i = j then (f i : K) else 0 := by
          rw [map_smul, Basis.coord_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
          by_cases h : i = j <;> simp [h]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (f j).property⟩
      map_add' := fun x y ↦ funext fun i ↦ Subtype.ext (by simp)
      map_smul' := fun r x ↦ funext fun i ↦ Subtype.ext (by
        dsimp only [RingHom.id_apply]
        rw [SetLike.val_smul, Pi.smul_apply, SetLike.val_smul,
          ← algebraMap_smul K r (x : V), map_smul, Finsupp.smul_apply, algebraMap_smul])
      left_inv := fun x ↦ Subtype.ext (b.sum_repr (x : V))
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext (by
        dsimp only
        rw [← b.coord_apply, map_sum]
        have hterm (j : κ) : b.coord i ((f j : K) • b j) = if j = i then (f j : K) else 0 := by
          rw [map_smul, Basis.coord_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
          by_cases h : j = i <;> simp [h]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]) }
  let L : ∀ i : κ, Submodule R (𝔞 i : Submodule R K) :=
    fun i ↦ ((𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i : FractionalIdeal R⁰ K).coeToSubmodule.submoduleOf
      (𝔞 i : Submodule R K)
  have hmapN : (N.submoduleOf M).map (eM : M →ₗ[R] _) = Submodule.pi Set.univ L := by
    ext f
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_pi, Set.mem_univ, forall_true_left, L,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hxN, rfl⟩ i
      exact (hN (x : V)).mp hxN i
    · intro hf
      refine ⟨eM.symm f, (hN _).mpr fun i ↦ ?_, eM.apply_symm_apply f⟩
      have hfi : eM (eM.symm f) i = f i := congrFun (eM.apply_symm_apply f) i
      change ((eM (eM.symm f) i : (𝔞 i : Submodule R K)) : K) ∈ _
      rw [hfi]
      exact hf i
  let q_pi := Submodule.quotientPi L
  have hcomp (i : κ) : Nonempty (((𝔞 i : Submodule R K) ⧸ L i) ≃ₗ[R] (R ⧸ 𝔡 i)) := by
    obtain ⟨a, ha, I, hI, hcop⟩ :=
      FractionalIdeal.exists_coeIdeal_eq_spanSingleton_mul_and_sup_eq_top
        (Ne.isUnit (h𝔞0 i)).unit (Ideal.finite_setOfPred_isMaximal_and_le_of_ne_bot (h𝔡0 i))
    have hI' : (I : FractionalIdeal R⁰ K) = FractionalIdeal.spanSingleton R⁰ a * 𝔞 i := hI
    let e_ai : (𝔞 i : Submodule R K) ≃ₗ[R] (I : Ideal R) :=
      (FractionalIdeal.spanSingletonMulEquiv (IsRegular.of_ne_zero ha).left (𝔞 i)).trans
        ((LinearEquiv.ofEq _ _ (congrArg FractionalIdeal.coeToSubmodule hI'.symm)).trans
          (FractionalIdeal.coeIdealEquiv I))
    let φ : (𝔞 i : Submodule R K) →ₗ[R] (R ⧸ 𝔡 i) :=
      (𝔡 i).mkQ ∘ₗ (I : Submodule R R).subtype ∘ₗ e_ai.toLinearMap
    have hker : LinearMap.ker φ = L i := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.coe_subtype]
      change Ideal.Quotient.mk (𝔡 i) (e_ai x : R) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hmul : (I : Ideal R) * 𝔡 i = I ⊓ 𝔡 i :=
        Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop)
      have ha_eq : (e_ai x : R) ∈ 𝔡 i ↔
          algebraMap R K (e_ai x : R) ∈ (FractionalIdeal.spanSingleton R⁰ a *
            ((𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) : FractionalIdeal R⁰ K) := by
        have heq_mul : (FractionalIdeal.spanSingleton R⁰ a *
            ((𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) : FractionalIdeal R⁰ K) =
            ((I * 𝔡 i : Ideal R) : FractionalIdeal R⁰ K) := by
          rw [mul_left_comm, ← hI', ← FractionalIdeal.coeIdeal_mul, mul_comm I (𝔡 i)]
        rw [heq_mul, hmul, FractionalIdeal.mem_coeIdeal]
        refine ⟨fun hx ↦ ⟨(e_ai x : R), ⟨(e_ai x).property, hx⟩, rfl⟩, ?_⟩
        rintro ⟨r, ⟨_, hr⟩, hreq⟩
        rwa [IsFractionRing.injective R K hreq] at hr
      have h_alg : algebraMap R K (e_ai x : R) = a * (x : K) := by
        dsimp only [e_ai, LinearEquiv.trans_apply]
        rw [FractionalIdeal.algebraMap_coeIdealEquiv_apply]
        exact FractionalIdeal.coe_spanSingletonMulEquiv_apply _ (𝔞 i) x
      rw [ha_eq, h_alg]
      change _ ↔ (x : K) ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i
      constructor
      · intro hx
        have hmem := FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self R⁰ a⁻¹) hx
        have heq : FractionalIdeal.spanSingleton R⁰ a⁻¹ *
            (FractionalIdeal.spanSingleton R⁰ a * ((𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i)) =
            (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
        rw [heq] at hmem
        simpa [← mul_assoc, inv_mul_cancel₀ ha] using hmem
      · intro hx
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ a) hx
    have hsurj : Function.Surjective φ := fun q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have h1 : r ∈ (I : Ideal R) ⊔ 𝔡 i := hcop ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨y, hyI, z, hzD, hyz⟩ := h1
      refine ⟨e_ai.symm ⟨y, hyI⟩, ?_⟩
      simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, e_ai.apply_symm_apply,
        Submodule.coe_subtype, Submodule.mkQ_apply]
      change Ideal.Quotient.mk (𝔡 i) y = Ideal.Quotient.mk (𝔡 i) r
      rw [Ideal.Quotient.eq]
      have hsub : y - r = -z := by rw [← hyz]; ring
      rw [hsub]
      exact (𝔡 i).neg_mem hzD
    exact ⟨(Submodule.quotEquivOfEq (L i) (LinearMap.ker φ) hker.symm).trans
      (φ.quotKerEquivOfSurjective hsurj)⟩
  let eq_i (i : κ) : ((𝔞 i : Submodule R K) ⧸ L i) ≃ₗ[R] (R ⧸ 𝔡 i) :=
    Classical.choice (hcomp i)
  let q_prod : ((i : κ) → ((𝔞 i : Submodule R K) ⧸ L i)) ≃ₗ[R] ((i : κ) → (R ⧸ 𝔡 i)) :=
    LinearEquiv.piCongrRight eq_i
  let ψ : M →ₗ[R] (((i : κ) → (𝔞 i : Submodule R K)) ⧸ Submodule.pi Set.univ L) :=
    (Submodule.pi Set.univ L).mkQ ∘ₗ eM.toLinearMap
  have hkerψ : N.submoduleOf M = LinearMap.ker ψ := by
    ext x
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearEquiv.coe_coe]
    rw [← hmapN]
    exact ⟨fun hx ↦ Submodule.mem_map_of_mem hx, fun ⟨y, hy, hyx⟩ ↦ eM.injective hyx ▸ hy⟩
  have hsurjψ : Function.Surjective ψ :=
    (Submodule.mkQ_surjective _).comp eM.surjective
  let q_map : (M ⧸ N.submoduleOf M) ≃ₗ[R]
      (((i : κ) → (𝔞 i : Submodule R K)) ⧸ Submodule.pi Set.univ L) :=
    (Submodule.quotEquivOfEq (N.submoduleOf M) (LinearMap.ker ψ) hkerψ).trans
      (ψ.quotKerEquivOfSurjective hsurjψ)
  exact ⟨q_map.trans (q_pi.trans q_prod)⟩

end Uniqueness

end Submodule
