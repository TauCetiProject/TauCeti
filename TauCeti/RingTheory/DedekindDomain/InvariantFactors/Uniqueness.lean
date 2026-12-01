/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Local
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.RingTheory.DedekindDomain.PseudoBasis
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv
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

private theorem clearedIdeal_of_antitone {n : ℕ} (N : Submodule R V)
    {c : R} (hcK0 : algebraMap R K c ≠ 0) (b : Basis (Fin n) K V)
    (𝔞 𝔟 : Fin n → FractionalIdeal R⁰ K) (h𝔞0 : ∀ i, 𝔞 i ≠ 0) (h𝔟0 : ∀ i, 𝔟 i ≠ 0)
    (hanti : Antitone fun i ↦ 𝔟 i * (𝔞 i)⁻¹)
    (hN : ∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ 𝔟 i)
    (hle : ∀ i, FractionalIdeal.spanSingleton R⁰ (algebraMap R K c) * (𝔟 i * (𝔞 i)⁻¹) ≤ 1) :
    let cI := FractionalIdeal.spanSingleton R⁰ (algebraMap R K c)
    ∃ 𝔡 : Fin n → Ideal R,
      (∀ i, (𝔡 i : FractionalIdeal R⁰ K) = cI * (𝔟 i * (𝔞 i)⁻¹)) ∧
      (∀ i, 𝔡 i ≠ ⊥) ∧ (∀ ⦃i j : Fin n⦄, i ≤ j → 𝔡 i ∣ 𝔡 j) ∧
      (∀ x, x ∈ N.map (Algebra.lsmul R R V c) ↔
        ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) := by
  intro cI
  have hcI0 : cI ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hcK0
  choose 𝔡 h𝔡 using fun i ↦ FractionalIdeal.le_one_iff_exists_coeIdeal.mp (hle i)
  have h𝔡0 (i : Fin n) : 𝔡 i ≠ ⊥ := fun h0 ↦ by
    have hmul0 : cI * (𝔟 i * (𝔞 i)⁻¹) = 0 := by rw [← h𝔡 i, h0, FractionalIdeal.coeIdeal_bot]
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · exact hcI0 h1
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · exact h𝔟0 i h3
      · exact inv_ne_zero (h𝔞0 i) h4
  have h𝔡chain : ∀ ⦃i j : Fin n⦄, i ≤ j → 𝔡 i ∣ 𝔡 j := fun i j hij ↦ by
    rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal K, h𝔡 i, h𝔡 j]
    exact mul_le_mul_right (hanti hij) cI
  have hcN (x : V) : x ∈ N.map (Algebra.lsmul R R V c) ↔
      ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i := by
    have hmul (i : Fin n) : (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i =
        FractionalIdeal.spanSingleton R⁰ (algebraMap R K c) * 𝔟 i := by
      rw [h𝔡 i]; simp only [mul_assoc, inv_mul_cancel₀ (h𝔞0 i), mul_one]
    simpa only [hmul] using Submodule.mem_map_lsmul_iff_forall_repr_mem hcK0 N b 𝔟 hN x
  exact ⟨𝔡, h𝔡, h𝔡0, h𝔡chain, hcN⟩

omit [IsScalarTower R K V] in
private theorem count_clearedIdeal_eq_atPrime {n : ℕ} (M cN : Submodule R V)
    (b b' : Basis (Fin n) K V) (𝔞 𝔞' : Fin n → FractionalIdeal R⁰ K) (𝔡 𝔡' : Fin n → Ideal R)
    (h𝔞0 : ∀ i, 𝔞 i ≠ 0) (h𝔡0 : ∀ i, 𝔡 i ≠ ⊥) (h𝔡chain : ∀ ⦃i j : Fin n⦄, i ≤ j → 𝔡 i ∣ 𝔡 j)
    (hM : ∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i)
    (hcN : ∀ x, x ∈ cN ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i)
    (h𝔞'0 : ∀ i, 𝔞' i ≠ 0) (h𝔡'0 : ∀ i, 𝔡' i ≠ ⊥)
    (h𝔡'chain : ∀ ⦃i j : Fin n⦄, i ≤ j → 𝔡' i ∣ 𝔡' j)
    (hM' : ∀ x, x ∈ M ↔ ∀ i, b'.repr x i ∈ 𝔞' i)
    (hcN' : ∀ x, x ∈ cN ↔ ∀ i, b'.repr x i ∈ (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i)
    (i : Fin n) (v : HeightOneSpectrum R) :
    FractionalIdeal.count K v (𝔡 i : FractionalIdeal R⁰ K) =
      FractionalIdeal.count K v (𝔡' i : FractionalIdeal R⁰ K) := by
  let O := Localization.subalgebra.ofField K v.asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
  have : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot O
  have : IsFractionRing O K := Localization.subalgebra.isFractionRing_ofField K _ _
  obtain ⟨ub, d_O, hdO0, hdO_chain, hMO, hcNO, hspan_d⟩ :=
    exists_localSpan_eq_of_pseudoBasis_pair v M cN b 𝔞 𝔡 h𝔞0 h𝔡0 h𝔡chain hM hcN
  obtain ⟨ub', d'_O, hd'O0, hd'O_chain, hMO', hcNO', hspan_d'⟩ :=
    exists_localSpan_eq_of_pseudoBasis_pair v M cN b' 𝔞' 𝔡' h𝔞'0 h𝔡'0 h𝔡'chain hM' hcN'
  obtain ⟨u, hu⟩ := associated_of_span_eq_of_isDiscreteValuationRing ub ub' d_O d'_O
    hdO0 hd'O0 hdO_chain hd'O_chain (hMO.symm.trans hMO') (hcNO.symm.trans hcNO') i
  have hcnt₁ := v.count_eq_count_spanSingleton_of_span_atPrime_eq
    (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡0 i))
    ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hdO0 i)) (hspan_d i)
  have hcnt₂ := v.count_eq_count_spanSingleton_of_span_atPrime_eq
    (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡'0 i))
    ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hd'O0 i)) (hspan_d' i)
  rw [hcnt₁, hcnt₂, FractionalIdeal.count_spanSingleton_eq_neg_log_valuation,
    FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
  have hint : (v.valuation K).Integers O := v.integers_valuation_of_isLocalizationAtPrime O
  have hval : v.valuation K (algebraMap O K (d'_O i)) = v.valuation K (algebraMap O K (d_O i)) := by
    rw [← hu, map_mul, map_mul, hint.valuation_unit u, mul_one]
  rw [hval]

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
  have hle_c (I : FractionalIdeal R⁰ K) {d : R}
      (hd : ∀ x ∈ I, IsLocalization.IsInteger R (d • x)) (hdc : d ∣ c) : cI * I ≤ 1 := by
    rw [FractionalIdeal.spanSingleton_mul_le_iff]
    intro x hx
    obtain ⟨q, hq⟩ := hdc
    obtain ⟨r, hr⟩ := hd x hx
    refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨q * r, ?_⟩
    rw [map_mul, hr, Algebra.smul_def, hq, map_mul]; ring
  obtain ⟨𝔡, h𝔡, h𝔡0, h𝔡chain, hcN_b⟩ := clearedIdeal_of_antitone N hcK0 b 𝔞 𝔟 h𝔞0 h𝔟0
    hanti hN fun i ↦ hle_c _ (hc₁ i) ((dvd_mul_right _ _).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  obtain ⟨𝔡', h𝔡', h𝔡'0, h𝔡'chain, hcN_b'⟩ := clearedIdeal_of_antitone N hcK0 b' 𝔞' 𝔟' h𝔞'0
    h𝔟'0 hanti' hN' fun i ↦ hle_c _ (hc₂ i) ((dvd_mul_left _ _).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  have hd_eq (i : Fin n) : 𝔡 i = 𝔡' i := by
    apply FractionalIdeal.coeIdeal_injective' (P := K) le_rfl
    rw [FractionalIdeal.eq_iff_forall_count_eq
      (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡0 i))
      (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡'0 i))]
    exact count_clearedIdeal_eq_atPrime M (N.map (Algebra.lsmul R R V c)) b b' 𝔞 𝔞' 𝔡 𝔡'
      h𝔞0 h𝔡0 h𝔡chain hM hcN_b h𝔞'0 h𝔡'0 h𝔡'chain hM' hcN_b' i
  intro i
  have hci : cI * (𝔟 i * (𝔞 i)⁻¹) = cI * (𝔟' i * (𝔞' i)⁻¹) := by
    rw [← h𝔡 i, ← h𝔡' i, hd_eq i]
  have hcI0 : cI ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hcK0
  have hmul := congrArg (fun x ↦ cI⁻¹ * x) hci
  simpa only [inv_mul_cancel_left₀ hcI0] using hmul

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

omit [IsDedekindDomain R] [IsFractionRing R K] in
private noncomputable def basisFunEquiv {κ : Type*} [Fintype κ] (M : Submodule R V)
    (b : Basis κ K V) (𝔞 : κ → FractionalIdeal R⁰ K)
    (hM : ∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) :
    M ≃ₗ[R] ((i : κ) → (𝔞 i : Submodule R K)) :=
  { toFun := fun x i ↦ ⟨b.repr (x : V) i, (hM (x : V)).mp x.property i⟩
    invFun := fun f ↦ ⟨∑ i : κ, (f i : K) • b i, (hM _).mpr fun j ↦ by
      rw [b.repr_sum_self]; exact (f j).property⟩
    map_add' := fun x y ↦ funext fun i ↦ Subtype.ext (by simp)
    map_smul' := fun r x ↦ funext fun i ↦ Subtype.ext (by
      dsimp only [RingHom.id_apply]
      rw [SetLike.val_smul, Pi.smul_apply, SetLike.val_smul,
        ← algebraMap_smul K r (x : V), map_smul, Finsupp.smul_apply, algebraMap_smul])
    left_inv := fun x ↦ Subtype.ext (b.sum_repr (x : V))
    right_inv := fun f ↦ funext fun i ↦
      Subtype.ext (congrFun (b.repr_sum_self fun j ↦ (f j : K)) i) }

omit [IsDedekindDomain R] in
private noncomputable def fractionalQuotientIdealEquiv (𝔞 : FractionalIdeal R⁰ K) (𝔡 : Ideal R)
    (h𝔞0 : 𝔞 ≠ 0) (h𝔡0 : 𝔡 ≠ ⊥) :
    ((𝔞 : Submodule R K) ⧸
      ((𝔡 : FractionalIdeal R⁰ K) * 𝔞 : FractionalIdeal R⁰ K).coeToSubmodule.submoduleOf
        (𝔞 : Submodule R K)) ≃ₗ[R] (R ⧸ 𝔡) := by
  let e_quot := FractionalIdeal.quotientEquiv (R := R) (K := K) 𝔞
    ((𝔡 : FractionalIdeal R⁰ K) * 𝔞) 1 (𝔡 : FractionalIdeal R⁰ K)
    (by rw [one_mul, mul_comm])
    (calc (𝔡 : FractionalIdeal R⁰ K) * 𝔞 ≤ 1 * 𝔞 :=
        mul_le_mul_left FractionalIdeal.coeIdeal_le_one _
      _ = 𝔞 := one_mul _)
    FractionalIdeal.coeIdeal_le_one (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔡0) h𝔞0
  let e1 : R ≃ₗ[R] (1 : FractionalIdeal R⁰ K) := FractionalIdeal.linearEquivOne R⁰ K
  have hmap_d : Submodule.map (e1 : R →ₗ[R] (1 : FractionalIdeal R⁰ K)) 𝔡 =
      ((𝔡 : FractionalIdeal R⁰ K) : Submodule R K).submoduleOf (1 : FractionalIdeal R⁰ K) := by
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.submoduleOf,
      Submodule.mem_comap, Submodule.coe_subtype, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr, by rw [FractionalIdeal.coe_linearEquivOne_apply]⟩
    · rintro ⟨r, hr, hry⟩
      refine ⟨r, hr, Subtype.ext ?_⟩
      rw [FractionalIdeal.coe_linearEquivOne_apply, hry]
  exact e_quot.trans (Submodule.Quotient.equiv 𝔡 _ e1 hmap_d).symm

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
  let eM := basisFunEquiv M b 𝔞 hM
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
      have hfi : b.repr (eM.symm f : V) i = (f i : K) :=
        congrArg Subtype.val (congrFun (eM.apply_symm_apply f) i)
      rw [hfi]
      exact hf i
  let q_pi := Submodule.quotientPi L
  let q_prod : ((i : κ) → ((𝔞 i : Submodule R K) ⧸ L i)) ≃ₗ[R] ((i : κ) → (R ⧸ 𝔡 i)) :=
    LinearEquiv.piCongrRight fun i ↦ fractionalQuotientIdealEquiv (𝔞 i) (𝔡 i) (h𝔞0 i) (h𝔡0 i)
  let q_map : (M ⧸ N.submoduleOf M) ≃ₗ[R]
      (((i : κ) → (𝔞 i : Submodule R K)) ⧸ Submodule.pi Set.univ L) :=
    Submodule.Quotient.equiv (N.submoduleOf M) (Submodule.pi Set.univ L) eM hmapN
  exact ⟨q_map.trans (q_pi.trans q_prod)⟩

end Uniqueness

end Submodule
