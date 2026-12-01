/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.Localization.AsSubring
public import TauCeti.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.LinearAlgebra.Basis.ToMatrix
import TauCeti.LinearAlgebra.Matrix.InvariantFactor
import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Semilocal
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Local invariant factors over DVRs and height-one prime spans

This file collects the local ingredients used in the uniqueness and divisibility proofs for
simultaneous pseudo-bases over a Dedekind domain:

* Over a discrete valuation ring `O` with fraction field `K`, two `K`-bases whose `O`-spans agree,
  together with divisibility chains `d 0 ∣ ⋯ ∣ d (n - 1)` and `d' 0 ∣ ⋯ ∣ d' (n - 1)` generating
  the same sublattice, satisfy `Associated (d i) (d' i)` for every `i`
  (`Submodule.associated_of_span_eq_of_isDiscreteValuationRing`).
* Localizing a simultaneous pseudo-basis `(b, 𝔞, 𝔡)` at a height-one prime `v` produces a
  rescaled `K`-basis `ub` generating the `R_v`-span of `M` and local generators `d_O` generating
  the `R_v`-span of `N` (`Submodule.exists_localSpan_eq_of_pseudoBasis_pair`).

## Main results

* `Submodule.associated_of_span_eq_of_isDiscreteValuationRing`: uniqueness up to associates of
  invariant factors over a DVR.
* `Submodule.exists_localSpan_eq_of_pseudoBasis_pair`: local basis and divisibility-chain
  generators at a height-one prime for a simultaneous pseudo-basis pair.
-/

public section

open IsDedekindDomain Module Submodule
open scoped nonZeroDivisors

namespace Submodule

section DiscreteValuationRing

variable {O K V : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]

omit [IsDomain O] in
private theorem exists_matrix_mul_eq_one_of_span_eq {n : ℕ} (b b' : Basis (Fin n) K V)
    (hspan : Submodule.span O (Set.range b) = Submodule.span O (Set.range b')) :
    ∃ P P' : Matrix (Fin n) (Fin n) O,
      P.map (algebraMap O K) = b'.toMatrix b ∧
      P'.map (algebraMap O K) = b.toMatrix b' ∧ P * P' = 1 := by
  obtain ⟨P, hP⟩ := Module.Basis.exists_matrix_map_eq_toMatrix_of_mem_span (O := O) b b' fun j ↦
    hspan ▸ subset_span ⟨j, rfl⟩
  obtain ⟨P', hP'⟩ := Module.Basis.exists_matrix_map_eq_toMatrix_of_mem_span (O := O) b' b fun j ↦
    hspan.symm ▸ subset_span ⟨j, rfl⟩
  have hPP' : P * P' = 1 := Matrix.ext fun i j ↦ IsFractionRing.injective O K <| by
    have hmap : (P * P').map (algebraMap O K) =
        (1 : Matrix (Fin n) (Fin n) O).map (algebraMap O K) := by
      rw [Matrix.map_mul, hP, hP', b'.toMatrix_mul_toMatrix_flip b,
        Matrix.map_one (algebraMap O K) (map_zero _) (map_one _)]
    exact congrFun (congrFun hmap i) j
  exact ⟨P, P', hP, hP', hPP'⟩

private theorem associated_of_diagonal_mul_eq_dvr [IsDiscreteValuationRing O] {n : ℕ}
    (P Rmat Rmat' : Matrix (Fin n) (Fin n) O) (hPdet : IsUnit P.det) (hRR' : Rmat * Rmat' = 1)
    (d d' : Fin n → O) (hd0 : ∀ i, d i ≠ 0) (hd'0 : ∀ i, d' i ≠ 0)
    (hd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) (hd' : ∀ ⦃i j : Fin n⦄, i ≤ j → d' i ∣ d' j)
    (hdiag : Matrix.diagonal d' * Rmat = P * Matrix.diagonal d) :
    ∀ i, Associated (d i) (d' i) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  choose α v hv using fun i ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hd0 i) hϖ
  choose β v' hv' using fun i ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hd'0 i) hϖ
  have hv_assoc (i : Fin n) : Associated (ϖ ^ α i) (d i) := ⟨v i, by rw [hv i, mul_comm]⟩
  have hv'_assoc (i : Fin n) : Associated (ϖ ^ β i) (d' i) := ⟨v' i, by rw [hv' i, mul_comm]⟩
  have hα : Monotone α := fun i j hij ↦ (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp <|
    (hv_assoc i).dvd_iff_dvd_left.mpr ((hv_assoc j).dvd_iff_dvd_right.mpr (hd hij))
  have hβ : Monotone β := fun i j hij ↦ (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp <|
    (hv'_assoc i).dvd_iff_dvd_left.mpr ((hv'_assoc j).dvd_iff_dvd_right.mpr (hd' hij))
  let U : Matrix (Fin n) (Fin n) O := Matrix.diagonal fun i ↦ (v i : O)
  let U'inv : Matrix (Fin n) (Fin n) O := Matrix.diagonal fun i ↦ ((v' i)⁻¹ : Oˣ)
  have hL : IsUnit (U'inv * P * U).det := by
    have hU : IsUnit U.det := by
      rw [Matrix.det_diagonal, IsUnit.prod_iff]
      exact fun i _ ↦ (v i).isUnit
    have hU' : IsUnit U'inv.det := by
      rw [Matrix.det_diagonal, IsUnit.prod_iff]
      exact fun i _ ↦ (v' i)⁻¹.isUnit
    simpa [Matrix.det_mul] using (hU'.mul hPdet).mul hU
  have heq : (U'inv * P * U) * Matrix.diagonal (fun i ↦ ϖ ^ α i) * Rmat' =
      Matrix.diagonal (fun i ↦ ϖ ^ β i) := by
    have hmul : Matrix.diagonal d = U * Matrix.diagonal (fun i ↦ ϖ ^ α i) := by
      ext i j; by_cases hij : i = j <;> simp [U, hv, hij]
    have hmul' : U'inv * Matrix.diagonal d' = Matrix.diagonal (fun i ↦ ϖ ^ β i) := by
      ext i j; by_cases hij : i = j <;> simp [U'inv, hv', hij, ← mul_assoc]
    calc (U'inv * P * U) * Matrix.diagonal (fun i ↦ ϖ ^ α i) * Rmat'
        = U'inv * (P * Matrix.diagonal d) * Rmat' := by rw [hmul]; simp [Matrix.mul_assoc]
      _ = U'inv * (Matrix.diagonal d' * Rmat) * Rmat' := by rw [hdiag]
      _ = (U'inv * Matrix.diagonal d') * (Rmat * Rmat') := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ ϖ ^ β i) := by rw [hmul', hRR', Matrix.mul_one]
  have h1 : IsUnit (1 : Matrix (Fin n) (Fin n) O).det := by simp
  have heq' : (1 : Matrix (Fin n) (Fin n) O) * Matrix.diagonal (fun i ↦ ϖ ^ α i) * 1 =
      Matrix.diagonal (fun i ↦ ϖ ^ α i) := by simp
  have hpow := Matrix.eq_of_mul_mul_eq_diagonal_pow hϖ hα hβ h1 h1 hL
    (Matrix.isUnit_det_of_left_inverse hRR') heq' heq
  intro i
  rw [hv i, hv' i, ← hpow]
  refine ⟨v' i * (v i)⁻¹, ?_⟩
  calc (v i : O) * ϖ ^ α i * ((v' i * (v i)⁻¹ : Oˣ) : O)
      = (v' i : O) * (((v i : O) * ((v i)⁻¹ : Oˣ)) * ϖ ^ α i) := by rw [Units.val_mul]; ring
    _ = (v' i : O) * ϖ ^ α i := by rw [Units.mul_inv, one_mul]

/-- **Local uniqueness of invariant factors over a DVR.** If two `K`-bases `b` and `b'` generate
the same `O`-lattice, and scaling them by nonzero divisibility chains `d`, `d'` generates the same
sublattice, then `d i` and `d' i` are associated for every `i`. -/
theorem associated_of_span_eq_of_isDiscreteValuationRing [IsDiscreteValuationRing O]
    {n : ℕ} (b b' : Basis (Fin n) K V) (d d' : Fin n → O) (hd0 : ∀ i, d i ≠ 0)
    (hd'0 : ∀ i, d' i ≠ 0) (hd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j)
    (hd' : ∀ ⦃i j : Fin n⦄, i ≤ j → d' i ∣ d' j)
    (hM : Submodule.span O (Set.range b) = Submodule.span O (Set.range b'))
    (hN : Submodule.span O (Set.range fun i ↦ d i • b i) =
      Submodule.span O (Set.range fun i ↦ d' i • b' i)) :
    ∀ i, Associated (d i) (d' i) := by
  classical
  obtain ⟨P, _, hP, _, hPP'⟩ := exists_matrix_mul_eq_one_of_span_eq (O := O) b b' hM
  let bN := b.unitsSMul fun i ↦ Units.mk0 (algebraMap O K (d i))
    ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hd0 i))
  let bN' := b'.unitsSMul fun i ↦ Units.mk0 (algebraMap O K (d' i))
    ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hd'0 i))
  have hbN (i : Fin n) : bN i = d i • b i := by
    simp [bN, Basis.unitsSMul_apply, Units.smul_def, algebraMap_smul]
  have hbN' (i : Fin n) : bN' i = d' i • b' i := by
    simp [bN', Basis.unitsSMul_apply, Units.smul_def, algebraMap_smul]
  have hspanN : Submodule.span O (Set.range bN) = Submodule.span O (Set.range bN') := by
    simpa only [congrArg Set.range (funext hbN), congrArg Set.range (funext hbN')] using hN
  obtain ⟨Rmat, Rmat', hR, _, hRR'⟩ := exists_matrix_mul_eq_one_of_span_eq (O := O) bN bN' hspanN
  have hdiag : Matrix.diagonal d' * Rmat = P * Matrix.diagonal d := by
    ext i j
    apply IsFractionRing.injective O K
    have hmat : (Matrix.diagonal d' * Rmat).map (algebraMap O K) =
        (P * Matrix.diagonal d).map (algebraMap O K) := by
      rw [Matrix.map_mul, Matrix.map_mul, hP, hR, Matrix.diagonal_map (map_zero _),
        Matrix.diagonal_map (map_zero _)]
      have hdK : Matrix.diagonal (fun i ↦ algebraMap O K (d i)) = b.toMatrix bN := by
        rw [b.toMatrix_unitsSMul]; rfl
      have hd'K : Matrix.diagonal (fun i ↦ algebraMap O K (d' i)) = b'.toMatrix bN' := by
        rw [b'.toMatrix_unitsSMul]; rfl
      rw [hdK, hd'K, b'.toMatrix_mul_toMatrix bN', b'.toMatrix_mul_toMatrix b]
    exact congrFun (congrFun hmat i) j
  exact associated_of_diagonal_mul_eq_dvr P Rmat Rmat' (Matrix.isUnit_det_of_right_inverse hPP')
    hRR' d d' hd0 hd'0 hd hd' hdiag

end DiscreteValuationRing

section LocalPseudoBasis

variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

omit [IsScalarTower R K V] in
/-- Localizing a simultaneous pseudo-basis `(b, 𝔞, 𝔡)` at a height-one prime `v` produces a
rescaled `K`-basis `ub` generating the `R_v`-span of `M` and nonzero divisibility-chain
generators `d_O` in `R_v` generating the `R_v`-span of `N`. -/
theorem exists_localSpan_eq_of_pseudoBasis_pair {n : ℕ} (v : HeightOneSpectrum R)
    (M N : Submodule R V) (b : Basis (Fin n) K V) (𝔞 : Fin n → FractionalIdeal R⁰ K)
    (𝔡 : Fin n → Ideal R) (h𝔞0 : ∀ j, 𝔞 j ≠ 0) (h𝔡0 : ∀ j, 𝔡 j ≠ ⊥)
    (h𝔡chain : ∀ ⦃j k : Fin n⦄, j ≤ k → 𝔡 j ∣ 𝔡 k)
    (hM : ∀ x, x ∈ M ↔ ∀ j, b.repr x j ∈ 𝔞 j)
    (hN : ∀ x, x ∈ N ↔ ∀ j, b.repr x j ∈ (𝔡 j : FractionalIdeal R⁰ K) * 𝔞 j) :
    let O := Localization.subalgebra.ofField K v.asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
    ∃ (ub : Basis (Fin n) K V) (d_O : Fin n → O),
      (∀ j, d_O j ≠ 0) ∧
      (∀ ⦃j k : Fin n⦄, j ≤ k → d_O j ∣ d_O k) ∧
      Submodule.span O (M : Set V) = Submodule.span O (Set.range ub) ∧
      Submodule.span O (N : Set V) = Submodule.span O (Set.range fun j ↦ d_O j • ub j) ∧
      (∀ j, Submodule.span O ((𝔡 j : FractionalIdeal R⁰ K) : Set K) =
        Submodule.span O {algebraMap O K (d_O j)}) := by
  intro O
  have : IsFractionRing O K := Localization.subalgebra.isFractionRing_ofField K _ _
  choose a ha0 hspan_a using fun j ↦ v.exists_span_atPrime_eq_span_singleton (𝔞 j) (h𝔞0 j)
  choose d_O hdO0 hspan_d using fun j ↦
    v.exists_span_coeIdeal_atPrime_eq_span_singleton K (𝔡 j) (h𝔡0 j)
  let ub : Basis (Fin n) K V := b.unitsSMul fun j ↦ Units.mk0 (a j) (ha0 j)
  have hub (j : Fin n) : ub j = a j • b j := by
    simp [ub, Basis.unitsSMul_apply, Units.smul_def]
  have hM_O : Submodule.span O (M : Set V) = Submodule.span O (Set.range ub) := by
    simpa [← hub] using span_subalgebra_eq_span_range O M b 𝔞 hM a hspan_a
  have hN_O : Submodule.span O (N : Set V) = Submodule.span O (Set.range fun j ↦ d_O j • ub j) := by
    have hmul (j : Fin n) :
        Submodule.span O (((𝔡 j : FractionalIdeal R⁰ K) * 𝔞 j : FractionalIdeal R⁰ K) : Set K) =
          Submodule.span O {algebraMap O K (d_O j) * a j} :=
      FractionalIdeal.span_mul_eq_span_singleton O (𝔡 j : FractionalIdeal R⁰ K) (𝔞 j)
        (hspan_d j) (hspan_a j)
    have h := span_subalgebra_eq_span_range O N b
      (fun j ↦ (𝔡 j : FractionalIdeal R⁰ K) * 𝔞 j) hN
      (fun j ↦ algebraMap O K (d_O j) * a j) hmul
    have hrange : (Set.range fun j ↦ (algebraMap O K (d_O j) * a j) • b j) =
        Set.range fun j ↦ d_O j • ub j := by
      refine congrArg Set.range (funext fun j ↦ ?_)
      rw [hub, Subalgebra.smul_def, smul_smul]
      rfl
    exact hrange ▸ h
  have hd_chain : ∀ ⦃j k : Fin n⦄, j ≤ k → d_O j ∣ d_O k := fun j k hjk ↦
    v.dvd_of_span_coeIdeal_atPrime_eq_span_singleton (h𝔡chain hjk) (hspan_d j) (hspan_d k)
  exact ⟨ub, d_O, hdO0, hd_chain, hM_O, hN_O, hspan_d⟩

end LocalPseudoBasis

end Submodule
