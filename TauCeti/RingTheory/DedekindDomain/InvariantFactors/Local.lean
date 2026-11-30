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
import Mathlib.RingTheory.FractionalIdeal.Extended
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.LinearAlgebra.Matrix.InvariantFactor
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Local invariant factors over DVRs and height-one prime spans

This file collects the local ingredients used in the uniqueness and divisibility proofs for
simultaneous pseudo-bases over a Dedekind domain:

* Over a discrete valuation ring `O` with fraction field `K`, two `K`-bases whose `O`-spans agree,
  together with divisibility chains `d 0 ∣ ⋯ ∣ d (n - 1)` and `d' 0 ∣ ⋯ ∣ d' (n - 1)` generating
  the same sublattice, satisfy `Associated (d i) (d' i)` for every `i`
  (`Submodule.associated_of_span_eq_of_isDiscreteValuationRing`).
* Inclusion and equality of nonzero fractional ideals, and divisibility of nonzero integral ideals
  in a Dedekind domain, are characterized pointwise by `FractionalIdeal.count` at all height-one
  primes.
* Localizing a nonzero fractional or integral ideal at `O = R_v ⊆ K` makes it a principal
  `O`-submodule whose generator recovers the multiplicity `FractionalIdeal.count K v`.
-/

public section

open IsDedekindDomain Module Submodule
open scoped nonZeroDivisors

namespace Submodule

section DiscreteValuationRing

variable {O K V : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]

omit [IsDomain O] [IsFractionRing O K] in
/-- If every vector of `b` lies in the `O`-span of `b'`, then the change-of-basis matrix
`b'.toMatrix b` has entries in `O`. -/
private theorem exists_matrix_map_eq_toMatrix {n : ℕ} (b b' : Basis (Fin n) K V)
    (h : ∀ j, b j ∈ Submodule.span O (Set.range b')) :
    ∃ P : Matrix (Fin n) (Fin n) O, P.map (algebraMap O K) = b'.toMatrix b := by
  have hcol (j : Fin n) : ∃ col : Fin n → O, ∀ i, algebraMap O K (col i) = b'.toMatrix b i j := by
    obtain ⟨col, hcol⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp (h j)
    refine ⟨col, fun i ↦ ?_⟩
    have hsum : b j = ∑ k : Fin n, algebraMap O K (col k) • b' k := by
      rw [← hcol]
      exact Finset.sum_congr rfl fun k _ ↦ (algebraMap_smul K (col k) (b' k)).symm
    rw [Basis.toMatrix_apply, ← b'.coord_apply, hsum, map_sum]
    have hterm (k : Fin n) :
        b'.coord i (algebraMap O K (col k) • b' k) =
          if k = i then algebraMap O K (col i) else 0 := by
      rw [map_smul, Basis.coord_apply, b'.repr_self, Finsupp.single_apply, smul_eq_mul]
      split_ifs with hk <;> simp [hk]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  choose P hP using hcol
  exact ⟨Matrix.of fun i j ↦ P j i, Matrix.ext fun i j ↦ hP j i⟩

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
  obtain ⟨P, hP⟩ := exists_matrix_map_eq_toMatrix (O := O) b b' fun j ↦
    hM ▸ subset_span ⟨j, rfl⟩
  obtain ⟨P', hP'⟩ := exists_matrix_map_eq_toMatrix (O := O) b' b fun j ↦
    hM.symm ▸ subset_span ⟨j, rfl⟩
  have hPP' : P * P' = 1 := Matrix.ext fun i j ↦ IsFractionRing.injective O K <| by
    have hmap : (P * P').map (algebraMap O K) =
        (1 : Matrix (Fin n) (Fin n) O).map (algebraMap O K) := by
      rw [Matrix.map_mul, hP, hP', b'.toMatrix_mul_toMatrix_flip b,
        Matrix.map_one (algebraMap O K) (map_zero _) (map_one _)]
    exact congrFun (congrFun hmap i) j
  let u : Fin n → Kˣ := fun i ↦ Units.mk0 (algebraMap O K (d i))
    ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hd0 i))
  let u' : Fin n → Kˣ := fun i ↦ Units.mk0 (algebraMap O K (d' i))
    ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hd'0 i))
  let bN := b.unitsSMul u
  let bN' := b'.unitsSMul u'
  have hbN (i : Fin n) : bN i = d i • b i := by
    dsimp only [bN, u]
    rw [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, algebraMap_smul]
  have hbN' (i : Fin n) : bN' i = d' i • b' i := by
    dsimp only [bN', u']
    rw [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, algebraMap_smul]
  obtain ⟨Rmat, hR⟩ := exists_matrix_map_eq_toMatrix (O := O) bN bN' fun j ↦ by
    rw [hbN, show Set.range bN' = Set.range fun i ↦ d' i • b' i from
      congrArg Set.range (funext hbN')]
    exact hN ▸ subset_span ⟨j, rfl⟩
  obtain ⟨Rmat', hR'⟩ := exists_matrix_map_eq_toMatrix (O := O) bN' bN fun j ↦ by
    rw [hbN', show Set.range bN = Set.range fun i ↦ d i • b i from congrArg Set.range (funext hbN)]
    exact hN.symm ▸ subset_span ⟨j, rfl⟩
  have hRR' : Rmat * Rmat' = 1 := Matrix.ext fun i j ↦ IsFractionRing.injective O K <| by
    have hmap : (Rmat * Rmat').map (algebraMap O K) =
        (1 : Matrix (Fin n) (Fin n) O).map (algebraMap O K) := by
      rw [Matrix.map_mul, hR, hR', bN'.toMatrix_mul_toMatrix_flip bN,
        Matrix.map_one (algebraMap O K) (map_zero _) (map_one _)]
    exact congrFun (congrFun hmap i) j
  have hdiag : Matrix.diagonal d' * Rmat = P * Matrix.diagonal d := by
    ext i j
    apply IsFractionRing.injective O K
    have hmat :
        (Matrix.diagonal d' * Rmat).map (algebraMap O K) =
          (P * Matrix.diagonal d).map (algebraMap O K) := by
      rw [Matrix.map_mul, Matrix.map_mul, hP, hR, Matrix.diagonal_map (map_zero _),
        Matrix.diagonal_map (map_zero _)]
      have hdK : Matrix.diagonal (fun i ↦ algebraMap O K (d i)) = b.toMatrix bN := by
        rw [b.toMatrix_unitsSMul]
        rfl
      have hd'K : Matrix.diagonal (fun i ↦ algebraMap O K (d' i)) = b'.toMatrix bN' := by
        rw [b'.toMatrix_unitsSMul]
        rfl
      rw [hdK, hd'K, b'.toMatrix_mul_toMatrix bN', b'.toMatrix_mul_toMatrix b]
    exact congrFun (congrFun hmat i) j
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
    have hPdet : IsUnit P.det := Matrix.isUnit_det_of_right_inverse hPP'
    have hU : IsUnit U.det := by
      rw [Matrix.det_diagonal, IsUnit.prod_iff]
      exact fun i _ ↦ (v i).isUnit
    have hU' : IsUnit U'inv.det := by
      rw [Matrix.det_diagonal, IsUnit.prod_iff]
      exact fun i _ ↦ (v' i)⁻¹.isUnit
    simpa [Matrix.det_mul] using (hU'.mul hPdet).mul hU
  have hRdet' : IsUnit Rmat'.det := Matrix.isUnit_det_of_left_inverse hRR'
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
  have heq' : (1 : Matrix (Fin n) (Fin n) O) * Matrix.diagonal (fun i ↦ ϖ ^ α i) * 1 =
      Matrix.diagonal (fun i ↦ ϖ ^ α i) := by simp
  have hpow := Matrix.eq_of_mul_mul_eq_diagonal_pow hϖ hα hβ (by simp) (by simp) hL hRdet' heq' heq
  intro i
  rw [hv i, hv' i, ← hpow]
  refine ⟨v' i * (v i)⁻¹, ?_⟩
  calc (v i : O) * ϖ ^ α i * ((v' i * (v i)⁻¹ : Oˣ) : O)
      = (v' i : O) * (((v i : O) * ((v i)⁻¹ : Oˣ)) * ϖ ^ α i) := by rw [Units.val_mul]; ring
    _ = (v' i : O) * ϖ ^ α i := by rw [Units.mul_inv, one_mul]

end DiscreteValuationRing

end Submodule

section FractionalIdealHelpers

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Inclusion of nonzero fractional ideals is equivalent to pointwise comparison of multiplicities
at all height-one primes. -/
theorem FractionalIdeal.le_iff_forall_count_le {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) :
    J ≤ I ↔ ∀ v : HeightOneSpectrum R,
      FractionalIdeal.count K v I ≤ FractionalIdeal.count K v J := by
  refine ⟨fun hJI v ↦ FractionalIdeal.count_mono K v hJ hJI, fun hle ↦ ?_⟩
  have hJI1 : J / I ≤ 1 := by
    intro x hx
    refine (FractionalIdeal.mem_one_iff R⁰).mpr
      (HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun v ↦ ?_)
    have hnn : 0 ≤ FractionalIdeal.count K v (J / I) := by
      rw [FractionalIdeal.count_div K v hJ hI]
      exact sub_nonneg.mpr (hle v)
    exact FractionalIdeal.valuation_le_one_of_mem_of_count_nonneg (J / I) v hnn hx
  calc J = (J / I) * I := (div_mul_cancel₀ J hI).symm
    _ ≤ 1 * I := mul_le_mul_left hJI1 I
    _ = I := one_mul I

/-- Equality of nonzero fractional ideals is equivalent to equality of multiplicities at all
height-one primes. -/
theorem FractionalIdeal.eq_iff_forall_count_eq {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) :
    I = J ↔ ∀ v : HeightOneSpectrum R,
      FractionalIdeal.count K v I = FractionalIdeal.count K v J :=
  ⟨fun h v ↦ by rw [h], fun h ↦
    Units.ext_iff.mp
      (FractionalIdeal.units_ext_count (I := (Ne.isUnit hI).unit) (J := (Ne.isUnit hJ).unit) h)⟩

/-- Divisibility of nonzero integral ideals in a Dedekind domain is equivalent to pointwise
inequality of multiplicities at all height-one primes. -/
theorem Ideal.dvd_iff_forall_count_le (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I ∣ J ↔ ∀ v : HeightOneSpectrum R,
      FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) ≤
        FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) := by
  rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal K]
  exact FractionalIdeal.le_iff_forall_count_le
    (FractionalIdeal.coeIdeal_ne_zero.mpr hI) (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)

/-- At any height-one prime `v`, the localization `O = R_v ⊆ K` spans a nonzero fractional ideal
of `R` to a nonzero principal `O`-submodule `O • a`. -/
theorem IsDedekindDomain.HeightOneSpectrum.exists_span_atPrime_eq_span_singleton
    (v : HeightOneSpectrum R) (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    let O := Localization.subalgebra.ofField K v.asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
    ∃ a : K, a ≠ 0 ∧ Submodule.span O (I : Set K) = Submodule.span O {a} := by
  intro O
  have : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot O
  have : IsFractionRing O K := Localization.subalgebra.isFractionRing_ofField K _ _
  let hf : R⁰ ≤ O⁰.comap (algebraMap R O) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective R O)
  let J : FractionalIdeal O⁰ K := FractionalIdeal.extended K hf I
  have hmap : IsLocalization.map (S := K) K (algebraMap R O) hf = RingHom.id K :=
    IsLocalization.ringHom_ext R⁰ (by ext r; simp)
  have hJcoe : (J : Submodule O K) = Submodule.span O (I : Set K) := by
    dsimp only [J]
    rw [FractionalIdeal.coeToSubmodule_extended_eq_span, hmap]
    simp
  have hJ0 : J ≠ 0 :=
    FractionalIdeal.extended_ne_zero K hf (FaithfulSMul.algebraMap_injective R O) hI
      zero_notMem_nonZeroDivisors
  let a : K := Submodule.IsPrincipal.generator (J : Submodule O K)
  have hJa : (J : Submodule O K) = Submodule.span O {a} :=
    (Submodule.IsPrincipal.span_singleton_generator (J : Submodule O K)).symm
  have ha0 : a ≠ 0 := fun ha ↦ hJ0 <| FractionalIdeal.coeToSubmodule_injective <|
    hJa.trans (by rw [ha]; simp)
  exact ⟨a, ha0, hJcoe.symm.trans hJa⟩

/-- For an integral ideal `I : Ideal R` (`I ≠ ⊥`), its `O`-span in `K` at `O = R_v ⊆ K` is
generated by an element of `O`. -/
theorem IsDedekindDomain.HeightOneSpectrum.exists_span_coeIdeal_atPrime_eq_span_singleton
    (v : HeightOneSpectrum R) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I : Ideal R) (hI : I ≠ ⊥) :
    let O := Localization.subalgebra.ofField K v.asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
    ∃ d : O, d ≠ 0 ∧
      Submodule.span O ((I : FractionalIdeal R⁰ K) : Set K) =
        Submodule.span O {algebraMap O K d} := by
  intro O
  have : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot O
  have : IsFractionRing O K := Localization.subalgebra.isFractionRing_ofField K _ _
  let H : Ideal O := I.map (algebraMap R O)
  let d : O := Submodule.IsPrincipal.generator H
  have hH : H = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator H).symm
  have hd0 : d ≠ 0 := by
    intro h0
    apply hI
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hmem : algebraMap R O r ∈ H := Ideal.mem_map_of_mem _ hr
    rw [hH, h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    exact (hr0 ((IsLocalization.to_map_eq_zero_iff O
      (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)).mp hmem)).elim
  refine ⟨d, hd0, ?_⟩
  have hmap : IsLocalization.map (S := K) K (algebraMap R O)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective R O)) = RingHom.id K :=
    IsLocalization.ringHom_ext R⁰ (by ext r; simp)
  have hext : FractionalIdeal.extendedHom K O (I : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton O⁰ (algebraMap O K d) := by
    rw [FractionalIdeal.extendedHom_coeIdeal_eq_map]
    change (H : FractionalIdeal O⁰ K) = _
    rw [hH, FractionalIdeal.coeIdeal_span_singleton]
  have hcoe := congrArg (FractionalIdeal.coeToSubmodule (R := O) (P := K)) hext
  rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.coeToSubmodule_extended_eq_span, hmap,
    FractionalIdeal.coeToSubmodule_spanSingleton] at hcoe
  simpa using hcoe

/-- If `span O (I : Set K) = span O {a}` at `O = R_v ⊆ K`, then `count K v I` equals
`count K v (spanSingleton R⁰ a)`. -/
theorem IsDedekindDomain.HeightOneSpectrum.count_eq_count_spanSingleton_of_span_atPrime_eq
    (v : HeightOneSpectrum R) {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {a : K} (ha : a ≠ 0)
    (hspan : Submodule.span
      (Localization.subalgebra.ofField K v.asIdeal.primeCompl
        (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal))
      (I : Set K) =
      Submodule.span
        (Localization.subalgebra.ofField K v.asIdeal.primeCompl
          (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal))
        {a}) :
    FractionalIdeal.count K v I =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ a) := by
  let O := Localization.subalgebra.ofField K v.asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
  have hint : (v.valuation K).Integers O :=
    v.integers_valuation_of_isLocalizationAtPrime O
  let L : Submodule O K :=
    { carrier := {z : K | v.valuation K z ≤ WithZero.exp (-FractionalIdeal.count K v I)}
      add_mem' := fun hx hy ↦ (v.valuation K |>.map_add _ _).trans (max_le hx hy)
      zero_mem' := by simp
      smul_mem' := fun o z hz ↦ by
        change v.valuation K (algebraMap O K o * z) ≤ _
        rw [map_mul]
        exact (mul_le_mul' (hint.map_le_one o) hz).trans (by simp) }
  have haL : a ∈ L := by
    have ha_span : a ∈ Submodule.span O (I : Set K) := hspan ▸ subset_span (Set.mem_singleton a)
    refine (Submodule.span_le.mpr fun x hx ↦ ?_) ha_span
    exact FractionalIdeal.valuation_le_exp_neg_count_of_mem v hx
  have hle₁ : FractionalIdeal.count K v I ≤
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ a) := by
    rw [FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
    have ha_val : v.valuation K a ≠ 0 := (Valuation.ne_zero_iff (v.valuation K)).mpr ha
    have hlog' := (WithZero.log_le_log ha_val WithZero.exp_ne_zero).mpr haL
    rw [WithZero.log_exp] at hlog'
    omega
  obtain ⟨y, hy, x, hx, r, hr, hrv⟩ :=
    FractionalIdeal.exists_mem_inv_exists_mem_mul_notMem (Ne.isUnit hI).unit v.isPrime.ne_top
  have hx_span : x ∈ Submodule.span O {a} := hspan ▸ subset_span hx
  obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.mp hx_span
  have hx_val : v.valuation K x ≤ v.valuation K a := by
    rw [← ho, Algebra.smul_def, map_mul]
    exact mul_le_of_le_one_left' (hint.map_le_one o)
  have hy_val : v.valuation K y ≤ WithZero.exp (FractionalIdeal.count K v I) := by
    have hy' : y ∈ I⁻¹ := by simpa using hy
    have hval := FractionalIdeal.valuation_le_exp_neg_count_of_mem v hy'
    rwa [FractionalIdeal.count_inv, neg_neg] at hval
  have hr_val : v.valuation K (algebraMap R K r) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hrv]
  have hmul_val : 1 ≤ WithZero.exp (FractionalIdeal.count K v I) * v.valuation K a := by
    calc (1 : WithZero (Multiplicative ℤ)) = v.valuation K (algebraMap R K r) := hr_val.symm
      _ = v.valuation K y * v.valuation K x := by rw [hr, map_mul]
      _ ≤ WithZero.exp (FractionalIdeal.count K v I) * v.valuation K a :=
          mul_le_mul' hy_val hx_val
  have ha_ge : WithZero.exp (-FractionalIdeal.count K v I) ≤ v.valuation K a := by
    calc WithZero.exp (-FractionalIdeal.count K v I)
        = WithZero.exp (-FractionalIdeal.count K v I) * 1 := (mul_one _).symm
      _ ≤ WithZero.exp (-FractionalIdeal.count K v I) *
          (WithZero.exp (FractionalIdeal.count K v I) * v.valuation K a) :=
        mul_le_mul_of_nonneg_left hmul_val bot_le
      _ = v.valuation K a := by
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
  have hle₂ : FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ a) ≤
      FractionalIdeal.count K v I := by
    rw [FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
    have hlog := (WithZero.log_le_log WithZero.exp_ne_zero
      ((Valuation.ne_zero_iff (v.valuation K)).mpr ha)).mpr ha_ge
    rw [WithZero.log_exp] at hlog
    omega
  exact le_antisymm hle₁ hle₂

open scoped Pointwise in
omit [IsDedekindDomain R] [IsFractionRing R K] in
/-- The `A`-span of a product of fractional ideals generated over `A` by `x` and `y` is
generated over `A` by `x * y`. -/
theorem FractionalIdeal.span_mul_eq_span_singleton (A : Subalgebra R K) (I J : FractionalIdeal R⁰ K)
    {x y : K} (hI : Submodule.span A (I : Set K) = Submodule.span A {x})
    (hJ : Submodule.span A (J : Set K) = Submodule.span A {y}) :
    Submodule.span A ((I * J : FractionalIdeal R⁰ K) : Set K) = Submodule.span A {x * y} := by
  change Submodule.span A (((I * J : FractionalIdeal R⁰ K) : Submodule R K) : Set K) = _
  rw [FractionalIdeal.coeToSubmodule_mul, Submodule.mul_eq_span_mul_set,
    Submodule.span_span_of_tower R]
  change Submodule.span A ((I : Set K) * (J : Set K)) = _
  rw [← Submodule.span_mul_span, hI, hJ, Submodule.span_mul_span, Set.singleton_mul_singleton]

omit [IsDedekindDomain R] in
/-- Multiplication by a nonzero element `a : K` tests membership in `(a) * I` via membership in
`I`. -/
theorem FractionalIdeal.mul_mem_spanSingleton_mul_iff {a : K} (ha : a ≠ 0)
    (I : FractionalIdeal R⁰ K) (z : K) :
    a * z ∈ FractionalIdeal.spanSingleton R⁰ a * I ↔ z ∈ I := by
  rw [FractionalIdeal.mem_singleton_mul]
  exact ⟨fun ⟨y, hy, hyz⟩ ↦ mul_left_cancel₀ ha hyz ▸ hy, fun hz ↦ ⟨z, hz, rfl⟩⟩

omit [IsDedekindDomain R] [IsFractionRing R K] in
/-- Membership in the `c`-scaled image `N.map (Algebra.lsmul R R V c)` is equivalent to
membership of `(algebraMap R K c)⁻¹ • x` in `N`. -/
theorem Submodule.mem_map_lsmul_iff {V : Type*} [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] {c : R} (hc : algebraMap R K c ≠ 0) (N : Submodule R V) (x : V) :
    x ∈ N.map (Algebra.lsmul R R V c) ↔ (algebraMap R K c)⁻¹ • x ∈ N := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have heq : (algebraMap R K c)⁻¹ • (Algebra.lsmul R R V c y) = y := by
      change (algebraMap R K c)⁻¹ • (c • y) = y
      rw [← algebraMap_smul K c, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [heq]
    exact hy
  · intro hx
    refine ⟨(algebraMap R K c)⁻¹ • x, hx, ?_⟩
    change c • ((algebraMap R K c)⁻¹ • x) = x
    rw [← algebraMap_smul K c, smul_smul, mul_inv_cancel₀ hc, one_smul]

omit [IsDedekindDomain R] in
/-- Coordinate membership in a scaled lattice `N.map (Algebra.lsmul R R V c)` scales the
fractional-ideal coefficient bounds by `(algebraMap R K c)`. -/
theorem Submodule.mem_map_lsmul_iff_forall_repr_mem {ι V : Type*} [AddCommGroup V] [Module R V]
    [Module K V] [IsScalarTower R K V] {c : R} (hc : algebraMap R K c ≠ 0) (N : Submodule R V)
    (b : Basis ι K V) (𝔟 : ι → FractionalIdeal R⁰ K)
    (hN : ∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ 𝔟 i) (x : V) :
    x ∈ N.map (Algebra.lsmul R R V c) ↔
      ∀ i, b.repr x i ∈ FractionalIdeal.spanSingleton R⁰ (algebraMap R K c) * 𝔟 i := by
  rw [Submodule.mem_map_lsmul_iff (K := K) hc, hN]
  refine forall_congr' fun i ↦ ?_
  have hrep : b.repr ((algebraMap R K c)⁻¹ • x) i = (algebraMap R K c)⁻¹ * b.repr x i := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  let u : Kˣ := Units.mk0 (algebraMap R K c) hc
  have hcancel : FractionalIdeal.spanSingleton R⁰ (algebraMap R K c)⁻¹ *
      (FractionalIdeal.spanSingleton R⁰ (algebraMap R K c) * 𝔟 i) = 𝔟 i := by
    simpa [u] using FractionalIdeal.spanSingleton_inv_mul_cancel_left u (𝔟 i)
  have heq := FractionalIdeal.mul_mem_spanSingleton_mul_iff (K := K) (inv_ne_zero hc)
    (FractionalIdeal.spanSingleton R⁰ (algebraMap R K c) * 𝔟 i) (b.repr x i)
  rw [hcancel] at heq
  rw [hrep]
  exact heq

end FractionalIdealHelpers
