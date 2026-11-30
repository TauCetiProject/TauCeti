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
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.LinearAlgebra.Matrix.InvariantFactor
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative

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
    have hleft : algebraMap O K ((Matrix.diagonal d' * Rmat) i j) =
        algebraMap O K (d' i) * bN'.toMatrix bN i j := by
      simp [← hR]
    have hright : algebraMap O K ((P * Matrix.diagonal d) i j) =
        b'.toMatrix b i j * algebraMap O K (d j) := by
      simp [← hP]
    rw [hleft, hright, Basis.toMatrix_apply, Basis.toMatrix_apply, ← b'.coord_apply i (b j)]
    have hsum : bN j = ∑ k : Fin n, bN'.repr (bN j) k • bN' k := (bN'.sum_repr (bN j)).symm
    have hcoord := congrArg (b'.coord i) hsum
    have hcoordL : b'.coord i (bN j) = algebraMap O K (d j) * b'.coord i (b j) := by
      rw [hbN, ← algebraMap_smul K (d j), map_smul, smul_eq_mul]
    have hcoordR : b'.coord i (∑ k : Fin n, bN'.repr (bN j) k • bN' k) =
        algebraMap O K (d' i) * bN'.repr (bN j) i := by
      have hterm (k : Fin n) :
          b'.coord i (bN'.repr (bN j) k • bN' k) =
            if k = i then algebraMap O K (d' i) * bN'.repr (bN j) i else 0 := by
        rw [hbN', ← algebraMap_smul K (d' k), map_smul, map_smul, Basis.coord_apply,
          b'.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
        split_ifs with h <;> simp [h, mul_comm]
      rw [map_sum]
      simp [hterm]
    rw [mul_comm ((b'.coord i) (b j)), ← hcoordL, hcoord, hcoordR]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  choose α v hv using fun i ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hd0 i) hϖ
  choose β v' hv' using fun i ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hd'0 i) hϖ
  have hα : Monotone α := fun i j hij ↦ by
    obtain ⟨q, hq⟩ := hd hij
    have h1 : (v j : O) * ϖ ^ α j = (v i : O) * ϖ ^ α i * q := by rw [← hv i, ← hv j, hq]
    have hdvd : ϖ ^ α i ∣ ϖ ^ α j := ⟨(((v j)⁻¹ * v i : Oˣ) : O) * q, by
      calc ϖ ^ α j = ((v j)⁻¹ : Oˣ) * ((v j : O) * ϖ ^ α j) := by
            rw [← mul_assoc]; simp
        _ = ((v j)⁻¹ : Oˣ) * ((v i : O) * ϖ ^ α i * q) := by rw [h1]
        _ = ϖ ^ α i * ((((v j)⁻¹ * v i : Oˣ) : O) * q) := by
            simp only [Units.val_mul]; ring⟩
    exact (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp hdvd
  have hβ : Monotone β := fun i j hij ↦ by
    obtain ⟨q, hq⟩ := hd' hij
    have h1 : (v' j : O) * ϖ ^ β j = (v' i : O) * ϖ ^ β i * q := by rw [← hv' i, ← hv' j, hq]
    have hdvd : ϖ ^ β i ∣ ϖ ^ β j := ⟨(((v' j)⁻¹ * v' i : Oˣ) : O) * q, by
      calc ϖ ^ β j = ((v' j)⁻¹ : Oˣ) * ((v' j : O) * ϖ ^ β j) := by
            rw [← mul_assoc]; simp
        _ = ((v' j)⁻¹ : Oˣ) * ((v' i : O) * ϖ ^ β i * q) := by rw [h1]
        _ = ϖ ^ β i * ((((v' j)⁻¹ * v' i : Oˣ) : O) * q) := by
            simp only [Units.val_mul]; ring⟩
    exact (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp hdvd
  let U : Matrix (Fin n) (Fin n) O := Matrix.diagonal fun i ↦ (v i : O)
  let U'inv : Matrix (Fin n) (Fin n) O := Matrix.diagonal fun i ↦ ((v' i)⁻¹ : Oˣ)
  have hL : IsUnit (U'inv * P * U).det := by
    have hPdet : IsUnit P.det := isUnit_iff_exists_inv.mpr ⟨P'.det, by
      rw [← Matrix.det_mul, hPP', Matrix.det_one]⟩
    have hU : IsUnit U.det := by
      rw [Matrix.det_diagonal, IsUnit.prod_iff]
      exact fun i _ ↦ (v i).isUnit
    have hU' : IsUnit U'inv.det := by
      rw [Matrix.det_diagonal, IsUnit.prod_iff]
      exact fun i _ ↦ (v' i)⁻¹.isUnit
    simpa [Matrix.det_mul] using (hU'.mul hPdet).mul hU
  have hRdet' : IsUnit Rmat'.det := isUnit_iff_exists_inv.mpr ⟨Rmat.det, by
    rw [mul_comm, ← Matrix.det_mul, hRR', Matrix.det_one]⟩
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
  classical
  refine ⟨fun hJI v ↦ FractionalIdeal.count_mono K v hJ hJI, fun hle ↦ ?_⟩
  let s : Finset (HeightOneSpectrum R) :=
    (FractionalIdeal.finite_factors J).toFinset ∪ (FractionalIdeal.finite_factors I).toFinset
  let fI : HeightOneSpectrum R → FractionalIdeal R⁰ K :=
    fun v ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ FractionalIdeal.count K v I
  let fJ : HeightOneSpectrum R → FractionalIdeal R⁰ K :=
    fun v ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ FractionalIdeal.count K v J
  have hIprod : ∏ v ∈ s, fI v = I := by
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI]
    refine (finprod_eq_finsetProd_of_mulSupport_subset fI fun v hv ↦ ?_).symm
    rw [Function.mem_mulSupport] at hv
    refine Finset.mem_union_right _
      ((FractionalIdeal.finite_factors I).mem_toFinset.mpr fun h0 ↦ ?_)
    have h0' : FractionalIdeal.count K v I = 0 := h0
    exact hv (by simp [fI, h0'])
  have hJprod : ∏ v ∈ s, fJ v = J := by
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hJ]
    refine (finprod_eq_finsetProd_of_mulSupport_subset fJ fun v hv ↦ ?_).symm
    rw [Function.mem_mulSupport] at hv
    refine Finset.mem_union_left _
      ((FractionalIdeal.finite_factors J).mem_toFinset.mpr fun h0 ↦ ?_)
    have h0' : FractionalIdeal.count K v J = 0 := h0
    exact hv (by simp [fJ, h0'])
  let D : FractionalIdeal R⁰ K :=
    ∏ v ∈ s, (v.asIdeal : FractionalIdeal R⁰ K) ^
      (FractionalIdeal.count K v J - FractionalIdeal.count K v I)
  have hD : D ≤ 1 := by
    refine Finset.prod_le_one fun v _ ↦ ?_
    have hnn : 0 ≤ FractionalIdeal.count K v J - FractionalIdeal.count K v I :=
      sub_nonneg.mpr (hle v)
    lift (FractionalIdeal.count K v J - FractionalIdeal.count K v I) to ℕ using hnn with n
    rw [zpow_natCast]
    exact pow_le_one' FractionalIdeal.coeIdeal_le_one n
  have hID : I * D = J := by
    rw [← hIprod, ← hJprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hv0 : (v.asIdeal : FractionalIdeal R⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot
    dsimp only [fI, fJ]
    rw [← zpow_add₀ hv0, add_sub_cancel]
  calc J = I * D := hID.symm
    _ ≤ I * 1 := mul_le_mul_right hD I
    _ = I := mul_one I

/-- Equality of nonzero fractional ideals is equivalent to equality of multiplicities at all
height-one primes. -/
theorem FractionalIdeal.eq_iff_forall_count_eq {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) :
    I = J ↔ ∀ v : HeightOneSpectrum R,
      FractionalIdeal.count K v I = FractionalIdeal.count K v J := by
  refine ⟨fun h v ↦ by rw [h], fun h ↦ le_antisymm ?_ ?_⟩
  · exact (FractionalIdeal.le_iff_forall_count_le hJ hI).mpr fun v ↦ (h v).ge
  · exact (FractionalIdeal.le_iff_forall_count_le hI hJ).mpr fun v ↦ (h v).le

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
  have hI_fg : (I : Submodule R K).FG := I.fg_of_isNoetherianRing le_rfl
  obtain ⟨s, hs⟩ := hI_fg
  have hspan_fg : (Submodule.span O (I : Set K)).FG := by
    refine ⟨s, ?_⟩
    have hsK : (s : Set K) ⊆ (I : Set K) := fun x hx ↦ by
      change x ∈ (I : Submodule R K)
      rw [← hs]
      exact subset_span hx
    apply le_antisymm
    · exact span_le.mpr fun x hx ↦ subset_span (hsK hx)
    · have hI_le : (I : Set K) ⊆ (Submodule.span O (s : Set K) : Set K) := by
        intro x hx
        have hxs : x ∈ Submodule.span R (s : Set K) := by
          change x ∈ (I : Submodule R K) at hx
          rwa [← hs] at hx
        exact Submodule.span_le_restrictScalars R O (s : Set K) hxs
      exact span_le.mpr hI_le
  let J : FractionalIdeal O⁰ K := ⟨Submodule.span O (I : Set K),
    FractionalIdeal.isFractional_of_fg hspan_fg⟩
  obtain ⟨c, H, _, hJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul J
  let h : O := Submodule.IsPrincipal.generator H
  have hH : H = Ideal.span {h} := (Submodule.IsPrincipal.span_singleton_generator H).symm
  have hJ_eq : J = FractionalIdeal.spanSingleton O⁰
      ((algebraMap O K c)⁻¹ * algebraMap O K h) := by
    rw [hJ, hH, FractionalIdeal.coeIdeal_span_singleton, ← map_mul]
  have hJ0 : J ≠ 0 := by
    intro h0
    apply hI
    ext x
    constructor
    · intro hx
      have hx' : x ∈ (J : Submodule O K) := subset_span hx
      rw [h0, FractionalIdeal.coeToSubmodule_zero, Submodule.mem_bot] at hx'
      simp [hx']
    · intro hx
      change x ∈ ((0 : FractionalIdeal R⁰ K) : Submodule R K) at hx
      rw [FractionalIdeal.coeToSubmodule_zero, Submodule.mem_bot] at hx
      rw [hx]
      exact I.zero_mem
  have ha0 : (algebraMap O K c)⁻¹ * algebraMap O K h ≠ 0 := by
    intro h0
    apply hJ0
    rw [hJ_eq, h0, map_zero]
  refine ⟨(algebraMap O K c)⁻¹ * algebraMap O K h, ha0, ?_⟩
  have hcoe : Submodule.span O (I : Set K) = (J : Submodule O K) := rfl
  rw [hcoe, hJ_eq, FractionalIdeal.coeToSubmodule_spanSingleton]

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
  apply le_antisymm
  · refine span_le.mpr fun x hx ↦ ?_
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hx
    have hmem : algebraMap R O r ∈ Ideal.span {d} := hH ▸ Ideal.mem_map_of_mem _ hr
    obtain ⟨o, ho⟩ := Ideal.mem_span_singleton.mp hmem
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨o, ?_⟩
    rw [Algebra.smul_def, mul_comm, ← map_mul, ← ho, IsScalarTower.algebraMap_apply R O K]
  · refine span_le.mpr ?_
    rintro _ rfl
    have hdH : d ∈ H := hH ▸ Ideal.mem_span_singleton_self d
    change algebraMap O K d ∈ Submodule.span O ((I : FractionalIdeal R⁰ K) : Set K)
    have hle : H ≤ Submodule.comap (Algebra.linearMap O K)
        (Submodule.span O ((I : FractionalIdeal R⁰ K) : Set K)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      exact subset_span ((FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨r, hr, rfl⟩)
    exact hle hdH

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

omit [IsDedekindDomain R] [IsFractionRing R K] in
/-- The `A`-span of a product of fractional ideals generated over `A` by `x` and `y` is
generated over `A` by `x * y`. -/
theorem FractionalIdeal.span_mul_eq_span_singleton (A : Subalgebra R K) (I J : FractionalIdeal R⁰ K)
    {x y : K} (hI : Submodule.span A (I : Set K) = Submodule.span A {x})
    (hJ : Submodule.span A (J : Set K) = Submodule.span A {y}) :
    Submodule.span A ((I * J : FractionalIdeal R⁰ K) : Set K) = Submodule.span A {x * y} := by
  apply le_antisymm
  · refine span_le.mpr fun z hz ↦ ?_
    change z ∈ ((I * J : FractionalIdeal R⁰ K) : Submodule R K) at hz
    rw [FractionalIdeal.coeToSubmodule_mul] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) (fun _ _ ↦ add_mem)
    obtain ⟨o₁, ho₁⟩ := Submodule.mem_span_singleton.mp (hI ▸ subset_span ha)
    obtain ⟨o₂, ho₂⟩ := Submodule.mem_span_singleton.mp (hJ ▸ subset_span hb)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨o₁ * o₂, ?_⟩
    rw [← ho₁, ← ho₂, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  · refine span_le.mpr ?_
    rintro _ rfl
    have hx : x ∈ Submodule.span A (I : Set K) := hI.symm ▸ subset_span (Set.mem_singleton x)
    have hy : y ∈ Submodule.span A (J : Set K) := hJ.symm ▸ subset_span (Set.mem_singleton y)
    let L₁ : Submodule A K :=
      { carrier := {t : K | t * y ∈ Submodule.span A ((I * J : FractionalIdeal R⁰ K) : Set K)}
        add_mem' := fun a b ↦ by simpa [add_mul] using add_mem a b
        zero_mem' := by simp
        smul_mem' := fun o t ht ↦ by
          change (o • t) * y ∈ Submodule.span A ((I * J : FractionalIdeal R⁰ K) : Set K)
          rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
          exact Submodule.smul_mem _ o ht }
    change x ∈ L₁
    refine (Submodule.span_le (p := L₁)).mpr (fun a ha ↦ ?_) hx
    let L₂ : Submodule A K :=
      { carrier := {u : K | a * u ∈ Submodule.span A ((I * J : FractionalIdeal R⁰ K) : Set K)}
        add_mem' := fun u v ↦ by simpa [mul_add] using add_mem u v
        zero_mem' := by simp
        smul_mem' := fun o u hu ↦ by
          change a * (o • u) ∈ Submodule.span A ((I * J : FractionalIdeal R⁰ K) : Set K)
          rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
          exact Submodule.smul_mem _ o hu }
    change y ∈ L₂
    refine (Submodule.span_le (p := L₂)).mpr (fun b hb ↦ ?_) hy
    exact subset_span (FractionalIdeal.mul_mem_mul ha hb)

end FractionalIdealHelpers
