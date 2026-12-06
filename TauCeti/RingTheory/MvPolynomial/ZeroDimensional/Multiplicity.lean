/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# The multiplicity of a point of a polynomial ideal

Let `K` be a field, `I` an ideal of `MvPolynomial σ K` and `a : σ → K`. The multiplicity of `a`
as a solution of `I`, `MvPolynomial.pointMultiplicity I a`, is the dimension over `K` of the
localization of `MvPolynomial σ K` at the maximal ideal `vanishingIdeal K {a}` of polynomials
vanishing at `a`, divided by the extension of `I`. This is the multiplicity `μ(a)` of Cox,
*Stickelberger and the Eigenvalue Theorem* (arXiv:2007.12573), p. 1, which enters Stickelberger's
formula for the characteristic polynomial of a multiplication map on `MvPolynomial σ K ⧸ I`.

Localization is exact, so this quotient is the local ring of `A = MvPolynomial σ K ⧸ I` at the
maximal ideal of `a` (compare Sturmfels, *Solving Systems of Polynomial Equations*,
Proposition 2.5, p. 16).

## Main results

* `MvPolynomial.pointMultiplicity_eq_finrank_localization`: for a prime `P` of `A` whose
  preimage in `MvPolynomial σ K` is the ideal of `a`, the multiplicity of `a` is the dimension
  of the localization of `A` at `P`.
* `MvPolynomial.pointMultiplicity_eq_zero_of_notMem`: the multiplicity of a point outside
  `zeroLocus K I` is `0`.
* `MvPolynomial.pointMultiplicity_pos_iff`: when `A` is finite-dimensional, the multiplicity of
  `a` is positive exactly when `a ∈ zeroLocus K I`.
* `MvPolynomial.finsum_mem_pointMultiplicity_eq_finrank`: when `K` is algebraically closed and
  `A` is finite-dimensional, the multiplicities of the points of `I` add up to the dimension of
  `A`.
  This is the count of points with multiplicity (Sturmfels, Proposition 2.1, p. 13), and the
  degree comparison in Cox's proof of Stickelberger's formula.
-/

public section

namespace MvPolynomial

variable {σ K : Type*} [Field K]

/-- The multiplicity of `a : σ → K` as a solution of the ideal `I` of `MvPolynomial σ K`: the
dimension over `K` of the localization of `MvPolynomial σ K` at the maximal ideal
`vanishingIdeal K {a}` of `a`, divided by the extension of `I`. It is `0` when `a` is not a
point of `I` (`MvPolynomial.pointMultiplicity_eq_zero_of_notMem`), and, by exactness of
localization, it is the dimension of the local ring of `MvPolynomial σ K ⧸ I` at the maximal
ideal of `a` (`MvPolynomial.pointMultiplicity_eq_finrank_localization`). -/
noncomputable def pointMultiplicity (I : Ideal (MvPolynomial σ K)) (a : σ → K) : ℕ :=
  Module.finrank K (Localization.AtPrime (vanishingIdeal K {a} : Ideal (MvPolynomial σ K)) ⧸
    I.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime (vanishingIdeal K {a}))))

theorem pointMultiplicity_def (I : Ideal (MvPolynomial σ K)) (a : σ → K) :
    pointMultiplicity I a =
      Module.finrank K (Localization.AtPrime (vanishingIdeal K {a} : Ideal (MvPolynomial σ K)) ⧸
        I.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime (vanishingIdeal K {a})))) :=
  (rfl)

/-- The multiplicity of a point outside the zero locus of `I` is `0`: some member of `I` does
not vanish there, so it becomes a unit in the local ring. -/
theorem pointMultiplicity_eq_zero_of_notMem {I : Ideal (MvPolynomial σ K)} {a : σ → K}
    (ha : a ∉ zeroLocus K I) : pointMultiplicity I a = 0 := by
  have hI : ¬ (I : Set (MvPolynomial σ K)) ⊆
      ((vanishingIdeal K {a} : Ideal (MvPolynomial σ K)).primeCompl : Set _)ᶜ := by
    intro h
    refine ha fun p hp ↦ ?_
    simpa [Ideal.primeCompl, mem_vanishingIdeal_singleton_iff] using h hp
  rw [pointMultiplicity_def,
    IsLocalization.map_eq_top_of_not_subset (vanishingIdeal K {a}).primeCompl _ hI]
  exact Module.finrank_zero_of_subsingleton

/-- The multiplicity of `a` is the dimension of the localization of `MvPolynomial σ K ⧸ I` at
any prime ideal `P` whose preimage in `MvPolynomial σ K` is the ideal of polynomials vanishing
at `a`. -/
theorem pointMultiplicity_eq_finrank_localization {I : Ideal (MvPolynomial σ K)} {a : σ → K}
    (P : Ideal (MvPolynomial σ K ⧸ I)) [P.IsPrime]
    (hP : P.comap (Ideal.Quotient.mk I) = vanishingIdeal K {a}) :
    pointMultiplicity I a = Module.finrank K (Localization.AtPrime P) := by
  set 𝔪 : Ideal (MvPolynomial σ K) := vanishingIdeal K {a}
  let S := Localization.AtPrime 𝔪
  let B := S ⧸ I.map (algebraMap (MvPolynomial σ K) S)
  have : P.LiesOver 𝔪 := ⟨by rw [Ideal.under_def, Ideal.Quotient.algebraMap_eq, hP]⟩
  have hM : Algebra.algebraMapSubmonoid (MvPolynomial σ K ⧸ I) 𝔪.primeCompl = P.primeCompl :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective P 𝔪 Ideal.Quotient.mk_surjective
  have hB : IsLocalization P.primeCompl B := hM ▸ inferInstance
  have : IsScalarTower K (MvPolynomial σ K ⧸ I) B :=
    IsScalarTower.to₁₃₄ K (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) B
  exact ((IsLocalization.algEquiv P.primeCompl B
    (Localization.AtPrime P)).restrictScalars K).toLinearEquiv.finrank_eq

/-- When `MvPolynomial σ K ⧸ I` is finite-dimensional, every point of `I` has positive
multiplicity: the local ring at the point is nonzero, and it is a quotient of the Artinian ring
`MvPolynomial σ K ⧸ I`. -/
theorem pointMultiplicity_pos_of_mem {I : Ideal (MvPolynomial σ K)}
    [Module.Finite K (MvPolynomial σ K ⧸ I)] {a : σ → K} (ha : a ∈ zeroLocus K I) :
    0 < pointMultiplicity I a := by
  set 𝔪 : Ideal (MvPolynomial σ K) := vanishingIdeal K {a}
  let A := MvPolynomial σ K ⧸ I
  let S := Localization.AtPrime 𝔪
  let B := S ⧸ I.map (algebraMap (MvPolynomial σ K) S)
  have hI : I ≤ 𝔪 := le_zeroLocus_iff_le_vanishingIdeal.mp (Set.singleton_subset_iff.mpr ha)
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr <| ne_top_of_le_ne_top
    (Localization.AtPrime.map_eq_maximalIdeal (I := 𝔪) ▸
      (IsLocalRing.maximalIdeal.isMaximal S).ne_top) (Ideal.map_mono hI)
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : IsScalarTower K A B := IsScalarTower.to₁₃₄ K (MvPolynomial σ K) A B
  have : Module.Finite K B :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom K A B).toLinearMap
      (IsArtinianRing.localization_surjective (Algebra.algebraMapSubmonoid A 𝔪.primeCompl) B)
  rw [pointMultiplicity_def]
  exact Module.finrank_pos

/-- When `MvPolynomial σ K ⧸ I` is finite-dimensional, the multiplicity of `a` is positive
exactly when `a` is a point of `I`. -/
theorem pointMultiplicity_pos_iff {I : Ideal (MvPolynomial σ K)}
    [Module.Finite K (MvPolynomial σ K ⧸ I)] {a : σ → K} :
    0 < pointMultiplicity I a ↔ a ∈ zeroLocus K I := by
  refine ⟨fun h ↦ ?_, pointMultiplicity_pos_of_mem⟩
  by_contra ha
  rw [pointMultiplicity_eq_zero_of_notMem ha] at h
  exact h.false

/-- For a point `a` of `I`, the kernel of evaluation at `a` on `MvPolynomial σ K ⧸ I` pulls back
to the ideal of polynomials vanishing at `a`. -/
private theorem comap_ker_liftₐ_aeval {I : Ideal (MvPolynomial σ K)} {a : σ → K}
    (ha : a ∈ zeroLocus K I) :
    (RingHom.ker (Ideal.Quotient.liftₐ I (aeval a) (mem_zeroLocus_iff.mp ha))).comap
      (Ideal.Quotient.mk I) = vanishingIdeal K {a} := by
  ext p
  rw [Ideal.mem_comap, RingHom.mem_ker, mem_vanishingIdeal_singleton_iff,
    ← Ideal.Quotient.mkₐ_eq_mk K, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

/-- Over an algebraically closed field, every prime of a finite-dimensional
`MvPolynomial σ K ⧸ I` pulls back to the ideal of polynomials vanishing at a point of `I`. -/
private theorem exists_mem_zeroLocus_comap_eq [IsAlgClosed K] {I : Ideal (MvPolynomial σ K)}
    [Module.Finite K (MvPolynomial σ K ⧸ I)] (P : Ideal (MvPolynomial σ K ⧸ I)) [P.IsPrime] :
    ∃ a ∈ zeroLocus K I, P.comap (Ideal.Quotient.mk I) = vanishingIdeal K {a} := by
  have : IsArtinianRing (MvPolynomial σ K ⧸ I) := IsArtinianRing.of_finite K _
  let := Ideal.Quotient.field P
  obtain ⟨a, ha, heval⟩ := Ideal.exists_mem_zeroLocus_of_isMaximal P
  refine ⟨a, ha, Ideal.ext fun p ↦ ?_⟩
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, heval p,
    FaithfulSMul.algebraMap_eq_zero_iff, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]

/-- Over an algebraically closed field `K`, when `MvPolynomial σ K ⧸ I` is finite-dimensional, the
multiplicities of the points of `I` add up to its dimension. -/
theorem finsum_mem_pointMultiplicity_eq_finrank [IsAlgClosed K] (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] :
    ∑ᶠ a ∈ zeroLocus K I, pointMultiplicity I a = Module.finrank K (MvPolynomial σ K ⧸ I) := by
  have : IsArtinianRing (MvPolynomial σ K ⧸ I) := IsArtinianRing.of_finite K _
  have : Fintype (PrimeSpectrum (MvPolynomial σ K ⧸ I)) := Fintype.ofFinite _
  choose f hf hfP using fun P : PrimeSpectrum (MvPolynomial σ K ⧸ I) ↦
    exists_mem_zeroLocus_comap_eq P.asIdeal
  rw [IsArtinianRing.finrank_eq_sum_primeSpectrum _ K, ← finsum_eq_sum_of_fintype,
    ← finsum_mem_univ fun P : PrimeSpectrum _ ↦ Module.finrank K (Localization.AtPrime P.asIdeal)]
  refine (finsum_mem_eq_of_bijOn f ⟨fun P _ ↦ hf P, fun P _ Q _ hPQ ↦ ?_, fun a ha ↦ ?_⟩
    fun P _ ↦ (pointMultiplicity_eq_finrank_localization P.asIdeal (hfP P)).symm).symm
  · refine PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective ?_)
    rw [hfP, hfP, hPQ]
  · have : (RingHom.ker (Ideal.Quotient.liftₐ I (aeval a) (mem_zeroLocus_iff.mp ha))).IsPrime :=
      RingHom.ker_isPrime _
    let P : PrimeSpectrum (MvPolynomial σ K ⧸ I) := ⟨_, this⟩
    exact ⟨P, Set.mem_univ _,
      vanishingIdeal_singleton_injective ((hfP P).symm.trans (comap_ker_liftₐ_aeval ha))⟩

end MvPolynomial
