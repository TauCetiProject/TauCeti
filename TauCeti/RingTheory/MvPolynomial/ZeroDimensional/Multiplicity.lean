/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.Nullstellensatz
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.RingTheory.Artinian.Finite
import TauCeti.RingTheory.Localization.AtPrime.Quotient
import TauCeti.RingTheory.MvPolynomial.Ideal.Point
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.PointCount
import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# The multiplicity of a point of a polynomial ideal

Let `K` be a field, `I` an ideal of `MvPolynomial σ K` and `a : σ → K`. The multiplicity of `a`
as a solution of `I`, `MvPolynomial.pointMultiplicity I a`, is `Module.finrank K` of the
localization of `MvPolynomial σ K` at the maximal ideal `vanishingIdeal K {a}` of polynomials
vanishing at `a`, divided by the extension of `I`. When this quotient is finite-dimensional over
`K`, this is its dimension; otherwise `Module.finrank` returns `0`, so a point of `I` whose local
ring is infinite-dimensional has multiplicity `0`. This is the multiplicity `μ(a)` of Cox,
*Stickelberger and the Eigenvalue Theorem* (arXiv:2007.12573), p. 1, which enters Stickelberger's
formula for the characteristic polynomial of a multiplication map on `MvPolynomial σ K ⧸ I`.

For `a ∈ zeroLocus K I`, localization is exact, so this quotient is the local ring of
`A = MvPolynomial σ K ⧸ I` at the maximal ideal of `a` (compare Sturmfels, *Solving Systems of
Polynomial Equations*, Proposition 2.5, p. 16). For `a ∉ zeroLocus K I` it is the zero ring.

## Main results

* `MvPolynomial.pointMultiplicity_eq_finrank_localization`: for a prime `P` of `A` whose
  preimage in `MvPolynomial σ K` is the ideal of `a`, the multiplicity of `a` is
  `Module.finrank K` of the localization of `A` at `P`.
* `Ideal.pointMultiplicity_eq_finrank_localization_of_isLocalization`: more generally, it may
  be computed in any localization of `A` admitting a prime over the point.
* `Ideal.pointMultiplicity_eq_of_algEquiv`: points that correspond under an isomorphism of
  localizations of two such quotients have the same multiplicity.
* `MvPolynomial.pointMultiplicity_eq_zero_of_notMem`: the multiplicity of a point outside
  `zeroLocus K I` is `0`.
* `MvPolynomial.pointMultiplicity_bot`: with at least one variable, every point of the zero
  ideal has multiplicity `0`, because its local ring is infinite-dimensional.
* `MvPolynomial.pointMultiplicity_pos_iff_mem_and_finite`: the multiplicity of `a` is positive
  exactly when `a ∈ zeroLocus K I` and the quotient defining it is finite-dimensional.
* `MvPolynomial.pointMultiplicity_pos_iff`: when `A` is finite-dimensional, the multiplicity of
  `a` is positive exactly when `a ∈ zeroLocus K I`.
* `MvPolynomial.pointMultiplicity_eq_finrank_of_vanishingIdeal_le_radical`: if every polynomial
  vanishing at `a` has a power in `I`, then, unless `I = ⊤`, `A` is local at `a`, and the
  multiplicity of `a` is the dimension of `A`, over any field.
* `MvPolynomial.finsum_mem_pointMultiplicity_eq_finrank`: when `K` is algebraically closed and
  `A` is finite-dimensional, the multiplicities of the points of `I` add up to the dimension of
  `A`.
  This is the count of points with multiplicity (Sturmfels, Proposition 2.1, p. 13), and the
  degree comparison in Cox's proof of Stickelberger's formula.
* `Ideal.isRadical_iff_forall_pointMultiplicity_eq_one`: under the same hypotheses, `I` is
  radical exactly when every point of `I` has multiplicity `1`.
-/

public section

namespace MvPolynomial

variable {σ K : Type*} [Field K]

/-- The multiplicity of `a : σ → K` as a solution of the ideal `I` of `MvPolynomial σ K`:
`Module.finrank K` of the localization of `MvPolynomial σ K` at the maximal ideal
`vanishingIdeal K {a}` of `a`, divided by the extension of `I`. This is the dimension of that
quotient when it is finite-dimensional over `K`, and `0` otherwise. It is `0` when `a` is not a
point of `I` (`MvPolynomial.pointMultiplicity_eq_zero_of_notMem`), since the quotient is then the
zero ring. For `a ∈ zeroLocus K I`, by exactness of localization, it is `Module.finrank K` of the
local ring of `MvPolynomial σ K ⧸ I` at the maximal ideal of `a`
(`MvPolynomial.pointMultiplicity_eq_finrank_localization`). -/
noncomputable def pointMultiplicity (I : Ideal (MvPolynomial σ K)) (a : σ → K) : ℕ :=
  Module.finrank K (Localization.AtPrime (vanishingIdeal K {a} : Ideal (MvPolynomial σ K)) ⧸
    I.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime (vanishingIdeal K {a}))))

theorem pointMultiplicity_def (I : Ideal (MvPolynomial σ K)) (a : σ → K) :
    pointMultiplicity I a =
      Module.finrank K (Localization.AtPrime (vanishingIdeal K {a} : Ideal (MvPolynomial σ K)) ⧸
        I.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime (vanishingIdeal K {a})))) :=
  (rfl)

/-- If there is a variable, the multiplicity at a point of the zero ideal is `0`.
The local ring is infinite-dimensional, so the `Module.finrank` convention gives
multiplicity `0`. -/
@[simp]
theorem pointMultiplicity_bot [Nonempty σ] (a : σ → K) :
    pointMultiplicity (⊥ : Ideal (MvPolynomial σ K)) a = 0 := by
  classical
  let 𝔪 : Ideal (MvPolynomial σ K) := vanishingIdeal K {a}
  let S := Localization.AtPrime 𝔪
  rw [pointMultiplicity_def, Ideal.map_bot, (AlgEquiv.quotientBot K S).toLinearEquiv.finrank_eq]
  refine Module.finrank_of_not_finite fun h ↦ Polynomial.not_finite (R := K) ?_
  let j := Classical.choice (inferInstance : Nonempty σ)
  let ι := IsScalarTower.toAlgHom K (MvPolynomial σ K) S
  exact FiniteDimensional.of_injective (ι.comp (Polynomial.toMvPolynomial j)).toLinearMap
    ((IsLocalization.injective S 𝔪.primeCompl_le_nonZeroDivisors).comp
      (Polynomial.toMvPolynomial_injective j))

/-- The multiplicity of a point outside the zero locus of `I` is `0`: some member of `I` does
not vanish there, so it becomes a unit in the local ring. -/
@[simp]
theorem pointMultiplicity_eq_zero_of_notMem {I : Ideal (MvPolynomial σ K)} {a : σ → K}
    (ha : a ∉ zeroLocus K I) : pointMultiplicity I a = 0 := by
  have hI : ¬ (I : Set (MvPolynomial σ K)) ⊆
      ((vanishingIdeal K {a} : Ideal (MvPolynomial σ K)).primeCompl : Set _)ᶜ := by
    intro h
    refine ha (mem_zeroLocus_iff.mpr fun p hp ↦ ?_)
    simpa [Ideal.mem_primeCompl_iff, mem_vanishingIdeal_singleton_iff] using h hp
  rw [pointMultiplicity_def,
    IsLocalization.map_eq_top_of_not_subset (vanishingIdeal K {a}).primeCompl _ hI]
  exact Module.finrank_zero_of_subsingleton

/-- The multiplicity of `a` is `Module.finrank K` of the localization of `MvPolynomial σ K ⧸ I`
at any prime ideal `P` whose preimage in `MvPolynomial σ K` is the ideal of polynomials vanishing
at `a`. Such a `P` exists exactly when `a ∈ zeroLocus K I`. -/
theorem pointMultiplicity_eq_finrank_localization {I : Ideal (MvPolynomial σ K)} {a : σ → K}
    (P : Ideal (MvPolynomial σ K ⧸ I)) [P.IsPrime]
    (hP : P.comap (Ideal.Quotient.mk I) = vanishingIdeal K {a}) :
    pointMultiplicity I a = Module.finrank K (Localization.AtPrime P) := by
  set 𝔪 : Ideal (MvPolynomial σ K) := vanishingIdeal K {a}
  let S := Localization.AtPrime 𝔪
  let B := S ⧸ I.map (algebraMap (MvPolynomial σ K) S)
  have : P.LiesOver 𝔪 := ⟨by rw [Ideal.under_def, Ideal.Quotient.algebraMap_eq, hP]⟩
  have : IsScalarTower K (MvPolynomial σ K ⧸ I) B :=
    IsScalarTower.to₁₃₄ K (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) B
  exact ((Localization.AtPrime.quotientEquiv I 𝔪 P).symm.restrictScalars K).toLinearEquiv.finrank_eq

/-- **The multiplicity is local.** The multiplicity of `a` is `Module.finrank K` of the localization
at `Q` of any localization `S` of `MvPolynomial σ K ⧸ I`, for a prime ideal `Q` of `S` whose
preimage in `MvPolynomial σ K` is the ideal of polynomials vanishing at `a`. -/
theorem _root_.Ideal.pointMultiplicity_eq_finrank_localization_of_isLocalization
    (I : Ideal (MvPolynomial σ K)) {a : σ → K} (M : Submonoid (MvPolynomial σ K ⧸ I))
    {S : Type*} [CommSemiring S] [Algebra K S] [Algebra (MvPolynomial σ K ⧸ I) S]
    [IsScalarTower K (MvPolynomial σ K ⧸ I) S] [IsLocalization M S] (Q : Ideal S) [Q.IsPrime]
    (hQ : (Q.comap (algebraMap (MvPolynomial σ K ⧸ I) S)).comap (Ideal.Quotient.mk I) =
      vanishingIdeal K {a}) :
    pointMultiplicity I a = Module.finrank K (Localization.AtPrime Q) := by
  let A := MvPolynomial σ K ⧸ I
  let L := Localization.AtPrime Q
  let P : Ideal A := Q.comap (algebraMap A S)
  have : IsLocalization.AtPrime L P :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M L Q
  have : IsScalarTower K A L := .to₁₂₄ K A S L
  rw [pointMultiplicity_eq_finrank_localization P hQ]
  exact ((IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) L).restrictScalars
    K).toLinearEquiv.finrank_eq

/-- **Points that correspond locally have the same multiplicity.** Let `S` and `T` be localizations
of `MvPolynomial σ K ⧸ I` and `MvPolynomial τ K ⧸ J`, let `e : S ≃ₐ[K] T` and `ε : T →ₐ[K] K`. Then
the point `a` with coordinates `ε (e (X k))` has the same multiplicity for `I` as the point `b` with
coordinates `ε (X j)` has for `J`. -/
theorem _root_.Ideal.pointMultiplicity_eq_of_algEquiv {τ : Type*}
    (I : Ideal (MvPolynomial σ K))
    {J : Ideal (MvPolynomial τ K)} (M : Submonoid (MvPolynomial σ K ⧸ I))
    (N : Submonoid (MvPolynomial τ K ⧸ J)) {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra K S] [Algebra K T]
    [Algebra (MvPolynomial σ K ⧸ I) S] [Algebra (MvPolynomial τ K ⧸ J) T]
    [IsScalarTower K (MvPolynomial σ K ⧸ I) S] [IsScalarTower K (MvPolynomial τ K ⧸ J) T]
    [IsLocalization M S] [IsLocalization N T] (e : S ≃ₐ[K] T) (ε : T →ₐ[K] K)
    {a : σ → K} {b : τ → K}
    (ha : ∀ k, ε (e (algebraMap (MvPolynomial σ K ⧸ I) S (Ideal.Quotient.mk I (X k)))) = a k)
    (hb : ∀ j, ε (algebraMap (MvPolynomial τ K ⧸ J) T (Ideal.Quotient.mk J (X j))) = b j) :
    pointMultiplicity I a = pointMultiplicity J b := by
  let P : Ideal S := RingHom.ker (ε.comp (e : S →ₐ[K] T) : S →+* K)
  let Q : Ideal T := RingHom.ker (ε : T →+* K)
  have : P.IsPrime := RingHom.ker_isPrime _
  have : Q.IsPrime := RingHom.ker_isPrime _
  -- In both kernel computations, the underlying ring maps of toAlgHom and mkₐ are
  -- definitionally algebraMap and mk. Comapping along their composite is definitionally
  -- the iterated comap, since membership tests the image under the two maps in order.
  have hP : (P.comap (algebraMap _ S)).comap (Ideal.Quotient.mk I) = vanishingIdeal K {_} :=
    AlgHom.comap_ker_eq_vanishingIdeal_singleton ((IsScalarTower.toAlgHom K _ S).comp
      (Ideal.Quotient.mkₐ K I)) (ε.comp (e : S →ₐ[K] T))
  have hQ : (Q.comap (algebraMap _ T)).comap (Ideal.Quotient.mk J) = vanishingIdeal K {_} :=
    AlgHom.comap_ker_eq_vanishingIdeal_singleton ((IsScalarTower.toAlgHom K _ T).comp
      (Ideal.Quotient.mkₐ K J)) ε
  -- AlgHom.comp applies its factors successively, so the points inferred in hP and hQ
  -- reduce to the coordinate functions on the left of funext ha and funext hb.
  rw [← funext ha, ← funext hb]
  refine (I.pointMultiplicity_eq_finrank_localization_of_isLocalization M P hP).trans
    (.trans ?_ (J.pointMultiplicity_eq_finrank_localization_of_isLocalization N Q hQ).symm)
  -- The coercion of e in P is e.toAlgHom, so comap_ker gives precisely the kernel in P.
  exact (Localization.localAlgEquiv P Q e
    (AlgHom.comap_ker ε e.toAlgHom).symm).toLinearEquiv.finrank_eq

/-- The multiplicity of `a` is positive exactly when `a` is a point of `I` and the quotient of
the local ring at `a` defining it is finite-dimensional over `K`. -/
theorem pointMultiplicity_pos_iff_mem_and_finite {I : Ideal (MvPolynomial σ K)} {a : σ → K} :
    0 < pointMultiplicity I a ↔ a ∈ zeroLocus K I ∧
      Module.Finite K (Localization.AtPrime (vanishingIdeal K {a} : Ideal (MvPolynomial σ K)) ⧸
        I.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime (vanishingIdeal K {a})))) := by
  refine ⟨fun h ↦ ⟨by_contra fun ha ↦ h.ne' (pointMultiplicity_eq_zero_of_notMem ha),
    Module.finite_of_finrank_pos h⟩, fun ⟨ha, _⟩ ↦ ?_⟩
  set 𝔪 : Ideal (MvPolynomial σ K) := vanishingIdeal K {a}
  let S := Localization.AtPrime 𝔪
  have hI : I ≤ 𝔪 := le_zeroLocus_iff_le_vanishingIdeal.mp (Set.singleton_subset_iff.mpr ha)
  have : Nontrivial (S ⧸ I.map (algebraMap (MvPolynomial σ K) S)) :=
    Ideal.Quotient.nontrivial_iff.mpr <| ne_top_of_le_ne_top
      (Localization.AtPrime.map_eq_maximalIdeal (I := 𝔪) ▸
        (IsLocalRing.maximalIdeal.isMaximal S).ne_top) (Ideal.map_mono hI)
  rw [pointMultiplicity_def]
  exact Module.finrank_pos

/-- When `MvPolynomial σ K ⧸ I` is finite-dimensional, every point of `I` has positive
multiplicity: the local ring at the point is nonzero, and it is a quotient of the Artinian ring
`MvPolynomial σ K ⧸ I`. -/
theorem pointMultiplicity_pos_of_mem {I : Ideal (MvPolynomial σ K)}
    [Module.Finite K (MvPolynomial σ K ⧸ I)] {a : σ → K} (ha : a ∈ zeroLocus K I) :
    0 < pointMultiplicity I a := by
  let A := MvPolynomial σ K ⧸ I
  let P := RingHom.ker (Ideal.Quotient.liftₐ I (aeval a) (mem_zeroLocus_iff.mp ha) :
    MvPolynomial σ K ⧸ I →+* K)
  have : P.IsPrime := RingHom.ker_isPrime _
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : Module.Finite K (Localization.AtPrime P) :=
    .of_isArtinianRing_of_isLocalization P.primeCompl _
  rw [pointMultiplicity_eq_finrank_localization P (comap_ker_liftₐ_aeval ha)]
  exact Module.finrank_pos (R := K) (M := Localization.AtPrime P)

/-- When `MvPolynomial σ K ⧸ I` is finite-dimensional, the multiplicity of `a` is positive
exactly when `a` is a point of `I`. -/
@[simp]
theorem pointMultiplicity_pos_iff {I : Ideal (MvPolynomial σ K)}
    [Module.Finite K (MvPolynomial σ K ⧸ I)] {a : σ → K} :
    0 < pointMultiplicity I a ↔ a ∈ zeroLocus K I :=
  ⟨fun h ↦ (pointMultiplicity_pos_iff_mem_and_finite.mp h).1, pointMultiplicity_pos_of_mem⟩

/-- **The multiplicity of a point supporting the whole quotient.** If every polynomial vanishing
at `a` has a power in `I`, the multiplicity of `a` is the dimension of `MvPolynomial σ K ⧸ I`
(both are `0` when that quotient is infinite-dimensional). Unless `I = ⊤`, the quotient is then a
local ring whose maximal ideal is that of `a`, so it is its own localization at `a`. This applies
to every ideal `I` containing a power of the ideal of `a`, such as `(x ^ 2, y ^ 2)` at the
origin. -/
theorem pointMultiplicity_eq_finrank_of_vanishingIdeal_le_radical {I : Ideal (MvPolynomial σ K)}
    {a : σ → K} (h : vanishingIdeal K {a} ≤ I.radical) :
    pointMultiplicity I a = Module.finrank K (MvPolynomial σ K ⧸ I) := by
  by_cases ha : a ∈ zeroLocus K I
  · let P := RingHom.ker (Ideal.Quotient.liftₐ I (aeval a) (mem_zeroLocus_iff.mp ha) :
      MvPolynomial σ K ⧸ I →+* K)
    have : P.IsPrime := RingHom.ker_isPrime _
    have hP := comap_ker_liftₐ_aeval ha
    -- Outside `P`, the class of `f` is the unit `f(a)` plus a nilpotent element.
    have hunit : P.primeCompl ≤ IsUnit.submonoid (MvPolynomial σ K ⧸ I) := by
      intro x hx
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hfa : eval a f ≠ 0 := by
        simpa [P, Ideal.mem_primeCompl_iff, Ideal.Quotient.liftₐ_apply, aeval_eq_eval] using hx
      have hmem : f - C (eval a f) ∈ vanishingIdeal K {a} := by simp
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (h hmem)
      have hnil : IsNilpotent (Ideal.Quotient.mk I f - algebraMap K _ (eval a f)) :=
        ⟨n, by rwa [← Ideal.Quotient.mk_algebraMap, ← map_sub, ← map_pow,
          Ideal.Quotient.eq_zero_iff_mem, algebraMap_eq]⟩
      have := hnil.isUnit_add_left_of_commute
        ((isUnit_iff_ne_zero.mpr hfa).map (algebraMap K _)) (Commute.all _ _)
      rw [add_sub_cancel] at this
      exact this
    rw [pointMultiplicity_eq_finrank_localization P hP]
    let e : (MvPolynomial σ K ⧸ I) ≃ₗ[MvPolynomial σ K ⧸ I] Localization.AtPrime P :=
      (IsLocalization.atUnits _ P.primeCompl hunit).toLinearEquiv
    exact (e.restrictScalars K).finrank_eq.symm
  · -- The ideal of `a` is maximal, so `I.radical` is `⊤`, or it is that ideal and contains `I`.
    have hI : I = ⊤ := by
      by_contra hI
      have hrad : vanishingIdeal K {a} = I.radical :=
        Ideal.IsMaximal.eq_of_le inferInstance (mt Ideal.radical_eq_top.mp hI) h
      exact ha <| Set.singleton_subset_iff.mp <|
        le_zeroLocus_iff_le_vanishingIdeal.mpr (hrad ▸ Ideal.le_radical)
    subst hI
    rw [pointMultiplicity_eq_zero_of_notMem ha, Module.finrank_zero_of_subsingleton]

/-- Over an algebraically closed field `K`, when `MvPolynomial σ K ⧸ I` is finite-dimensional, the
multiplicities of the points of `I` add up to its dimension. -/
theorem finsum_mem_pointMultiplicity_eq_finrank [IsAlgClosed K] (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] :
    ∑ᶠ a ∈ zeroLocus K I, pointMultiplicity I a = Module.finrank K (MvPolynomial σ K ⧸ I) := by
  have : IsArtinianRing (MvPolynomial σ K ⧸ I) := IsArtinianRing.of_finite K _
  have : Fintype (PrimeSpectrum (MvPolynomial σ K ⧸ I)) := Fintype.ofFinite _
  choose f _ hfP using fun P : PrimeSpectrum (MvPolynomial σ K ⧸ I) ↦
    Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal P.asIdeal
  rw [IsArtinianRing.finrank_eq_sum_primeSpectrum _ K, ← finsum_eq_sum_of_fintype,
    ← finsum_mem_univ fun P : PrimeSpectrum _ ↦ Module.finrank K (Localization.AtPrime P.asIdeal)]
  exact (finsum_mem_eq_of_bijOn f (bijOn_zeroLocus_of_comap_eq_vanishingIdeal hfP)
    fun P _ ↦ (pointMultiplicity_eq_finrank_localization P.asIdeal (hfP P)).symm).symm

end MvPolynomial

namespace Ideal

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- Over an algebraically closed field `K`, when `MvPolynomial σ K ⧸ I` is finite-dimensional, `I`
is radical exactly when every point of `I` has multiplicity `1`. Both say that the points of `I`
are as many as the dimension of the quotient: the multiplicities are positive at the points and add
up to that dimension. -/
theorem isRadical_iff_forall_pointMultiplicity_eq_one [IsAlgClosed K]
    (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)] :
    I.IsRadical ↔ ∀ a ∈ zeroLocus K I, pointMultiplicity I a = 1 := by
  have hfin : (zeroLocus K I).Finite := I.finite_zeroLocus K
  rw [← TauCeti.card_zeroLocus_eq_finrank_iff_isRadical K,
    ← finsum_mem_pointMultiplicity_eq_finrank, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones,
    Finset.sum_eq_sum_iff_of_le fun a ha ↦
      pointMultiplicity_pos_iff.2 ((Set.Finite.mem_toFinset hfin).1 ha)]
  simp only [Set.Finite.mem_toFinset, eq_comm]

end Ideal
