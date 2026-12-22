/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic

/-!
# Polynomials in `A⟨X⟩_T`, density, and the discrete case

Every multivariate polynomial in `A[X₁, …, Xₖ]` has finite support and is therefore `T`-restricted
for every weight family `T`. This file establishes the canonical inclusion
`weightedPolynomialHom : MvPolynomial (Fin k) A →+* A⟨X⟩_T`, its image `weightedPolynomials`,
density of the polynomials in `A⟨X⟩_T` (Wedhorn Proposition 5.49(1)), the resulting uniqueness
principle for continuous homomorphisms out of `A⟨X⟩_T` (the uniqueness half of Wedhorn
Proposition 5.50), and the discrete-base identification `A[X₁, …, Xₖ] ≃+* A⟨X⟩_T`.

## Main definitions

* `TauCeti.Huber.weightedPolynomialHom`: the coefficientwise inclusion `A[X] →+* A⟨X⟩_T`.
* `TauCeti.Huber.weightedPolynomials` and `weightedPolynomialsEquiv`: the polynomial subring of
  `A⟨X⟩_T` and its identification with `MvPolynomial (Fin k) A`.
* `TauCeti.Huber.weightedPolynomialEquivOfDiscrete`: the ring isomorphism `A[X] ≃+* A⟨X⟩_T` over a
  discrete base ring `A`.

## Main results

* `TauCeti.Huber.exists_mvPolynomial_forall_coeff_sub_mem`: coefficientwise polynomial
  approximation of a `T`-restricted series.
* `TauCeti.Huber.weightedPolynomialHom_mem_weightedNhd`,
  `weightedPolynomialHom_monomial_mem_weightedNhd`,
  `weightedPolynomialHom_monomial_mem_weightedSubring`, and
  `weightedC_mul_weightedX_pow_mem_weightedNhd`: membership of polynomials and monomials in
  `U⟨X⟩` and `R⟨X⟩_T`.
* `TauCeti.Huber.mem_weightedPolynomials_iff`: finite-support characterization of
  `weightedPolynomials`.
* `TauCeti.Huber.dense_weightedPolynomials`: the polynomials are dense in `A⟨X⟩_T`
  (Wedhorn 5.49(1)).
* `TauCeti.Huber.eqOn_weightedPolynomials` and
  `weightedRestrictedSubring_ringHom_ext_of_continuous`: a continuous homomorphism out of `A⟨X⟩_T`
  into a Hausdorff semiring is determined by its values on constants and variables.
* `TauCeti.Huber.weightedPolynomials_eq_top`: over a discrete ring, every `T`-restricted series is
  a polynomial.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], Proposition 5.49(1) and Proposition 5.50.
-/

open Filter Topology

namespace TauCeti.Huber

public section

variable {k : ℕ} {A : Type*} [CommRing A] [TopologicalSpace A]

/-! ### Density of the polynomials -/

/-- Every polynomial is `T`-restricted, for any family `T`. -/
theorem isWeightedRestricted_toMvPowerSeries (T : Fin k → Set A) (p : MvPolynomial (Fin k) A) :
    IsWeightedRestricted T (p : MvPowerSeries (Fin k) A) := by
  apply isWeightedRestricted_of_finite_support T
  simpa only [Function.HasFiniteSupport, Function.support, MvPolynomial.coeff_coe] using
    p.coeff.hasFiniteSupport

/-- **Wedhorn 5.49(1), the approximation step**, at predicate level: a `T`-restricted series is
approximated by a polynomial, coefficientwise inside `Tν · U`. Neither a nonarchimedean
hypothesis on `A` nor `IsWeightFamily T` is needed — only the ambient `[CommRing A]` and
`[TopologicalSpace A]` that `OpenAddSubgroup A` already asks for. -/
-- The polynomial is `f` truncated at the finitely many indices where its coefficient escapes
-- `Tν · U`; producing that finite set is what `TauCeti.Huber.IsWeightedRestricted` is for.
theorem exists_mvPolynomial_forall_coeff_sub_mem {T : Fin k → Set A}
    {f : MvPowerSeries (Fin k) A} (hf : IsWeightedRestricted T f) (U : OpenAddSubgroup A) :
    ∃ p : MvPolynomial (Fin k) A, ∀ ν, MvPowerSeries.coeff ν (f - (p : MvPowerSeries (Fin k) A))
      ∈ weightMul T ν U.toAddSubgroup := by
  classical
  have hbad := hf.finite_coeff_notMem U
  refine ⟨MvPowerSeries.truncFinset A hbad.toFinset f, fun ν ↦ ?_⟩
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncFinset]
  by_cases hν : ν ∈ hbad.toFinset
  · simp [hν]
  · have : MvPowerSeries.coeff ν f ∈ weightMul T ν U.toAddSubgroup := by
      by_contra hc
      exact hν (hbad.mem_toFinset.mpr hc)
    simpa [hν] using this

/-- **The coefficientwise inclusion of the polynomials into `A⟨X⟩_T`**, as a ring homomorphism.
Every polynomial is `T`-restricted, so it lands in `A⟨X⟩_T` and not merely in `A[[X]]`; its range
is `TauCeti.Huber.weightedPolynomials`. -/
noncomputable def weightedPolynomialHom [NonarchimedeanRing A] (T : Fin k → Set A)
    (hT : IsWeightFamily T) : MvPolynomial (Fin k) A →+* weightedRestrictedSubring T hT :=
  MvPolynomial.coeToMvPowerSeries.ringHom.codRestrict _ fun p ↦
    mem_weightedRestrictedSubring.mpr (isWeightedRestricted_toMvPowerSeries T p)

/-- A polynomial and its image under `weightedPolynomialHom` are the same series in `A[[X]]`. -/
@[simp]
theorem coe_weightedPolynomialHom [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} (p : MvPolynomial (Fin k) A) :
    (weightedPolynomialHom T hT p : MvPowerSeries (Fin k) A) = (p : MvPowerSeries (Fin k) A) :=
  (rfl)

/-- The inclusion sends the polynomial constant `C a` to the constant series `weightedC a`. -/
@[simp]
theorem weightedPolynomialHom_C [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} (a : A) :
    weightedPolynomialHom T hT (MvPolynomial.C a) = weightedC T hT a :=
  Subtype.ext (by simp)

/-- The inclusion sends the polynomial variable `X i` to the weighted variable `weightedX i`. -/
@[simp]
theorem weightedPolynomialHom_X [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} (i : Fin k) :
    weightedPolynomialHom T hT (MvPolynomial.X i) = weightedX T hT i :=
  Subtype.ext (by simp)

/-- A polynomial lies in `U⟨X⟩` exactly when each of its coefficients `aν` lies in `Tν · U`, for any
additive subgroup `U`. -/
theorem weightedPolynomialHom_mem_weightedNhd [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} {U : AddSubgroup A} {p : MvPolynomial (Fin k) A} :
    weightedPolynomialHom T hT p ∈ weightedNhd T hT U ↔ ∀ ν, p.coeff ν ∈ weightMul T ν U := by
  simp only [mem_weightedNhd, coe_weightedPolynomialHom, MvPolynomial.coeff_coe]

/-- A monomial `a Xν` lies in `U⟨X⟩` exactly when `a ∈ Tν · U`. -/
@[simp 1100] theorem weightedPolynomialHom_monomial_mem_weightedNhd [NonarchimedeanRing A]
    {T : Fin k → Set A} {hT : IsWeightFamily T} {U : AddSubgroup A} {ν : Fin k →₀ ℕ} {a : A} :
    weightedPolynomialHom T hT (MvPolynomial.monomial ν a) ∈ weightedNhd T hT U ↔
      a ∈ weightMul T ν U := by
  classical
  rw [weightedPolynomialHom_mem_weightedNhd]
  refine ⟨fun h ↦ by simpa using h ν, fun h μ ↦ ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs with hμ
  · exact hμ ▸ h
  · exact zero_mem _

/-- A monomial `a Xν` lies in `R⟨X⟩_T` exactly when its coefficient is in `Tν · R`. -/
-- Apply before `mem_weightedSubring`, which expands the bound on every coefficient.
@[simp 1100]
theorem weightedPolynomialHom_monomial_mem_weightedSubring [NonarchimedeanRing A]
    {T : Fin k → Set A} {hT : IsWeightFamily T} {R : Subring A} {ν : Fin k →₀ ℕ} {a : A} :
    weightedPolynomialHom T hT (MvPolynomial.monomial ν a) ∈ weightedSubring T hT R ↔
      a ∈ weightMul T ν R.toAddSubgroup :=
  mem_weightedSubring.trans weightedPolynomialHom_monomial_mem_weightedNhd

/-- A monomial `c Xᵢ ^ j` lies in `U⟨X⟩` exactly when `c ∈ T(j eᵢ) · U`. -/
@[simp 1100] theorem weightedC_mul_weightedX_pow_mem_weightedNhd [NonarchimedeanRing A]
    {T : Fin k → Set A} (hT : IsWeightFamily T) {U : AddSubgroup A} {c : A} {i : Fin k} {j : ℕ} :
    weightedC T hT c * weightedX T hT i ^ j ∈ weightedNhd T hT U ↔
      c ∈ weightMul T (Finsupp.single i j) U := by
  rw [← weightedPolynomialHom_monomial_mem_weightedNhd (hT := hT),
    ← MvPolynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, weightedPolynomialHom_C,
    weightedPolynomialHom_X]

/-- **The inclusion of the polynomials is injective**: a polynomial is determined by its
coefficients, and the inclusion changes none of them.

This is what makes `TauCeti.Huber.weightedPolynomials` a faithful copy of `MvPolynomial (Fin k) A`
inside `A⟨X⟩_T`, so that a map defined on polynomials transfers to it. -/
theorem weightedPolynomialHom_injective [NonarchimedeanRing A] {T : Fin k → Set A}
    (hT : IsWeightFamily T) : Function.Injective (weightedPolynomialHom T hT) := by
  intro p q h
  have hcoe : (p : MvPowerSeries (Fin k) A) = (q : MvPowerSeries (Fin k) A) := by
    simpa only [coe_weightedPolynomialHom] using congrArg Subtype.val h
  exact MvPolynomial.coe_injective (Fin k) A hcoe

/-- `A[X] ⊆ A⟨X⟩_T`, as a subring. -/
noncomputable def weightedPolynomials [NonarchimedeanRing A] (T : Fin k → Set A)
    (hT : IsWeightFamily T) : Subring (weightedRestrictedSubring T hT) :=
  (weightedPolynomialHom T hT).range

/-- **`A[X]` and its copy inside `A⟨X⟩_T` are the same ring.** The inclusion is injective by
`TauCeti.Huber.weightedPolynomialHom_injective` and surjective onto its range by construction.

This is what lets a homomorphism defined on `MvPolynomial (Fin k) A` — an evaluation, say — be
read as one defined on the subring of `A⟨X⟩_T`, which is where the uniformity lives. -/
noncomputable def weightedPolynomialsEquiv [NonarchimedeanRing A] {T : Fin k → Set A}
    (hT : IsWeightFamily T) : MvPolynomial (Fin k) A ≃+* weightedPolynomials T hT :=
  RingEquiv.ofBijective (weightedPolynomialHom T hT).rangeRestrict
    ⟨fun _ _ h ↦ weightedPolynomialHom_injective hT (congrArg Subtype.val h),
      (weightedPolynomialHom T hT).rangeRestrict_surjective⟩

/-- The equivalence `weightedPolynomialsEquiv` agrees with `weightedPolynomialHom`. -/
@[simp]
theorem coe_weightedPolynomialsEquiv [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} (p : MvPolynomial (Fin k) A) :
    (weightedPolynomialsEquiv hT p : weightedRestrictedSubring T hT)
      = weightedPolynomialHom T hT p :=
  (rfl)

/-- Membership in `weightedPolynomials` is exactly having finitely many nonzero coefficients. -/
-- Keep generator membership as the simp normal form, rather than exposing finiteness goals.
theorem mem_weightedPolynomials_iff [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} {f : weightedRestrictedSubring T hT} :
    f ∈ weightedPolynomials T hT ↔
      {ν | MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A) ≠ 0}.Finite := by
  classical
  constructor
  · rintro ⟨p, rfl⟩
    simpa only [coe_weightedPolynomialHom, MvPolynomial.coeff_coe, Function.HasFiniteSupport,
      Function.support] using p.coeff.hasFiniteSupport
  · intro hfin
    refine ⟨MvPowerSeries.truncFinset A hfin.toFinset (f : MvPowerSeries (Fin k) A), ?_⟩
    refine Subtype.ext (MvPowerSeries.ext fun ν ↦ ?_)
    rw [coe_weightedPolynomialHom, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncFinset]
    by_cases hν : ν ∈ hfin.toFinset
    · simp [hν]
    · simpa [hν] using (not_not.mp fun h ↦ hν (hfin.mem_toFinset.mpr h)).symm

/-- A constant series is a polynomial. -/
@[simp]
theorem weightedC_mem_weightedPolynomials [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} (a : A) : weightedC T hT a ∈ weightedPolynomials T hT :=
  ⟨MvPolynomial.C a, weightedPolynomialHom_C a⟩

/-- A weighted variable is a polynomial. -/
@[simp]
theorem weightedX_mem_weightedPolynomials [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} (i : Fin k) : weightedX T hT i ∈ weightedPolynomials T hT :=
  ⟨MvPolynomial.X i, weightedPolynomialHom_X i⟩

/-- **Wedhorn 5.49(1), the density half**: the polynomials are dense in `A⟨X⟩_T`. -/
theorem dense_weightedPolynomials [NonarchimedeanRing A] {T : Fin k → Set A}
    (hT : IsWeightFamily T) :
    Dense (weightedPolynomials T hT : Set (weightedRestrictedSubring T hT)) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [← nhds_translation_add_neg x, Filter.mem_comap] at ht
  obtain ⟨V, hV, hVt⟩ := ht
  obtain ⟨U, -, hU⟩ := (hasBasis_nhds_zero_weightedTopology hT).mem_iff.mp hV
  obtain ⟨p, hp⟩ :=
    exists_mvPolynomial_forall_coeff_sub_mem (mem_weightedRestrictedSubring.mp x.property) U
  refine ⟨weightedPolynomialHom T hT p, hVt ?_, ⟨p, rfl⟩⟩
  refine hU ?_
  have hxp : x - weightedPolynomialHom T hT p ∈ weightedNhd T hT U.toAddSubgroup :=
    mem_weightedNhd.mpr fun ν ↦ by
      simpa only [AddSubgroupClass.coe_sub, coe_weightedPolynomialHom] using hp ν
  simpa only [SetLike.mem_coe, sub_eq_add_neg, neg_add_rev, neg_neg] using
    (weightedNhd T hT U.toAddSubgroup).neg_mem hxp

/-- **Agreement on the generators propagates to the polynomials.** Two ring homomorphisms out of
`A⟨X⟩_T` that agree on every constant series and every variable agree on the whole polynomial
subring. No topology is involved. -/
theorem eqOn_weightedPolynomials [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} {B : Type*} [Semiring B]
    {f g : weightedRestrictedSubring T hT →+* B}
    (hC : ∀ a, f (weightedC T hT a) = g (weightedC T hT a))
    (hX : ∀ i, f (weightedX T hT i) = g (weightedX T hT i)) :
    Set.EqOn f g (weightedPolynomials T hT : Set (weightedRestrictedSubring T hT)) := by
  have hcomp : f.comp (weightedPolynomialHom T hT) = g.comp (weightedPolynomialHom T hT) :=
    MvPolynomial.ringHom_ext (by simpa using hC) (by simpa using hX)
  exact Set.eqOn_range.mpr (congrArg (fun h : MvPolynomial (Fin k) A →+* B ↦ (h : _ → B)) hcomp)

/-- **A continuous homomorphism out of `A⟨X⟩_T` is determined by its values on the generators.**
Two of them agreeing on every constant series *and* every variable are equal. This is the
uniqueness half of Wedhorn 5.50: among *continuous* homomorphisms there is at most one extending a
given map on constants and sending each `Xᵢ` to a prescribed value.

Equality on the polynomial subring is propagated to the whole ring by its density, and that is
what continuity and the Hausdorff hypothesis are for. Whether uniqueness can fail without them is
not addressed here. -/
theorem weightedRestrictedSubring_ringHom_ext_of_continuous [NonarchimedeanRing A]
    {T : Fin k → Set A} (hT : IsWeightFamily T) {B : Type*} [Semiring B] [TopologicalSpace B]
    [T2Space B] {f g : weightedRestrictedSubring T hT →+* B} (hf : Continuous f)
    (hg : Continuous g) (hC : ∀ a, f (weightedC T hT a) = g (weightedC T hT a))
    (hX : ∀ i, f (weightedX T hT i) = g (weightedX T hT i)) : f = g :=
  RingHom.coe_inj (hf.ext_on (dense_weightedPolynomials hT) hg (eqOn_weightedPolynomials hC hX))

/-! ### The discrete case -/

/-- Over a discrete ring the restricted series are exactly the polynomials. -/
theorem weightedPolynomials_eq_top [NonarchimedeanRing A] [DiscreteTopology A]
    {T : Fin k → Set A} {hT : IsWeightFamily T} : weightedPolynomials T hT = ⊤ :=
  (Subring.eq_top_iff' _).mpr fun f ↦ mem_weightedPolynomials_iff.mpr <| by
    simpa [weightMul_bot, Filter.eventually_cofinite] using
      (isWeightedRestricted_iff.mp (mem_weightedRestrictedSubring.mp f.property))
        ⟨⊥, isOpen_discrete _⟩

/-- Over a discrete ring, the coefficientwise inclusion of the polynomials into `A⟨X⟩_T` is a
ring isomorphism. -/
noncomputable def weightedPolynomialEquivOfDiscrete [NonarchimedeanRing A] [DiscreteTopology A]
    (T : Fin k → Set A) (hT : IsWeightFamily T) :
    MvPolynomial (Fin k) A ≃+* weightedRestrictedSubring T hT :=
  RingEquiv.ofBijective (weightedPolynomialHom T hT)
    ⟨weightedPolynomialHom_injective hT,
      RingHom.range_eq_top.mp (weightedPolynomials_eq_top (hT := hT))⟩

/-- The forward polynomial comparison is the coefficientwise inclusion `weightedPolynomialHom`. -/
@[simp]
theorem weightedPolynomialEquivOfDiscrete_apply [NonarchimedeanRing A]
    [DiscreteTopology A] {T : Fin k → Set A} {hT : IsWeightFamily T} (p : MvPolynomial (Fin k) A) :
    weightedPolynomialEquivOfDiscrete T hT p = weightedPolynomialHom T hT p := (rfl)

/-- The inverse polynomial comparison preserves every coefficient. -/
@[simp]
theorem coeff_weightedPolynomialEquivOfDiscrete_symm [NonarchimedeanRing A] [DiscreteTopology A]
    {T : Fin k → Set A} {hT : IsWeightFamily T} (f : weightedRestrictedSubring T hT)
    (ν : Fin k →₀ ℕ) : ((weightedPolynomialEquivOfDiscrete T hT).symm f).coeff ν =
      MvPowerSeries.coeff ν f.val := by
  simpa only [weightedPolynomialEquivOfDiscrete_apply, coe_weightedPolynomialHom,
    MvPolynomial.coeff_coe] using congrArg (fun g ↦ MvPowerSeries.coeff ν g.val)
      ((weightedPolynomialEquivOfDiscrete T hT).apply_symm_apply f)

end

end TauCeti.Huber
