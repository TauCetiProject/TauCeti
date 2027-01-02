/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.RingTheory.LaurentSeries.PrincipalPart
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Units
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.Algebra.Algebra.Quasiregular
import TauCeti.Algebra.Group.Subgroup.SplitKernel
import TauCeti.Algebra.Group.Units.Basic

/-!
# Units of Laurent series over a commutative ring

Over a field, every unit of `R⸨X⸩` is `Xⁿ v` for an integer `n` and a unit `v` of `R⟦X⟧`. This file
gives the corresponding description over an arbitrary commutative ring `R`. Two things change.

* The order of a unit `u` depends on the point of `Spec R`. At a prime `p` it is the order of the
  image of `u` in `κ(p)⸨X⸩`, the least `n` for which `p` does not contain the coefficient of `Xⁿ`.
  It is a locally constant function of `p`, because the order of `u` is upper semicontinuous, and so
  is that of `u⁻¹`. In the other direction, a locally constant function `f : Spec R → ℤ` defines a
  unit `Xᶠ`, which is `Xⁿ` over the clopen set `f⁻¹{n}`.
* A unit of order zero has nilpotent coefficients at negative exponents, but these need not vanish:
  an example is `1 + ε X⁻¹` with `ε² = 0`. Such units are accounted for by the group of the units
  `w` for which `w - 1` and `w⁻¹ - 1` lie in `X⁻¹R[X⁻¹]`.

The result is that `R⸨X⸩ˣ` is the direct product of the group of locally constant functions
`Spec R → ℤ`, the group of the units `w` above, and `R⟦X⟧ˣ`
(`TauCeti.LaurentSeries.unitsMulEquiv`). The first two factors consist of Laurent polynomials.

The proof that a unit `u` of order zero is `w v` proceeds by successive approximation. The finitely
many coefficients of `u` at negative exponents generate a nilpotent ideal. If they all lie in `I`,
then multiplication by a suitable `w` moves them into `I²`.

## Main definitions

* `TauCeti.LaurentSeries.unitOrderLocallyConstant R`: the order of a unit of `R⸨X⸩`, as a
  homomorphism to the locally constant functions `Spec R → ℤ`.
* `TauCeti.LaurentSeries.unitXPow R`: the homomorphism `f ↦ Xᶠ` in the other direction.
* `TauCeti.LaurentSeries.negativeUnits R`: the units `w` of `R⸨X⸩` such that `w - 1` and `w⁻¹ - 1`
  lie in `X⁻¹R[X⁻¹]`. This group is defined for every ring `R`, commutative or not.
* `TauCeti.LaurentSeries.unitsMulEquiv R`: the decomposition of `R⸨X⸩ˣ` as a direct product.

## Main results

* `TauCeti.LaurentSeries.coeff_unitXPow`: the coefficient of `Xᶠ` at `n` is the idempotent of the
  clopen set `f⁻¹{n}`.
* `TauCeti.LaurentSeries.unitOrderLocallyConstant_unitXPow`: the order of `Xᶠ` is `f`.
* `TauCeti.LaurentSeries.mem_ker_unitOrderLocallyConstant_iff`: a unit has order zero exactly when
  its coefficients at negative exponents are nilpotent and its constant coefficient is a unit.
* `TauCeti.LaurentSeries.exists_mem_negativeUnits_val_eq_one_sub`: a nilpotent series `ν` in
  `X⁻¹R[X⁻¹]` gives the element `1 - ν` of `negativeUnits R`.
* `TauCeti.LaurentSeries.negativeUnits_eq_bot`: over a reduced ring the group `negativeUnits R` is
  trivial.
* `TauCeti.LaurentSeries.exists_mem_negativeUnits_mul_eq`: a unit of order zero is the product of an
  element of `negativeUnits R` and a unit power series.
* `TauCeti.LaurentSeries.unitOrderLocallyConstant_map`, `TauCeti.LaurentSeries.map_unitXPow`,
  `TauCeti.LaurentSeries.negativeUnits_le_comap_map` and `TauCeti.LaurentSeries.map_unitsMulEquiv`:
  naturality in `R`.

## References

* C. Contou-Carrère, *Jacobienne locale, groupe de bivecteurs de Witt universel, et symbole modéré*,
  C. R. Acad. Sci. Paris 318 (1994), 743–746.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  arXiv:1603.05593, Section 1.
-/

public section

open HahnSeries PrimeSpectrum
open scoped LaurentSeries PowerSeries

namespace TauCeti.LaurentSeries

/-! ### The order of a unit -/

section Order

variable {R : Type*} [CommRing R]

/-- The order of the image of a unit `u` of `R⸨X⸩` in `κ(p)⸨X⸩`. -/
private noncomputable def orderAt (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) : ℤ :=
  (unitOrderHom p.asIdeal.ResidueField
    (Units.map ((mapRingHom (algebraMap R p.asIdeal.ResidueField) :
      R⸨X⸩ →+* p.asIdeal.ResidueField⸨X⸩) : R⸨X⸩ →* p.asIdeal.ResidueField⸨X⸩) u)).toAdd

private theorem orderAt_mul (u v : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    orderAt (u * v) p = orderAt u p + orderAt v p := by
  simp only [orderAt, map_mul, toAdd_mul]

private theorem orderAt_one (p : PrimeSpectrum R) : orderAt (1 : R⸨X⸩ˣ) p = 0 := by
  simp only [orderAt, map_one, toAdd_one]

private theorem orderAt_inv (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    orderAt u⁻¹ p = -orderAt u p := by
  simp only [orderAt, map_inv, toAdd_inv]

private theorem orderAt_eq_iff {u : R⸨X⸩ˣ} {p : PrimeSpectrum R} {n : ℤ} :
    orderAt u p = n ↔
      (u : R⸨X⸩).coeff n ∉ p.asIdeal ∧ ∀ m < n, (u : R⸨X⸩).coeff m ∈ p.asIdeal := by
  set v := Units.map ((mapRingHom (algebraMap R p.asIdeal.ResidueField) :
    R⸨X⸩ →+* p.asIdeal.ResidueField⸨X⸩) : R⸨X⸩ →* p.asIdeal.ResidueField⸨X⸩) u with hv
  have hc (m : ℤ) : (u : R⸨X⸩).coeff m ∈ p.asIdeal ↔
      (v : p.asIdeal.ResidueField⸨X⸩).coeff m = 0 := by
    rw [hv, Units.coe_map, MonoidHom.coe_ofClass, coeff_mapRingHom,
      Ideal.algebraMap_residueField_eq_zero]
  have ho : orderAt u p = (v : p.asIdeal.ResidueField⸨X⸩).order := by
    rw [orderAt, unitOrderHom_apply, toAdd_ofAdd]
  simp only [hc, ho]
  refine ⟨?_, fun h ↦ le_antisymm (order_le_of_coeff_ne_zero h.1) (not_lt.1 fun hlt ↦ ?_)⟩
  · rintro rfl
    exact ⟨coeff_order_eq_zero.not.2 v.ne_zero, fun m ↦ coeff_eq_zero_of_lt_order⟩
  · exact coeff_order_eq_zero.not.2 v.ne_zero (h.2 _ hlt)

private theorem orderAt_le_iff {u : R⸨X⸩ˣ} {p : PrimeSpectrum R} {n : ℤ} :
    orderAt u p ≤ n ↔ ∃ m ≤ n, (u : R⸨X⸩).coeff m ∉ p.asIdeal := by
  obtain ⟨h1, h2⟩ := orderAt_eq_iff.1 (rfl : orderAt u p = _)
  exact ⟨fun h ↦ ⟨_, h, h1⟩, fun ⟨m, hm, h⟩ ↦ (not_lt.1 fun hlt ↦ h (h2 m hlt)).trans hm⟩

private theorem isOpen_orderAt_le (u : R⸨X⸩ˣ) (n : ℤ) : IsOpen {p | orderAt u p ≤ n} := by
  have h : {p | orderAt u p ≤ n} =
      ⋃ m ≤ n, (basicOpen ((u : R⸨X⸩).coeff m) : Set (PrimeSpectrum R)) := by
    ext p
    simp [orderAt_le_iff]
  rw [h]
  exact isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ (basicOpen ((u : R⸨X⸩).coeff m)).isOpen

private theorem isLocallyConstant_orderAt (u : R⸨X⸩ˣ) : IsLocallyConstant (orderAt u) := by
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun n ↦ ?_
  convert (isOpen_orderAt_le u n).inter (isOpen_orderAt_le u⁻¹ (-n)) using 1
  ext p
  simp only [orderAt_inv, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
    Set.mem_ofPred_eq, neg_le_neg_iff, le_antisymm_iff]

variable (R) in
/-- **The order of a unit of `R⸨X⸩`**, as a homomorphism to the locally constant functions
`Spec R → ℤ`, written multiplicatively. The value at a prime `p` is the least exponent whose
coefficient is not in `p`, see `unitOrderLocallyConstant_apply_eq_iff`. -/
noncomputable def unitOrderLocallyConstant :
    R⸨X⸩ˣ →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ) where
  toFun u := .ofAdd ⟨orderAt u, isLocallyConstant_orderAt u⟩
  map_one' := Multiplicative.toAdd.injective <| LocallyConstant.ext orderAt_one
  map_mul' u v := Multiplicative.toAdd.injective <| LocallyConstant.ext (orderAt_mul u v)

private theorem toAdd_unitOrderLocallyConstant_apply (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    (unitOrderLocallyConstant R u).toAdd p = orderAt u p :=
  rfl

/-- The order of `u` at `p` is `n` exactly when `n` is the least exponent whose coefficient is not
in `p`. -/
theorem unitOrderLocallyConstant_apply_eq_iff {u : R⸨X⸩ˣ} {p : PrimeSpectrum R} {n : ℤ} :
    (unitOrderLocallyConstant R u).toAdd p = n ↔
      (u : R⸨X⸩).coeff n ∉ p.asIdeal ∧ ∀ m < n, (u : R⸨X⸩).coeff m ∈ p.asIdeal := by
  rw [toAdd_unitOrderLocallyConstant_apply, orderAt_eq_iff]

/-- Over a reduced ring with connected spectrum, for example over a domain, the order is constant,
with value the order of the Laurent series. -/
theorem unitOrderLocallyConstant_eq_const [IsReduced R] [PreconnectedSpace (PrimeSpectrum R)]
    (u : R⸨X⸩ˣ) : unitOrderLocallyConstant R u = .ofAdd (.const _ (u : R⸨X⸩).order) := by
  refine Multiplicative.toAdd.injective <| LocallyConstant.ext fun p ↦ ?_
  have h (q : PrimeSpectrum R) := unitOrderLocallyConstant_apply_eq_iff.1
    ((unitOrderLocallyConstant R u).toAdd.isLocallyConstant.apply_eq_of_preconnectedSpace q p)
  have hn : (u : R⸨X⸩).coeff ((unitOrderLocallyConstant R u).toAdd p) ≠ 0 := fun h0 ↦
    (h p).1 (h0 ▸ zero_mem _)
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (order_le_of_coeff_ne_zero hn)
  -- The coefficient at the order lies in every prime, so it is nilpotent and hence zero.
  have hnil : IsNilpotent ((u : R⸨X⸩).coeff (u : R⸨X⸩).order) :=
    nilpotent_iff_mem_prime.2 fun J hJ ↦ (h ⟨J, hJ⟩).2 _ hlt
  exact ne_zero_of_coeff_ne_zero hn (coeff_order_eq_zero.1 hnil.eq_zero)

/-- **Naturality of the order.** For `φ : R →+* S`, the order of the image of `u` in `S⸨X⸩` is the
order of `u` composed with `Spec φ`. -/
theorem unitOrderLocallyConstant_map {S : Type*} [CommRing S] (φ : R →+* S) (u : R⸨X⸩ˣ) :
    unitOrderLocallyConstant S (Units.map ((mapRingHom φ : R⸨X⸩ →+* S⸨X⸩) : R⸨X⸩ →* S⸨X⸩) u) =
      .ofAdd ((unitOrderLocallyConstant R u).toAdd.comap ⟨comap φ, continuous_comap φ⟩) := by
  refine Multiplicative.toAdd.injective <| LocallyConstant.ext fun q ↦
    unitOrderLocallyConstant_apply_eq_iff.2 ?_
  simpa using unitOrderLocallyConstant_apply_eq_iff.1
    (rfl : (unitOrderLocallyConstant R u).toAdd (comap φ q) = _)

/-- **The units of order zero** are the units whose coefficients at negative exponents are nilpotent
and whose constant coefficient is a unit. -/
theorem mem_ker_unitOrderLocallyConstant_iff {u : R⸨X⸩ˣ} :
    u ∈ (unitOrderLocallyConstant R).ker ↔
      IsUnit ((u : R⸨X⸩).coeff 0) ∧ ∀ n < 0, IsNilpotent ((u : R⸨X⸩).coeff n) := by
  have h : u ∈ (unitOrderLocallyConstant R).ker ↔
      ∀ p, (unitOrderLocallyConstant R u).toAdd p = 0 := by
    rw [MonoidHom.mem_ker, ← toAdd_eq_zero, LocallyConstant.ext_iff]
    simp
  simp only [h, unitOrderLocallyConstant_apply_eq_iff, forall_and, nilpotent_iff_mem_prime]
  refine and_congr ⟨fun h ↦ ?_, fun h p hp ↦ p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp h)⟩
    ⟨fun h n hn J hJ ↦ h ⟨J, hJ⟩ n hn, fun h p n hn ↦ h n hn _ p.isPrime⟩
  by_contra hu
  obtain ⟨m, hm, hum⟩ := exists_max_ideal_of_mem_nonunits hu
  exact h ⟨m, hm.isPrime⟩ hum

/-- A unit power series has order zero. -/
@[simp]
theorem unitOrderLocallyConstant_map_ofPowerSeries (v : R⟦X⟧ˣ) :
    unitOrderLocallyConstant R (Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) v) = 1 := by
  refine MonoidHom.mem_ker.1 (mem_ker_unitOrderLocallyConstant_iff.2 ⟨?_, fun n hn ↦ ?_⟩)
  · simpa [PowerSeries.coeff_coe] using v.isUnit.map PowerSeries.constantCoeff
  · simp [PowerSeries.coeff_coe, hn]

end Order

/-! ### Locally constant powers of the variable -/

section Power

variable {R : Type*} [CommRing R]

variable (R) in
/-- **The unit `Xᶠ` of `R⸨X⸩`** for a locally constant function `f : Spec R → ℤ`, as a homomorphism
in `f`. It is the locally constant power of the unit `X` whose exponent is the pullback of `f` to
`Spec R⸨X⸩`. -/
noncomputable def unitXPow : Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ) →* R⸨X⸩ˣ :=
  MonoidHom.mk' (fun f ↦ (f.toAdd.comap ⟨comap (C : R →+* R⸨X⸩), continuous_comap _⟩ •
    Additive.ofMul (unitX : R⸨X⸩ˣ)).toMul) fun f g ↦ by
      simp only [toAdd_mul, ← LocallyConstant.comapAddMonoidHom_apply, map_add, add_smul, toMul_add]

private theorem unitXPow_apply (f : Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) :
    unitXPow R f = (f.toAdd.comap ⟨comap (C : R →+* R⸨X⸩), continuous_comap _⟩ •
      Additive.ofMul (unitX : R⸨X⸩ˣ)).toMul :=
  rfl

/-- The coefficient of `Xᶠ` at `n` is the idempotent of the clopen set `f⁻¹{n}`. -/
@[simp]
theorem coeff_unitXPow (f : Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) (n : ℤ) :
    (unitXPow R f : R⸨X⸩).coeff n = fiberIdempotent f.toAdd.isLocallyConstant n := by
  let c : C(PrimeSpectrum R⸨X⸩, PrimeSpectrum R) :=
    ⟨comap (C : R →+* R⸨X⸩), continuous_comap _⟩
  have hs : Set.range (f.toAdd.comap c) ⊆ f.toAdd.range_finite.toFinset := by
    rw [Set.Finite.coe_toFinset, LocallyConstant.coe_comap]
    exact Set.range_comp_subset_range _ _
  have h : (unitXPow R f : R⸨X⸩) = ∑ m ∈ f.toAdd.range_finite.toFinset,
      single m (fiberIdempotent f.toAdd.isLocallyConstant m) := by
    rw [unitXPow_apply, Units.val_locallyConstant_smul _ hs]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← map_fiberIdempotent_comap, toMul_ofMul, val_unitX_zpow, C_apply, single_mul_single,
      add_zero, one_mul]
  rw [h, coeff_sum]
  simp only [coeff_single, eq_comm (a := n), Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [eq_comm, fiberIdempotent_eq_zero_iff]
    simpa using hn

/-- For a constant function `f = n`, the unit `Xᶠ` is the power `Xⁿ`. -/
@[simp]
theorem unitXPow_const (n : ℤ) : unitXPow R (.ofAdd (.const _ n)) = unitX ^ n := by
  have h : (LocallyConstant.const (PrimeSpectrum R) n).comap
      ⟨comap (C : R →+* R⸨X⸩), continuous_comap _⟩ = .const _ n :=
    LocallyConstant.ext fun _ ↦ by simp
  rw [unitXPow_apply, toAdd_ofAdd, h, Units.const_locallyConstant_smul, toMul_zsmul, toMul_ofMul]

/-- The order of `Xᶠ` is `f`. -/
@[simp]
theorem unitOrderLocallyConstant_unitXPow
    (f : Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) :
    unitOrderLocallyConstant R (unitXPow R f) = f := by
  refine Multiplicative.toAdd.injective <| LocallyConstant.ext fun p ↦
    unitOrderLocallyConstant_apply_eq_iff.2 ?_
  simp only [coeff_unitXPow, fiberIdempotent_mem_iff]
  exact ⟨not_not.2 rfl, fun m hm ↦ hm.ne'⟩

/-- The order of `Xⁿ` is the constant function `n`. -/
@[simp]
theorem unitOrderLocallyConstant_unitX_zpow (n : ℤ) :
    unitOrderLocallyConstant R (unitX ^ n) = .ofAdd (.const _ n) := by
  rw [← unitXPow_const, unitOrderLocallyConstant_unitXPow]

/-- The order of the variable `X` is the constant function `1`. -/
@[simp]
theorem unitOrderLocallyConstant_unitX :
    unitOrderLocallyConstant R unitX = .ofAdd (.const _ 1) := by
  rw [← unitOrderLocallyConstant_unitX_zpow, zpow_one]

/-- **Naturality of `Xᶠ`.** For `φ : R →+* S`, the image of `Xᶠ` in `S⸨X⸩` is the power of `X` whose
exponent is `f` composed with `Spec φ`. -/
theorem map_unitXPow {S : Type*} [CommRing S] (φ : R →+* S)
    (f : Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) :
    Units.map ((mapRingHom φ : R⸨X⸩ →+* S⸨X⸩) : R⸨X⸩ →* S⸨X⸩) (unitXPow R f) =
      unitXPow S (.ofAdd (f.toAdd.comap ⟨comap φ, continuous_comap φ⟩)) := by
  refine Units.ext (HahnSeries.ext (funext fun n ↦ ?_))
  simp only [Units.coe_map, MonoidHom.coe_ofClass, coeff_mapRingHom, coeff_unitXPow,
    map_fiberIdempotent_comap, toAdd_ofAdd]

/-- The unit `Xᶠ` is a Laurent polynomial. -/
theorem unitXPow_mem_range_map_toLaurentSeries
    (f : Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) :
    unitXPow R f ∈ (Units.map (LaurentPolynomial.toLaurentSeries (R := R) :
      LaurentPolynomial R →* R⸨X⸩)).range := by
  have h (g : Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) :
      (unitXPow R g : R⸨X⸩) ∈ Set.range (LaurentPolynomial.toLaurentSeries (R := R)) := by
    refine (LaurentPolynomial.mem_range_toLaurentSeries_iff _).2
      (g.toAdd.range_finite.subset fun n hn ↦ ?_)
    rwa [mem_support, coeff_unitXPow, Ne, fiberIdempotent_eq_zero_iff, not_not] at hn
  exact exists_units_map_eq_of_mem_range LaurentPolynomial.toLaurentSeries_injective (h f)
    (map_inv (unitXPow R) f ▸ h f⁻¹)

end Power

/-! ### The units of `R[X⁻¹]` with constant term `1` -/

section Negative

variable {R : Type*} [Ring R]

variable (R) in
/-- The group of the units `w` of `R⸨X⸩` such that `w - 1` and `w⁻¹ - 1` lie in `X⁻¹R[X⁻¹]`. These
are the units of `R[X⁻¹]` with constant term `1`. -/
noncomputable def negativeUnits : Subgroup R⸨X⸩ˣ :=
  Submonoid.units
    { carrier := {f | f - 1 ∈ principalPartSubmodule R R 0}
      one_mem' := by simp
      mul_mem' {a b} ha hb := by
        rw [Set.mem_ofPred_eq, mul_sub_one_eq_add_add_mul]
        exact add_mem (add_mem ha hb) (principalPartSubmodule_monotone (by norm_num)
          (mul_mem_principalPartSubmodule ha hb)) }

/-- A unit `w` lies in `negativeUnits R` exactly when `w - 1` and `w⁻¹ - 1` lie in
`X⁻¹R[X⁻¹]`. -/
theorem mem_negativeUnits_iff {w : R⸨X⸩ˣ} :
    w ∈ negativeUnits R ↔ (w : R⸨X⸩) - 1 ∈ principalPartSubmodule R R 0 ∧
      ((w⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) - 1 ∈ principalPartSubmodule R R 0 :=
  Submonoid.mem_units_iff _ _

/-- **Naturality of `negativeUnits`.** For `φ : R →+* S`, the image of `negativeUnits R` in `S⸨X⸩ˣ`
is contained in `negativeUnits S`. -/
theorem negativeUnits_le_comap_map {S : Type*} [Ring S] (φ : R →+* S) :
    negativeUnits R ≤ (negativeUnits S).comap
      (Units.map ((mapRingHom φ : R⸨X⸩ →+* S⸨X⸩) : R⸨X⸩ →* S⸨X⸩)) := by
  refine fun w hw ↦ Subgroup.mem_comap.2 (mem_negativeUnits_iff.2 ⟨?_, ?_⟩)
  all_goals rw [mem_negativeUnits_iff] at hw
  · simpa using mapRingHom_mem_principalPartSubmodule (l := S) φ hw.1
  · simpa [← map_inv] using mapRingHom_mem_principalPartSubmodule (l := S) φ hw.2

private theorem coeff_zero_of_sub_one_mem {f : R⸨X⸩} (hf : f - 1 ∈ principalPartSubmodule R R 0) :
    f.coeff 0 = 1 := by
  simpa [sub_eq_zero] using coeff_eq_zero_of_mem_principalPartSubmodule hf le_rfl

/-- Over a reduced ring the group `negativeUnits R` is trivial. -/
theorem negativeUnits_eq_bot [IsReduced R] : negativeUnits R = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun w hw ↦ ?_
  rw [mem_negativeUnits_iff] at hw
  nontriviality R
  -- Let `a` be the lowest coefficient of `w`, and compare lowest coefficients in `w (w⁻¹ a) = a`.
  set a : R := (w : R⸨X⸩).leadingCoeff with ha
  set y : R⸨X⸩ := ((w⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) * single 0 a with hy
  have hc (n : ℤ) : y.coeff n = ((w⁻¹ : R⸨X⸩ˣ) : R⸨X⸩).coeff n * a := coeff_mul_single_zero
  have ha0 : a ≠ 0 := leadingCoeff_ne_zero.2 w.ne_zero
  have hy0 : y.coeff 0 ≠ 0 := by rwa [hc, coeff_zero_of_sub_one_mem hw.2, one_mul]
  have hyo := order_le_of_coeff_ne_zero hy0
  have hw0 : 0 ≤ (w : R⸨X⸩).order := by
    by_contra! hlt
    have h := coeff_mul_order_add_order (w : R⸨X⸩) y
    rw [hy, Units.mul_inv_cancel_left, ← hy, coeff_single_of_ne (by omega), ← ha,
      leadingCoeff_eq, hc] at h
    refine coeff_order_eq_zero.not.2 (ne_zero_of_coeff_ne_zero hy0) ?_
    rw [hc]
    refine IsReduced.eq_zero _ ⟨2, ?_⟩
    rw [sq, mul_assoc, ← h, mul_zero]
  refine Units.ext (sub_eq_zero.1 ?_)
  refine Submodule.disjoint_def.1 (disjoint_lattice_principalPartSubmodule (R := R) 0) _
    (mem_lattice_iff.2 fun n hn ↦ ?_) hw.1
  rw [coeff_sub, coeff_eq_zero_of_lt_order (hn.trans_le hw0), Units.val_one, coeff_one,
    ite_eq_right hn.ne, sub_zero]

/-- The only unit power series in `negativeUnits R` is `1`. -/
theorem disjoint_negativeUnits_range_map_ofPowerSeries :
    Disjoint (negativeUnits R) (Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩)).range := by
  refine Subgroup.disjoint_def.2 ?_
  rintro _ hw ⟨v, rfl⟩
  rw [mem_negativeUnits_iff] at hw
  refine Units.ext (sub_eq_zero.1 ?_)
  refine Submodule.disjoint_def.1 (disjoint_lattice_principalPartSubmodule (R := R) 0) _
    (mem_lattice_iff.2 fun n hn ↦ ?_) hw.1
  simp [PowerSeries.coeff_coe, hn, coeff_one, hn.ne]

/-- The elements of `negativeUnits R` are Laurent polynomials. -/
theorem negativeUnits_le_range_map_toLaurentSeries :
    negativeUnits R ≤ (Units.map (LaurentPolynomial.toLaurentSeries (R := R) :
      LaurentPolynomial R →* R⸨X⸩)).range := by
  have key {f : R⸨X⸩} (hf : f - 1 ∈ principalPartSubmodule R R 0) :
      f ∈ Set.range (LaurentPolynomial.toLaurentSeries (R := R)) := by
    refine (LaurentPolynomial.mem_range_toLaurentSeries_iff f).2 ?_
    refine (_root_.LaurentSeries.finite_support_truncLT 1 f).subset fun n hn ↦ ?_
    have hn1 : n < 1 := by
      by_contra! h
      have := coeff_eq_zero_of_mem_principalPartSubmodule hf (by omega : (0 : ℤ) ≤ n)
      rw [coeff_sub, coeff_one, ite_eq_right (by omega), sub_zero] at this
      exact hn this
    rwa [Function.mem_support, coeff_truncLT_of_lt hn1]
  exact fun w hw ↦ exists_units_map_eq_of_mem_range LaurentPolynomial.toLaurentSeries_injective
    (key (mem_negativeUnits_iff.1 hw).1) (key (mem_negativeUnits_iff.1 hw).2)

/-- A nilpotent principal part `ν` gives the element `1 - ν` of `negativeUnits R`. -/
theorem exists_mem_negativeUnits_val_eq_one_sub {ν : R⸨X⸩} (hν : IsNilpotent ν)
    (hν' : ν ∈ principalPartSubmodule R R 0) : ∃ w ∈ negativeUnits R, (w : R⸨X⸩) = 1 - ν := by
  obtain ⟨d, hd⟩ := hν
  have hpp (i : ℕ) : ν ^ (i + 1) ∈ principalPartSubmodule R R 0 := by
    induction i with
    | zero => simpa using hν'
    | succ i ih =>
      rw [pow_succ]
      exact principalPartSubmodule_monotone (by norm_num) (mul_mem_principalPartSubmodule ih hν')
  -- The inverse of `1 - ν` is the finite geometric series.
  have hd' : 1 - ν ^ (d + 1) = 1 := by rw [pow_succ, hd, zero_mul, sub_zero]
  refine ⟨⟨_, _, (mul_neg_geom_sum ν (d + 1)).trans hd', (geom_sum_mul_neg ν (d + 1)).trans hd'⟩,
    mem_negativeUnits_iff.2 ⟨?_, ?_⟩, rfl⟩
  · simpa using hν'
  · simpa [Finset.sum_range_succ'] using Submodule.sum_mem _ fun i _ ↦ hpp i

end Negative

/-! ### The units of order zero -/

section OrderZero

variable {R : Type*} [CommRing R]

/-- The elements of `negativeUnits R` have order zero. -/
theorem negativeUnits_le_ker_unitOrderLocallyConstant :
    negativeUnits R ≤ (unitOrderLocallyConstant R).ker := by
  refine fun w hw ↦ MonoidHom.mem_ker.2 <| Multiplicative.toAdd.injective <|
    LocallyConstant.ext fun p ↦ ?_
  -- The constant coefficients of `w` and `w⁻¹` are `1`, so both have order at most `0` at `p`.
  have key {v : R⸨X⸩ˣ} (hv : (v : R⸨X⸩) - 1 ∈ principalPartSubmodule R R 0) : orderAt v p ≤ 0 :=
    orderAt_le_iff.2 ⟨0, le_rfl, by
      rw [coeff_zero_of_sub_one_mem hv]
      exact p.isPrime.one_notMem⟩
  rw [mem_negativeUnits_iff] at hw
  rw [toAdd_unitOrderLocallyConstant_apply]
  exact le_antisymm (key hw.1) (neg_nonpos.1 (orderAt_inv w p ▸ key hw.2))

/-- The order of an element of `negativeUnits R` is zero. -/
@[simp]
theorem unitOrderLocallyConstant_coe_negativeUnits (w : negativeUnits R) :
    unitOrderLocallyConstant R (w : R⸨X⸩ˣ) = 1 :=
  MonoidHom.mem_ker.1 (negativeUnits_le_ker_unitOrderLocallyConstant w.property)

/-- One step of the approximation: if the constant coefficient of a series `f` is a unit and its
coefficients at negative exponents lie in a nilpotent ideal `I`, then multiplication by an element
of `negativeUnits R` moves the latter into `I * I`. -/
private theorem exists_mem_negativeUnits_truncLT_mul_mem {I : Ideal R} (hI : IsNilpotent I)
    {f : R⸨X⸩} (h0 : IsUnit (f.coeff 0)) (hf : truncLT 0 f ∈ coeffIdeal I) :
    ∃ w ∈ negativeUnits R, truncLT 0 ((w : R⸨X⸩) * f) ∈ coeffIdeal (I * I) := by
  obtain ⟨q, hq⟩ := _root_.LaurentSeries.exists_units_ofPowerSeries_eq_sub_truncLT_zero h0
  set ν : R⸨X⸩ := truncLT 0 f
  set r : R⸨X⸩ := ofPowerSeries ℤ R ((q⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hqr : ofPowerSeries ℤ R (q : R⟦X⟧) * r = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hν' : truncLT 0 (r * ν) ∈ coeffIdeal I :=
    truncLT_mem_coeffIdeal 0 (Ideal.mul_mem_left _ _ hf)
  obtain ⟨d, hd⟩ := isNilpotent_coeffIdeal (Γ := ℤ) hI
  obtain ⟨w, hw, hwν⟩ := exists_mem_negativeUnits_val_eq_one_sub
    ⟨d, by simpa [hd] using Ideal.pow_mem_pow hν' d⟩ (truncLT_mem_principalPartSubmodule 0 _)
  refine ⟨w, hw, truncLT_mem_coeffIdeal_iff.2 fun n hn ↦ ?_⟩
  -- Up to a power series, `w * f` is `-ν' * ν` for the negative part `ν'` of `r * ν`.
  have hwf : (w : R⸨X⸩) * f = ofPowerSeries ℤ R (q : R⟦X⟧) +
      ofPowerSeries ℤ R (q : R⟦X⟧) * (r * ν - truncLT 0 (r * ν)) - truncLT 0 (r * ν) * ν := by
    rw [hwν]
    linear_combination (truncLT 0 (r * ν) - 1) * hq - ν * hqr
  obtain ⟨s, hs⟩ := _root_.LaurentSeries.sub_truncLT_zero_mem_range_ofPowerSeries (r * ν)
  rw [hwf, ← hs, ← map_mul, ← map_add, coeff_sub,
    mem_range_ofPowerSeries_iff.1 (Set.mem_range_self _) n hn, zero_sub]
  exact neg_mem (mem_coeffIdeal_iff.1 (coeffIdeal_mul_le I I (Ideal.mul_mem_mul hν' hf)) n)

/-- **Units of order zero.** A unit of `R⸨X⸩` of order zero is the product of an element of
`negativeUnits R` and a unit power series. -/
theorem exists_mem_negativeUnits_mul_eq {u : R⸨X⸩ˣ} (hu : u ∈ (unitOrderLocallyConstant R).ker) :
    ∃ w ∈ negativeUnits R, ∃ v : R⟦X⟧ˣ,
      w * Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) v = u := by
  -- The coefficients of `u` at negative exponents generate a nilpotent ideal `I`.
  let I : Ideal R := Ideal.span ((truncLT 0 (u : R⸨X⸩)).coeff '' (truncLT 0 (u : R⸨X⸩)).support)
  have hfin := (_root_.LaurentSeries.finite_support_truncLT 0 (u : R⸨X⸩)).image
    (truncLT 0 (u : R⸨X⸩)).coeff
  have hI : IsNilpotent I := by
    refine (Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span hfin)).2
      (Ideal.span_le.2 ?_)
    rintro _ ⟨n, hn, rfl⟩
    have hn0 : n < 0 := not_le.1 fun h ↦ hn (coeff_truncLT_of_le h _)
    rw [coeff_truncLT_of_lt hn0]
    exact mem_nilradical.2 ((mem_ker_unitOrderLocallyConstant_iff.1 hu).2 n hn0)
  have huI : truncLT 0 (u : R⸨X⸩) ∈ coeffIdeal I := mem_coeffIdeal_iff.2 fun n ↦ by
    by_cases hn : n ∈ (truncLT 0 (u : R⸨X⸩)).support
    · exact Ideal.subset_span ⟨n, hn, rfl⟩
    · rw [Function.notMem_support.1 hn]
      exact zero_mem _
  -- Repeated approximation moves the coefficients into every power of `I`.
  have key (d : ℕ) : ∃ w ∈ negativeUnits R,
      truncLT 0 ((w * u : R⸨X⸩ˣ) : R⸨X⸩) ∈ coeffIdeal (I ^ (d + 1)) := by
    induction d with
    | zero => exact ⟨1, one_mem _, by simpa using huI⟩
    | succ d ih =>
      obtain ⟨w, hw, h⟩ := ih
      have hker := mul_mem (negativeUnits_le_ker_unitOrderLocallyConstant hw) hu
      obtain ⟨w', hw', h'⟩ := exists_mem_negativeUnits_truncLT_mul_mem
        (hI.pow_succ d) (mem_ker_unitOrderLocallyConstant_iff.1 hker).1 h
      refine ⟨w' * w, mul_mem hw' hw, ?_⟩
      rw [mul_assoc, Units.val_mul]
      refine coeffIdeal_mono ?_ h'
      rw [← pow_add]
      exact Ideal.pow_le_pow_right (by omega)
  obtain ⟨d, hd⟩ := hI
  obtain ⟨w, hw, h⟩ := key d
  rw [pow_succ, hd, zero_mul, Ideal.zero_eq_bot, coeffIdeal_bot, Ideal.mem_bot] at h
  have hker := mul_mem (negativeUnits_le_ker_unitOrderLocallyConstant hw) hu
  obtain ⟨v, hv⟩ := _root_.LaurentSeries.exists_units_ofPowerSeries_eq_sub_truncLT_zero
    (mem_ker_unitOrderLocallyConstant_iff.1 hker).1
  rw [h, sub_zero] at hv
  exact ⟨w⁻¹, inv_mem hw, v, inv_mul_eq_iff_eq_mul.2 (Units.ext hv)⟩

end OrderZero

/-! ### The decomposition -/

section Decomposition

variable {R : Type*} [CommRing R]

/-- The units of order zero are the direct product of `negativeUnits R` and `R⟦X⟧ˣ`. -/
private noncomputable def kerUnitOrderMulEquiv :
    negativeUnits R × R⟦X⟧ˣ ≃* (unitOrderLocallyConstant R).ker :=
  let φ := (negativeUnits R).subtype.noncommCoprod
    (Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩)) fun _ _ ↦ Commute.all _ _
  MulEquiv.ofBijective (φ.codRestrict _ fun x ↦ MonoidHom.mem_ker.2 (by simp [φ])) <| by
    refine ⟨(MonoidHom.injective_codRestrict _ _ _).2 ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · exact (MonoidHom.noncommCoprod_injective _ _ _).2 ⟨Subgroup.subtype_injective _,
        Units.map_injective ofPowerSeries_injective, by
          simpa using disjoint_negativeUnits_range_map_ofPowerSeries⟩
    · obtain ⟨w, hw, v, h⟩ := exists_mem_negativeUnits_mul_eq hu
      exact ⟨(⟨w, hw⟩, v), Subtype.ext h⟩

private theorem coe_kerUnitOrderMulEquiv (x : negativeUnits R × R⟦X⟧ˣ) :
    (kerUnitOrderMulEquiv x : R⸨X⸩ˣ) =
      x.1 * Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) x.2 :=
  rfl

variable (R) in
/-- **The units of `R⸨X⸩`.** Every unit of `R⸨X⸩` is uniquely `Xᶠ w v` for a locally constant
function `f : Spec R → ℤ`, an element `w` of `negativeUnits R` and a unit `v` of `R⟦X⟧`. -/
noncomputable def unitsMulEquiv :
    Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ) × negativeUnits R × R⟦X⟧ˣ ≃* R⸨X⸩ˣ :=
  MulEquiv.prodComm.trans <| (kerUnitOrderMulEquiv.prodCongr (.refl _)).trans
    ((unitOrderLocallyConstant R).mulEquivKerProdOfRightInverse (unitXPow R)
      unitOrderLocallyConstant_unitXPow fun _ _ ↦ Commute.all _ _).symm

/-- The decomposition sends `(f, w, v)` to `Xᶠ w v`. -/
@[simp]
theorem unitsMulEquiv_apply
    (x : Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ) × negativeUnits R × R⟦X⟧ˣ) :
    unitsMulEquiv R x =
      unitXPow R x.1 * (x.2.1 * Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) x.2.2) := by
  simp [unitsMulEquiv, MulEquiv.prodCongr, coe_kerUnitOrderMulEquiv, mul_comm]

/-- The first component of a unit is its order. -/
@[simp]
theorem unitsMulEquiv_symm_apply_fst (u : R⸨X⸩ˣ) :
    ((unitsMulEquiv R).symm u).1 = unitOrderLocallyConstant R u := by
  obtain ⟨⟨f, w, v⟩, rfl⟩ := (unitsMulEquiv R).surjective u
  rw [MulEquiv.symm_apply_apply, unitsMulEquiv_apply]
  simp

/-- **Naturality of the decomposition.** A homomorphism `φ : R →+* S` acts on the three components
of a unit of `R⸨X⸩` separately. -/
theorem map_unitsMulEquiv {S : Type*} [CommRing S] (φ : R →+* S)
    (x : Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ) × negativeUnits R × R⟦X⟧ˣ) :
    Units.map ((mapRingHom φ : R⸨X⸩ →+* S⸨X⸩) : R⸨X⸩ →* S⸨X⸩) (unitsMulEquiv R x) =
      unitsMulEquiv S (.ofAdd (x.1.toAdd.comap ⟨comap φ, continuous_comap φ⟩),
        ⟨_, negativeUnits_le_comap_map φ x.2.1.property⟩,
        Units.map (PowerSeries.map φ : R⟦X⟧ →* S⟦X⟧) x.2.2) := by
  simp only [unitsMulEquiv_apply, map_mul, map_unitXPow]
  congr 2
  exact Units.ext (by simp [mapRingHom_apply, map_ofPowerSeries])

end Decomposition

end TauCeti.LaurentSeries
