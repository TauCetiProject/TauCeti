/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.RingTheory.DiscreteValuationRing.AbsoluteValue
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.FixedSubgroup.Lang
import TauCeti.RingTheory.DiscreteValuationRing.CosetSum
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

/-!
# The field fixed by a Frobenius lift on a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K`, let `φ` be an endomorphism of `R` that
fixes a uniformizer `π`, and extend it to `K`. The elements of `R` fixed by `φ` form a discrete
valuation ring with uniformizer `π`, whose fraction field is the field `K^φ` of fixed elements of
`K`. Suppose moreover that the residue field of `R` is algebraically closed, that `φ` induces the
`q`-th power map on it, for a power `q` of a prime number, and that `x ↦ x - φ x` is
surjective on `R`. Then the residue field of `R^φ` has `q` elements.

For example, if `R` is the completion of the maximal unramified extension of the ring of integers of
a local field `E`, and `φ` is the `r`-th power of its Frobenius automorphism, then `K^φ` is the
unramified extension of `E` of degree `r`.

`R^φ` is given as a valuation subring of `K^φ`.

## Main definitions

* `TauCeti.IsDiscreteValuationRing.fixedValuationSubring`: the valuation subring `R^φ` of `K^φ`.

## Main results

* `TauCeti.IsDiscreteValuationRing.isDiscreteValuationRing_fixedValuationSubring`: it is a discrete
  valuation ring.
* `TauCeti.IsDiscreteValuationRing.natCard_residueField_fixedValuationSubring`: its residue field
  has `q` elements.
* `TauCeti.IsDiscreteValuationRing.exists_unit_iterate_eq_neg`: a unit `v` with `φ^[k] v = -v`, if
  `x ↦ x - φ^[m] x` is surjective on `R` for a multiple `m` of `2 * k`.
* `TauCeti.IsDiscreteValuationRing.tsum_fixedValuationSubring_quotient_out`: scaling a sum over
  `K^φ ⧸ R^φ` by a nonzero element `a` of `K^φ` multiplies it by the absolute value of `a`.
* `TauCeti.IsDiscreteValuationRing.tsum_fixedValuationSubring_pow_quotient_out`: the same for the
  field fixed by a power of `φ`.

## References

* J.-P. Serre, *Local Fields*, Chapter XIII, §5.
-/

public section

open IsLocalRing
open scoped ENNReal

namespace TauCeti.IsDiscreteValuationRing

/-- A multiplicative map from a field to `ℝ≥0∞` commutes with integral powers. -/
private theorem map_zpow_ennreal {K : Type*} [Field K] (N : K →*₀ ℝ≥0∞) {x : K} (hx : x ≠ 0)
    (k : ℤ) : N (x ^ k) = N x ^ k := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp
  · rw [zpow_neg, zpow_natCast, ENNReal.zpow_neg, zpow_natCast, ← map_pow]
    exact ENNReal.eq_inv_of_mul_eq_one_left (by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero n hx), map_one])

/-- If `r` divides `n` and the map `x ↦ x - φ^[n] x` is surjective, then so is `x ↦ x - φ^[r] x`. -/
private theorem surjective_sub_iterate_of_dvd {A : Type*} [CommRing A] (φ : A →+* A) {r n : ℕ}
    (hr : r ∣ n) (h : Function.Surjective fun x ↦ x - φ^[n] x) :
    Function.Surjective fun x ↦ x - φ^[r] x := by
  obtain ⟨m, rfl⟩ := hr
  let F : Multiplicative A →* Multiplicative A := AddMonoidHom.toMultiplicative (φ ^ r : A →+* A)
  have hF (k : ℕ) (x : A) : (⇑F)^[k] (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd ((φ^[r])^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ← RingHom.coe_pow φ r]
      rfl
  have key := F.surjective_commutatorMap_of_iterate m fun a ↦ by
    obtain ⟨x, hx⟩ := h (Multiplicative.toAdd a)
    refine ⟨Multiplicative.ofAdd x, ?_⟩
    rw [MonoidHom.commutatorMap_apply, hF, ← Function.iterate_mul]
    exact congrArg Multiplicative.ofAdd hx
  intro a
  obtain ⟨x, hx⟩ := key (Multiplicative.ofAdd a)
  refine ⟨Multiplicative.toAdd x, ?_⟩
  have := congrArg Multiplicative.toAdd hx
  rw [MonoidHom.commutatorMap_apply] at this
  rw [← RingHom.coe_pow]
  exact this

section ResidueMap

variable {R : Type*} [CommRing R] [IsLocalRing R] {φ : R →+* R} {q : ℕ}
  (hres : ∀ x, residue R (φ x) = residue R x ^ q)
include hres

/-- If `φ` induces the `q`-th power map on the residue field, then `φ^[r]` induces the `q ^ r`-th
power map. -/
theorem residue_iterate_eq_pow (r : ℕ) (x : R) : residue R (φ^[r] x) = residue R x ^ q ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', hres, ih, ← pow_mul, ← pow_succ]

/-- If `φ` induces the `q`-th power map on the residue field and `x ↦ x - φ^[m] x` is surjective,
then `1 < q`. -/
private theorem one_lt_of_residue_map_eq_pow {m : ℕ}
    (hadd : Function.Surjective fun x ↦ x - φ^[m] x) : 1 < q := by
  by_contra h
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  · simpa using hres 0
  · obtain ⟨x, hx⟩ := hadd 1
    simpa [residue_iterate_eq_pow hres] using congrArg (residue R) hx

variable [IsAlgClosed (ResidueField R)]

omit hres in
/-- If the residue field is algebraically closed and `φ` induces the `p ^ n`-th power map on it, for
a prime number `p` and `n ≠ 0`, then the residue field has characteristic `p`. Otherwise it would
contain a primitive `p`-th root of unity, with the same image under the power map as `1`. -/
private theorem charP_residueField_of_residue_map_eq_pow {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : n ≠ 0) (hres : ∀ x, residue R (φ x) = residue R x ^ p ^ n) :
    CharP (ResidueField R) p := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 (by_contra fun h ↦ ?_)
  have : NeZero (p : ResidueField R) := ⟨h⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (ResidueField R) p
  obtain ⟨z, rfl⟩ := residue_surjective ζ
  have h1 : residue R (φ (z - 1)) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [map_sub, map_one, map_sub, hres, map_one, pow_succ', pow_mul, hζ.pow_eq_one, one_pow,
      sub_self]
  rw [hres, map_sub, map_one] at h1
  exact hζ.ne_one (Fact.out : p.Prime).one_lt (sub_eq_zero.1
    ((pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).1 h1))

/-- **Units with `φ^[k] v = -v`.** Let `φ` fix an element `π` that generates the maximal ideal of a
local ring `R` with algebraically closed residue field, and induce the `q`-th power map on this
field. If `x ↦ x - φ^[m] x` is surjective on `R` for a multiple `m` of `2 * k`, then `φ^[k] v = -v`
for some unit `v`. -/
theorem exists_unit_iterate_eq_neg {π : R} (hπ : maximalIdeal R = Ideal.span {π}) (hφπ : φ π = π)
    {k m : ℕ} (hkm : 2 * k ∣ m) (hadd : Function.Surjective fun x ↦ x - φ^[m] x) :
    ∃ v : Rˣ, φ^[k] v = -v := by
  have hadd₂ := surjective_sub_iterate_of_dvd φ hkm hadd
  have hk : k ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hadd₂ 1
    simp at hx
  have hq : 1 < q ^ k := one_lt_pow₀ (one_lt_of_residue_map_eq_pow hres hadd) hk
  -- a solution in the residue field
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ResidueField R) (Nat.sub_pos_of_lt hq)
  obtain ⟨z, rfl⟩ := residue_surjective z
  have hz₀ : residue R z ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.sub_pos_of_lt hq).ne'] at hz
    exact one_ne_zero (neg_eq_zero.1 hz.symm)
  have hc : φ^[k] z + z ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_add, residue_iterate_eq_pow hres, ← Nat.sub_add_cancel hq.le,
      pow_succ, hz, neg_one_mul, neg_add_cancel]
  rw [hπ, Ideal.mem_span_singleton] at hc
  -- correct the lift `z` by a multiple of `π`
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hadd₂ (-c)
  have hunit : IsUnit (z + π * (d - φ^[k] d)) := by
    rw [← residue_ne_zero_iff_isUnit, map_add, map_mul, (residue_eq_zero_iff π).2
      (hπ ▸ Ideal.mem_span_singleton_self π), zero_mul, add_zero]
    exact hz₀
  refine ⟨hunit.unit, ?_⟩
  have hπk : φ^[k] π = π := Function.iterate_fixed hφπ k
  dsimp only at hd
  rw [two_mul, Function.iterate_add_apply] at hd
  rw [IsUnit.unit_spec]
  rw [← RingHom.coe_pow] at hc hd hπk ⊢
  rw [map_add, map_mul, map_sub, hπk]
  linear_combination hc + π * hd

end ResidueMap

variable (R : Type*) {K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The elements of `R` fixed by an endomorphism `φK` of its fraction field `K`, as a valuation
subring of the field of fixed elements of `K`. -/
noncomputable def fixedValuationSubring (φK : K →+* K) :
    ValuationSubring (φK.eqLocusField (RingHom.id K)) :=
  ((IsDiscreteValuationRing.maximalIdeal R).valuation K).valuationSubring.comap (Subfield.subtype _)

variable {R}

/-- A fixed element of `K` lies in `R^φ` exactly when it comes from `R`. -/
@[simp]
theorem mem_fixedValuationSubring {φK : K →+* K} {x : φK.eqLocusField (RingHom.id K)} :
    x ∈ fixedValuationSubring R φK ↔ (x : K) ∈ (algebraMap R K).range := by
  rw [mem_range_algebraMap_iff_valuation_le_one]
  exact Iff.rfl

variable {φ : R →+* R} {φK : K →+* K} (hφ : ∀ x, φK (algebraMap R K x) = algebraMap R K (φ x))
include hφ

/-- An element of `R` fixed by `φ` comes from `R^φ`. -/
private theorem exists_fixedValuationSubring_eq {x : R} (hx : φ x = x) :
    ∃ y : fixedValuationSubring R φK, ((y : φK.eqLocusField (RingHom.id K)) : K) =
      algebraMap R K x :=
  ⟨⟨⟨algebraMap R K x, by simp [RingHom.mem_eqLocusField, hφ, hx]⟩,
    mem_fixedValuationSubring.2 ⟨x, rfl⟩⟩, rfl⟩

omit hφ in
/-- An element of `R^φ` comes from `R`. -/
private theorem exists_eq_algebraMap (y : fixedValuationSubring R φK) :
    ∃ x : R, algebraMap R K x = ((y : φK.eqLocusField (RingHom.id K)) : K) :=
  mem_fixedValuationSubring.1 y.property

/-- An element of `R^φ` is a unit exactly when it is a unit in `R`. -/
private theorem isUnit_fixedValuationSubring_iff {y : fixedValuationSubring R φK} {x : R}
    (hxy : algebraMap R K x = ((y : φK.eqLocusField (RingHom.id K)) : K)) :
    IsUnit y ↔ IsUnit x := by
  have hinj := IsFractionRing.injective R K
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := exists_eq_algebraMap (↑u⁻¹ : fixedValuationSubring R φK)
    refine IsUnit.of_mul_eq_one z (hinj ?_)
    rw [map_mul, hxy, hz, map_one]
    exact_mod_cast congrArg (fun w : fixedValuationSubring R φK ↦
      ((w : φK.eqLocusField (RingHom.id K)) : K)) u.mul_inv
  · rintro ⟨u, rfl⟩
    have hu : φ u = u := hinj <| by
      rw [← hφ, hxy]
      exact (y : φK.eqLocusField (RingHom.id K)).property
    have hu' : φ ↑u⁻¹ = ↑u⁻¹ := by
      have h := congrArg φ u.mul_inv
      rw [map_mul, hu, map_one] at h
      exact (Units.inv_eq_of_mul_eq_one_right h).symm
    obtain ⟨z, hz⟩ := exists_fixedValuationSubring_eq hφ hu'
    refine IsUnit.of_mul_eq_one z (Subtype.ext (Subtype.ext ?_))
    change ((y : φK.eqLocusField (RingHom.id K)) : K) * _ = 1
    rw [hz, ← hxy, ← map_mul, Units.mul_inv, map_one]

variable {π : R} (hπ : Irreducible π) (hφπ : φ π = π)
include hπ hφπ

/-- If `x ↦ x - φ^[n] x` is surjective on `R`, then it is surjective on `K`, for the extension of
`φ` to `K`. -/
theorem surjective_sub_iterate_fractionRing {n : ℕ}
    (hadd : Function.Surjective fun x : R ↦ x - φ^[n] x) :
    Function.Surjective fun x : K ↦ x - φK^[n] x := by
  intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) hπ
  obtain ⟨y, hy⟩ := hadd (↑u⁻¹ * a)
  have hiter (x : R) : φK^[n] (algebraMap R K x) = algebraMap R K (φ^[n] x) :=
    (Function.Semiconj.iterate_right (f := algebraMap R K) (fun x ↦ (hφ x).symm) n x).symm
  have hπn : φ^[n] π = π := Function.iterate_fixed hφπ n
  have hπ₀ : algebraMap R K π ≠ 0 := by simpa using hπ.ne_zero
  refine ⟨algebraMap R K y / algebraMap R K π ^ k, ?_⟩
  simp only [← RingHom.coe_pow] at hiter hπn hy ⊢
  rw [map_div₀, map_pow, hiter, hiter, hπn, ← sub_div, ← map_sub, hy, map_mul, map_mul, map_pow]
  have hu : algebraMap R K ↑u⁻¹ * algebraMap R K u = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hu₀ : algebraMap R K u ≠ 0 := right_ne_zero_of_mul_eq_one hu
  field_simp
  linear_combination algebraMap R K a * hu

/-- An absolute value that is trivial on the units of `R` is invariant under `φ`. -/
theorem absoluteValue_map_eq {N : K →*₀ ℝ≥0∞} (hN : ∀ u : Rˣ, N (algebraMap R K u) = 1) (x : K) :
    N (φK x) = N x := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [map_zero]
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  have h (u : Rˣ) : N (u • algebraMap R K π ^ k) = N (algebraMap R K π ^ k) := by
    rw [Units.smul_def, Algebra.smul_def, map_mul, hN, one_mul]
  have h' : φK (u • algebraMap R K π ^ k) = Units.map (φ : R →* R) u • algebraMap R K π ^ k := by
    rw [Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, map_zpow₀, hφ,
      hφ, hφπ]
    rfl
  rw [h', h, h]

/-- Every nonzero element of `K^φ` is a power of `π` times a unit of `R`. In `R^φ`, the exponent is
a natural number and the unit is a unit of `R^φ`. -/
private theorem exists_irreducible_fixedValuationSubring :
    ∃ p : fixedValuationSubring R φK, Irreducible p ∧
      ((p : φK.eqLocusField (RingHom.id K)) : K) = algebraMap R K π ∧
      ∀ {y : fixedValuationSubring R φK}, y ≠ 0 → ∃ n : ℕ, Associated (p ^ n) y := by
  have hinj := IsFractionRing.injective R K
  obtain ⟨p, hp⟩ := exists_fixedValuationSubring_eq hφ hφπ
  have hfac {y : fixedValuationSubring R φK} (hy : y ≠ 0) : ∃ n : ℕ, Associated (p ^ n) y := by
    obtain ⟨x, hx⟩ := exists_eq_algebraMap y
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy (Subtype.ext (Subtype.ext (by simpa using hx.symm)))
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
    have hu : φ u = u := by
      have h : φ (u * π ^ n) = u * π ^ n := hinj <| by
        rw [← hφ, hx]
        exact (y : φK.eqLocusField (RingHom.id K)).property
      rw [map_mul, map_pow, hφπ] at h
      exact mul_right_cancel₀ (pow_ne_zero n hπ.ne_zero) h
    obtain ⟨z, hz⟩ := exists_fixedValuationSubring_eq hφ hu
    refine ⟨n, ((isUnit_fixedValuationSubring_iff hφ hz.symm).2 u.isUnit).unit,
      Subtype.ext (Subtype.ext ?_)⟩
    change ((p : φK.eqLocusField (RingHom.id K)) : K) ^ n * ((z : _) : K) = _
    rw [hp, hz, ← hx, map_mul, map_pow, mul_comm]
  refine ⟨p, ⟨fun h ↦ hπ.not_isUnit ((isUnit_fixedValuationSubring_iff hφ hp.symm).1 h),
    fun a b hab ↦ ?_⟩, hp, hfac⟩
  obtain ⟨a', ha⟩ := exists_eq_algebraMap a
  obtain ⟨b', hb⟩ := exists_eq_algebraMap b
  have h : π = a' * b' := hinj <| by
    rw [map_mul, ha, hb, ← hp, hab]
    rfl
  exact (hπ.isUnit_or_isUnit h).imp (isUnit_fixedValuationSubring_iff hφ ha).2
    (isUnit_fixedValuationSubring_iff hφ hb).2

/-- The elements of a discrete valuation ring fixed by an endomorphism that fixes a uniformizer form
a discrete valuation ring. -/
theorem isDiscreteValuationRing_fixedValuationSubring :
    IsDiscreteValuationRing (fixedValuationSubring R φK) := by
  obtain ⟨p, hp, -, h⟩ := exists_irreducible_fixedValuationSubring hφ hπ hφπ
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p, hp, h⟩

section Residue

variable [IsAlgClosed (ResidueField R)] (p : ℕ) [Fact p.Prime] {n : ℕ}
  (hres : ∀ x, residue R (φ x) = residue R x ^ p ^ n)
  (hadd : Function.Surjective fun x ↦ x - φ x)
include hres hadd

/-- **The residue field of the fixed ring.** Suppose that the residue field of `R` is algebraically
closed, that `φ` induces the `p ^ n`-th power map on it, for a prime number `p`, and that
`x ↦ x - φ x` is surjective on `R`. Then the residue field of `R^φ` has `p ^ n` elements. -/
theorem natCard_residueField_fixedValuationSubring :
    Nat.card (ResidueField (fixedValuationSubring R φK)) = p ^ n := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact (one_lt_of_residue_map_eq_pow hres (m := 1) hadd).ne' (pow_zero p)
  have := charP_residueField_of_residue_map_eq_pow hn hres
  have hinj := IsFractionRing.injective R K
  choose x hx using exists_eq_algebraMap (R := R) (φK := φK)
  let j : fixedValuationSubring R φK →+* R :=
    { toFun := x
      map_one' := hinj (by rw [hx, map_one]; rfl)
      map_mul' := fun a b ↦ hinj (by rw [map_mul, hx, hx, hx]; rfl)
      map_zero' := hinj (by rw [hx, map_zero]; rfl)
      map_add' := fun a b ↦ hinj (by rw [map_add, hx, hx, hx]; rfl) }
  have hj (y) : algebraMap R K (j y) = ((y : φK.eqLocusField (RingHom.id K)) : K) := hx y
  have hjφ (y) : φ (j y) = j y := hinj <| by
    rw [← hφ, hj]
    exact (y : φK.eqLocusField (RingHom.id K)).property
  have : IsLocalHom j := ⟨fun y hy ↦ (isUnit_fixedValuationSubring_iff hφ (hj y)).2 hy⟩
  rw [← IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring (A := ResidueField R) p hn]
  refine Nat.card_congr (Equiv.ofBijective (Set.codRestrict (ResidueField.map j) _ fun y ↦ ?_)
    ⟨fun a b hab ↦ (ResidueField.map j).injective (congrArg Subtype.val hab), ?_⟩)
  · obtain ⟨y, rfl⟩ := residue_surjective y
    rw [SetLike.mem_coe, mem_frobeniusFixedSubring, ResidueField.map_residue, ← hres, hjφ]
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := residue_surjective z
    rw [mem_frobeniusFixedSubring, ← hres, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hz
    -- correct the lift `z` by a multiple of `π` to a fixed element
    obtain ⟨c, hc⟩ := hz
    obtain ⟨d, hd⟩ := hadd c
    dsimp only at hd
    have hfix : φ (z + π * d) = z + π * d := by
      rw [map_add, map_mul, hφπ]
      linear_combination hc - π * hd
    obtain ⟨y, hy⟩ := exists_fixedValuationSubring_eq hφ hfix
    refine ⟨residue _ y, Subtype.ext ?_⟩
    have hjy : j y = z + π * d := hinj ((hj y).trans hy)
    change ResidueField.map j (residue _ y) = residue R z
    rw [ResidueField.map_residue, hjy, map_add, map_mul, (residue_eq_zero_iff π).2
      (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π), zero_mul, add_zero]

/-- **Scaling a sum over `K^φ ⧸ R^φ`.** Let `N` be the absolute value of `K` for which the units of
`R` have absolute value one and `π` has absolute value `q⁻¹`, where `q` is the number of elements of
the residue field of `R^φ`. For a nonzero element `a` of `K^φ`, if both `f` and `x ↦ f (a * x)` are
invariant under translation by `R^φ`, then the sum of `f` over `K^φ ⧸ R^φ` is `N a` times the sum of
`x ↦ f (a * x)`. -/
theorem tsum_fixedValuationSubring_quotient_out {N : K →*₀ ℝ≥0∞}
    (hN : ∀ u : Rˣ, N (algebraMap R K u) = 1) (hNπ : N (algebraMap R K π) = ((p ^ n : ℕ) : ℝ≥0∞)⁻¹)
    {a : φK.eqLocusField (RingHom.id K)} (ha : a ≠ 0) {f : φK.eqLocusField (RingHom.id K) → ℝ≥0∞}
    (hf : ∀ x, ∀ y ∈ fixedValuationSubring R φK, f (x + y) = f x)
    (hfa : ∀ x, ∀ y ∈ fixedValuationSubring R φK, f (a * (x + y)) = f (a * x)) :
    ∑' q : φK.eqLocusField (RingHom.id K) ⧸
        (fixedValuationSubring R φK).toSubring.toAddSubgroup, f q.out =
      N a * ∑' q : φK.eqLocusField (RingHom.id K) ⧸
        (fixedValuationSubring R φK).toSubring.toAddSubgroup, f (a * q.out) := by
  have := isDiscreteValuationRing_fixedValuationSubring hφ hπ hφπ
  have hcard := natCard_residueField_fixedValuationSubring hφ hπ hφπ p hres hadd
  have : Finite (ResidueField (fixedValuationSubring R φK)) :=
    Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  obtain ⟨ϖ, hϖ, hϖπ, -⟩ := exists_irreducible_fixedValuationSubring hφ hπ hφπ
  rw [ValuationSubring.tsum_quotient_out_eq_ennAbs_mul ha hf hfa]
  congr 1
  obtain ⟨k, u, hu⟩ :=
    _root_.IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ ha
  obtain ⟨v, hv⟩ := exists_eq_algebraMap (u : fixedValuationSubring R φK)
  have hv1 := hN ((isUnit_fixedValuationSubring_iff hφ hv).1 u.isUnit).unit
  rw [IsUnit.unit_spec, hv] at hv1
  have hu1 := ennAbs_algebraMap_units (K := φK.eqLocusField (RingHom.id K)) u
  have hk := ennAbs_zpow_of_irreducible (φK.eqLocusField (RingHom.id K)) hϖ k
  rw [hcard] at hk
  have hNa : N (a : K) = N ((u : fixedValuationSubring R φK) : φK.eqLocusField (RingHom.id K)) *
      N ((ϖ : φK.eqLocusField (RingHom.id K)) : K) ^ k := by
    rw [← map_zpow_ennreal N (by simpa [hϖπ] using hπ.ne_zero), ← map_mul, hu]
    rfl
  rw [hNa, hu, Units.smul_def, Algebra.smul_def, map_mul, hu1, one_mul, hk, hv1, one_mul, hϖπ, hNπ,
    ENNReal.inv_zpow, ENNReal.zpow_neg]

omit hadd in
/-- **Scaling a sum over the fixed field of an iterate.** Let `r > 0` divide `m`, and suppose that
`x ↦ x - φ^[m] x` is surjective on `R`. For the field fixed by `φ ^ r`, sums are scaled as in
`TauCeti.IsDiscreteValuationRing.tsum_fixedValuationSubring_quotient_out`, with the factor `N a ^
r`, where `N` is the absolute value of `K` for which the units of `R` have absolute value one and
`π` has absolute value `(p ^ n)⁻¹`. -/
theorem tsum_fixedValuationSubring_pow_quotient_out {r m : ℕ} (hr : r ≠ 0)
    (hrm : r ∣ m) (hadd : Function.Surjective fun x ↦ x - φ^[m] x) {N : K →*₀ ℝ≥0∞}
    (hN : ∀ u : Rˣ, N (algebraMap R K u) = 1) (hNπ : N (algebraMap R K π) = ((p ^ n : ℕ) : ℝ≥0∞)⁻¹)
    {a : (φK ^ r).eqLocusField (RingHom.id K)} (ha : a ≠ 0)
    {f : (φK ^ r).eqLocusField (RingHom.id K) → ℝ≥0∞}
    (hf : ∀ x, ∀ y ∈ fixedValuationSubring R (φK ^ r), f (x + y) = f x)
    (hfa : ∀ x, ∀ y ∈ fixedValuationSubring R (φK ^ r), f (a * (x + y)) = f (a * x)) :
    ∑' q : (φK ^ r).eqLocusField (RingHom.id K) ⧸
        (fixedValuationSubring R (φK ^ r)).toSubring.toAddSubgroup, f q.out =
      N a ^ r * ∑' q : (φK ^ r).eqLocusField (RingHom.id K) ⧸
        (fixedValuationSubring R (φK ^ r)).toSubring.toAddSubgroup, f (a * q.out) := by
  refine tsum_fixedValuationSubring_quotient_out (φ := φ ^ r) (fun x ↦ ?_) hπ
    (by rw [RingHom.coe_pow, Function.iterate_fixed hφπ]) p (n := n * r)
    (fun x ↦ ?_) ?_ (N := (powMonoidWithZeroHom hr).comp N) (fun u ↦ by simp [hN])
    (by simp [hNπ, pow_mul, ENNReal.inv_pow]) ha hf hfa
  · rw [RingHom.coe_pow, RingHom.coe_pow]
    exact (Function.Semiconj.iterate_right (f := algebraMap R K) (fun x ↦ (hφ x).symm) r x).symm
  · rw [RingHom.coe_pow, residue_iterate_eq_pow hres, pow_mul]
  · rw [RingHom.coe_pow]
    exact surjective_sub_iterate_of_dvd φ hrm hadd

end Residue

end TauCeti.IsDiscreteValuationRing
