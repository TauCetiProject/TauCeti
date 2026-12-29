/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import TauCeti.RingTheory.Valuation.Discrete.Order
public import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Valuation.Discrete.Basic

/-!
# The valuation of a discrete valuation ring on its own elements

Let `R` be a discrete valuation ring with fraction field `K`, and let `v` be the valuation on `K`
attached to the maximal ideal of `R` (`IsDiscreteValuationRing.maximalIdeal`). Mathlib's
`IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem` reads `v r < 1`, for `r : R`, as
membership in the ideal underlying that height-one prime. This file restates it with the local
ring's maximal ideal, and with divisibility by a uniformiser. On `R` itself, the `𝔪`-adic
valuation `intValuation` compares elements by divisibility and vanishes only at `0`.

It also compares the valuation of a discrete valuation ring `S` with that of a valued field `K`
whose valuation ring maps to `S` through a local homomorphism: the valuation of `S`, restricted
along `K → Frac(S)`, is equivalent to the valuation of `K`.

Finally, the valuation ring of a surjective valuation from a field into a linearly ordered
commutative group with zero is a discrete valuation ring once the units of the target form a
nontrivial cyclic group, as for a normalized `ℤᵐ⁰`-valuation.

## Main results

* `TauCeti.IsDiscreteValuationRing.valuation_algebraMap_lt_one_iff_mem`: `v r < 1` exactly when
  `r` lies in the maximal ideal.
* `TauCeti.IsDiscreteValuationRing.intValuation_le_intValuation_iff_dvd`: on `R`, the `𝔪`-adic
  valuation satisfies `v x ≤ v y` exactly when `y ∣ x`.
* `IsDedekindDomain.HeightOneSpectrum.supp_intValuation`: the adic valuation of a height-one
  prime of a Dedekind domain has zero support.
* `Irreducible.valuation_algebraMap_lt_one_iff_dvd` and
  `Irreducible.valuation_algebraMap_eq_one_iff_not_dvd`: for a uniformiser `ϖ`, `v r < 1` exactly
  when `ϖ ∣ r`, and `v r = 1` exactly when `ϖ ∤ r`.
* `TauCeti.IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv_of_eq_integer`: the valuation of
  a discrete valuation ring that is the valuation ring of `v` is equivalent to `v`.
* `TauCeti.IsDiscreteValuationRing.exists_ord_map_eq_mul`: a homomorphism of discrete valuation
  rings multiplies orders by a constant, the ramification index if it is local.
* `TauCeti.isEquiv_comap_valuation_maximalIdeal_of_isLocalHom`: a discrete valuation ring
  dominating the valuation ring of `K` restricts to the valuation class of `K`.
* `Valuation.valuationSubring_isDiscreteValuationRing_of_surjective`: for a surjective valuation
  from a field into a linearly ordered commutative group with zero `Γ₀` with `Γ₀ˣ` nontrivial and
  cyclic, the valuation ring is a discrete valuation ring.
* `ValuationSubring.ne_top_of_isDiscreteValuationRing_comap`: a valuation subring whose pullback
  along a ring homomorphism of fields is a discrete valuation ring is proper.
* `Valuation.irreducible_iff_isUniformizer`: for a rank-one discrete valuation on a field, the
  irreducible elements of its valuation ring are its uniformisers.
* `Valuation.irreducible_iff_ord_eq_one`: for a surjective `ℤᵐ⁰`-valued valuation on a field, the
  irreducible elements of its valuation ring are those of order one.
-/

public section

open IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

@[simp]
theorem IsDiscreteValuationRing.coe_equivValuationSubring (a : R) :
    (IsDiscreteValuationRing.equivValuationSubring (K := K) a : K) = algebraMap R K a := by
  rw [IsDiscreteValuationRing.equivValuationSubring, RingEquiv.trans_apply,
    RingEquiv.coe_subringCongr_apply, RingEquiv.trans_apply,
    Subring.coe_equivMapOfInjective_apply, Subring.topEquiv_symm_apply_coe]

namespace TauCeti.IsDiscreteValuationRing

/-- An element of a discrete valuation ring has valuation less than one in the fraction field
exactly when it lies in the maximal ideal. -/
theorem valuation_algebraMap_lt_one_iff_mem (r : R) :
    valuation K (_root_.IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) < 1 ↔
      r ∈ IsLocalRing.maximalIdeal R :=
  -- `(maximalIdeal R).asIdeal` is by definition `IsLocalRing.maximalIdeal R`
  valuation_lt_one_iff_mem _ r

/-- **The `𝔪`-adic valuation of a discrete valuation ring compares elements by divisibility**:
`v x ≤ v y` exactly when `y ∣ x`. -/
@[simp]
theorem intValuation_le_intValuation_iff_dvd (x y : R) :
    (_root_.IsDiscreteValuationRing.maximalIdeal R).intValuation x ≤
      (_root_.IsDiscreteValuationRing.maximalIdeal R).intValuation y ↔ y ∣ x := by
  refine MonoidWithZeroHom.le_iff_dvd
    (_root_.IsDiscreteValuationRing.maximalIdeal R).intValuation.toMonoidWithZeroHom
    (intValuation_le_one _) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · exact (intValuation_lt_one_iff_mem _ a).mpr ((IsLocalRing.mem_maximalIdeal a).mpr ha)
  · by_contra h
    exact intValuation_ne_zero _ a h ha

variable {K} in
/-- The adic valuation of a discrete valuation ring `S` that is the valuation ring of `v` is
equivalent to `v`. This is `IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv` for a
valuation ring given as a `Subring`, such as `Valuation.integer`. -/
theorem maximalIdeal_valuation_isEquiv_of_eq_integer {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {S : Subring K} (h : S = v.integer)
    [_root_.IsDiscreteValuationRing S] [IsFractionRing S K] :
    ((_root_.IsDiscreteValuationRing.maximalIdeal S).valuation K).IsEquiv v :=
  Valuation.isEquiv_of_val_le_one fun {x} ↦ by
    rw [← v.mem_integer_iff, ← h]
    refine ⟨fun hx ↦ ?_, fun hx ↦ valuation_le_one _ (⟨x, hx⟩ : S)⟩
    obtain ⟨r, rfl⟩ := _root_.IsDiscreteValuationRing.exists_lift_of_le_one hx
    exact r.property

variable {K} in
/-- Along a homomorphism `φ : R → R'` of discrete valuation rings, a compatible map `τ` of fraction
fields multiplies orders by a constant: the ramification index if `φ` is local, and zero if not. -/
theorem exists_ord_map_eq_mul {R' K' : Type*} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (φ : R →+* R')
    (τ : K →+* K') (h : ∀ a, τ (algebraMap R K a) = algebraMap R' K' (φ a)) :
    ∃ e : ℤ, ∀ f, (valuation K' (_root_.IsDiscreteValuationRing.maximalIdeal R')).ord (τ f) =
      e * (valuation K (_root_.IsDiscreteValuationRing.maximalIdeal R)).ord f := by
  let v := valuation K (_root_.IsDiscreteValuationRing.maximalIdeal R)
  let w := (valuation K' (_root_.IsDiscreteValuationRing.maximalIdeal R')).comap τ
  have hle {g : K} (hg : v g ≤ 1) : w g ≤ 1 := by
    obtain ⟨a, rfl⟩ := _root_.IsDiscreteValuationRing.exists_lift_of_le_one hg
    rw [Valuation.comap_apply, h]
    exact valuation_le_one _ _
  obtain ⟨t, ht⟩ := v.ord_surjective (valuation_surjective _ _) 1
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  refine ⟨w.ord t, fun f ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  -- The quotient `g` of `f` by a power of `t` is a unit of `R`, so `τ g` is a unit of `R'`.
  have hg0 : f / t ^ v.ord f ≠ 0 := div_ne_zero hf (zpow_ne_zero _ ht0)
  have hg : v (f / t ^ v.ord f) = 1 := by
    have := (v.ord_eq_iff_valuation_eq_exp_neg (v.ne_zero_iff.2 hg0) (n := 0)).1
      (by rw [v.ord_div_zpow hf ht0, ht, mul_one, sub_self])
    simpa using this
  have hwg : w (f / t ^ v.ord f) = 1 := (hle hg.le).antisymm <|
    (inv_le_one₀ (pos_iff_ne_zero.2 (w.ne_zero_iff.2 hg0))).1 <| by
      rw [← map_inv₀]
      exact hle (by rw [map_inv₀, hg, inv_one])
  have hw := w.ord_div_zpow hf ht0 (v.ord f)
  rw [show w.ord (f / t ^ v.ord f) = 0 by rw [Valuation.ord_def, hwg, WithZero.log_one, neg_zero]]
    at hw
  rw [← Valuation.ord_comap]
  linarith

end TauCeti.IsDiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

/-- The adic valuation of a height-one prime of a Dedekind domain vanishes only at `0`. -/
@[simp]
theorem supp_intValuation {A : Type*} [CommRing A] [IsDedekindDomain A]
    (v : HeightOneSpectrum A) : v.intValuation.supp = ⊥ := by
  ext x
  rw [Valuation.mem_supp_iff, Ideal.mem_bot]
  exact ⟨fun h ↦ by_contra fun hx ↦ v.intValuation_ne_zero x hx h, fun h ↦ h ▸ map_zero _⟩

end IsDedekindDomain.HeightOneSpectrum

namespace Irreducible

variable {K} {ϖ : R}

/-- An element of a discrete valuation ring has valuation less than one in the fraction field
exactly when the uniformiser divides it. -/
theorem valuation_algebraMap_lt_one_iff_dvd (hϖ : Irreducible ϖ) (r : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) < 1 ↔ ϖ ∣ r := by
  rw [TauCeti.IsDiscreteValuationRing.valuation_algebraMap_lt_one_iff_mem, hϖ.maximalIdeal_eq,
    Ideal.mem_span_singleton]

/-- An element of a discrete valuation ring has valuation one in the fraction field exactly when
the uniformiser does not divide it. -/
theorem valuation_algebraMap_eq_one_iff_not_dvd (hϖ : Irreducible ϖ) (r : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) = 1 ↔ ¬ ϖ ∣ r := by
  rw [← hϖ.valuation_algebraMap_lt_one_iff_dvd (K := K),
    (valuation_le_one (K := K) _ r).lt_iff_ne, not_not]

end Irreducible

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] {M : Type*} [Field M] [Algebra K M]
  {S : Type*} [CommRing S] [IsDomain S] [_root_.IsDiscreteValuationRing S] [Algebra S M]
  [IsFractionRing S M] [Algebra (ValuativeRel.valuation K).integer S]
  [IsLocalHom (algebraMap (ValuativeRel.valuation K).integer S)]

/-- The valuation of a discrete valuation ring `S` with fraction field `M`, dominating the
valuation ring of `K`, restricts to the valuation class of `K`: an element of `K` is integral at
`S` exactly when it lies in the valuation ring of `K`. -/
theorem isEquiv_comap_valuation_maximalIdeal_of_isLocalHom
    (h : (algebraMap S M).comp (algebraMap (ValuativeRel.valuation K).integer S) =
      (algebraMap K M).comp (algebraMap (ValuativeRel.valuation K).integer K)) :
    ((valuation M (_root_.IsDiscreteValuationRing.maximalIdeal S)).comap
      (algebraMap K M)).IsEquiv (ValuativeRel.valuation K) := by
  set w := valuation M (_root_.IsDiscreteValuationRing.maximalIdeal S)
  -- An element `y` of the valuation ring of `K` has the `S`-valuation of its image in `S`.
  have hw {y : K} (hy : y ∈ (ValuativeRel.valuation K).integer) :
      w (algebraMap K M y) =
        w (algebraMap S M (algebraMap (ValuativeRel.valuation K).integer S ⟨y, hy⟩)) := by
    rw [← RingHom.comp_apply, h, RingHom.comp_apply, Algebra.algebraMap_ofSubsemiring_apply]
  refine Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · -- The valuation ring of `K` is integrally closed against `S`, which dominates it.
    obtain ⟨⟨y, hy⟩, rfl⟩ := ValuationRing.isInteger_of_isInteger_algebraMap
      (IsFractionRing.injective S M) h (IsDiscreteValuationRing.exists_lift_of_le_one hx)
    exact hy
  · rw [Valuation.comap_apply, hw hx]
    exact valuation_le_one _ _

end TauCeti

namespace Valuation

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- The valuation ring of a surjective valuation is a discrete valuation ring once `Γ₀ˣ` is
nontrivial and cyclic. -/
theorem valuationSubring_isDiscreteValuationRing_of_surjective [IsCyclic Γ₀ˣ] [Nontrivial Γ₀ˣ]
    (v : Valuation K Γ₀) (hv : Function.Surjective v) :
    _root_.IsDiscreteValuationRing v.valuationSubring :=
  have := v.nontrivial_valueGroup_of_surjective hv
  valuationSubring_isDiscreteValuationRing v

/-- **Uniformisers are the irreducible elements.** For a rank-one discrete valuation `v` on a
field, an element of the valuation ring of `v` is irreducible exactly when it is a uniformiser
of `v`. -/
theorem irreducible_iff_isUniformizer (v : Valuation K Γ₀) [v.IsRankOneDiscrete]
    (π : v.valuationSubring) : Irreducible π ↔ v.IsUniformizer (π : K) :=
  ⟨fun h ↦ isUniformizer_of_maximalIdeal_eq_span v h.maximalIdeal_eq,
    fun h ↦ (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 h.is_generator⟩

open scoped WithZero

/-- For a surjective `ℤᵐ⁰`-valued valuation on a field, an element of the valuation ring is
irreducible exactly when it has order one. -/
theorem irreducible_iff_ord_eq_one (v : Valuation K ℤᵐ⁰) (hv : Function.Surjective v)
    (x : v.valuationSubring) : Irreducible x ↔ v.ord (x : K) = 1 := by
  have := IsRankOneDiscrete.of_surjective hv
  rw [irreducible_iff_isUniformizer, isUniformizer_iff_ord_eq_one_of_valueGroup_eq_top v
    (v.valueGroup_eq_top_of_surjective hv)]

end Valuation

namespace ValuationSubring

/-- A discrete valuation subring is proper because it is not a field. -/
theorem ne_top_of_isDiscreteValuationRing {K : Type*} [Field K] {V : ValuationSubring K}
    [IsDiscreteValuationRing V] : V ≠ ⊤ :=
  fun h ↦ IsDiscreteValuationRing.not_isField V (h ▸ Field.toIsField (⊤ : ValuationSubring K))

/-- **A valuation subring whose restriction is a discrete valuation ring is proper.** If the
pullback of `A` along a ring homomorphism `f : K →+* Ω` of fields is a discrete valuation ring,
then `A` is not all of `Ω`. This applies to the place of a henselian local field datum
(`TauCeti.IsLocalGaloisGroup`). -/
theorem ne_top_of_isDiscreteValuationRing_comap {K Ω : Type*} [Field K] [Field Ω] (f : K →+* Ω)
    {A : ValuationSubring Ω} [IsDiscreteValuationRing (A.comap f)] : A ≠ ⊤ := by
  rintro rfl
  -- `⊤.comap f` is all of `K`, a field, which a discrete valuation ring is not.
  refine IsDiscreteValuationRing.not_isField (R := (⊤ : ValuationSubring Ω).comap f)
    ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha ↦ ⟨⟨(a : K)⁻¹, mem_comap.2 (mem_top _)⟩, ?_⟩⟩
  exact Subtype.ext (mul_inv_cancel₀ fun h0 ↦ ha (Subtype.ext h0))

end ValuationSubring
