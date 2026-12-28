/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Isocrystal
public import Mathlib.RingTheory.WittVector.Teichmuller
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Valuation.ToAdditive
import Mathlib.Algebra.Algebra.Operations
import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.RootsOfUnity.MinimalPeriod
import TauCeti.RingTheory.Valuation.AddValuation
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Frobenius on the fraction field of the Witt vectors

Let `k` be a perfect domain of characteristic `p`, and let `K(p, k)` be the fraction field of the
Witt vectors `W(k)` (which is `W(k)[1/p]` when `k` is a field), with the Frobenius `φ(p, k)`
extended from `W(k)`. The Frobenius preserves the `p`-adic valuation, so the equation
`φ(a) p ^ n = a` with `n ≥ 1` has no solution `a ≠ 0`. This is the input needed to show that a
monodromy operator `N` with `N Φ = p Φ N` on a finite-dimensional isocrystal is nilpotent.

When `k` is a field, `W(k)` is a discrete valuation ring with uniformizer `p`, and its valuation
`v` on `K(p, k)` is a rank-one discrete valuation with uniformizer `p` that the Frobenius
preserves. These are the hypotheses under which the Newton slopes of a semilinear map are
unique (`TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic`) and form a Newton vector
(`TauCeti.RingTheory.Isocrystal.DecentBasis`).

The image of `W(k)` in `K(p, k)` is the standard lattice of the rank-one `φ ^ a`-module with
Frobenius `Φ = p ^ m * φ ^ a`. The map `p ^ c * Φ ^ e` sends this lattice onto itself exactly when
`c + m * e = 0`.

When `k` is algebraically closed, the Frobenius of `K(p, k)` has elements of every minimal period
`n ≥ 1`, and elements that are not periodic: it acts on the Witt coordinates by `x ↦ x ^ p`, so it
suffices to choose these among the roots of unity of `k`.

An injective map `k → L` of domains of characteristic `p` induces a ring map
`K(p, k) →+* K(p, L)` that extends the Witt vector map. For perfect rings, it commutes with the
Frobenius.

## Main results

* `WittVector.FractionRing.iterate_frobenius_algebraMap`: an iterate of the Frobenius of
  `K(p, k)` commutes with `algebraMap` from `W(k)`, acting there as the Witt vector Frobenius.
* `WittVector.FractionRing.frobenius_algebraMap`: `φ(p, k)` extends the Witt vector Frobenius.
* `WittVector.FractionRing.eq_zero_of_frobenius_mul_p_pow_eq`: in `K(p, k)`,
  `φ(a) p ^ n = a` with `n ≥ 1` forces `a = 0`.
* `WittVector.FractionRing.image_iterate_frobenius_range_algebraMap`: every iterate of `φ(p, k)`
  maps the image of `W(k)` onto itself; `image_frobenius_range_algebraMap` is the case of `φ(p, k)`.
* `WittVector.FractionRing.image_zpow_mul_iterate_range_algebraMap_eq_iff`: the map
  `x ↦ p ^ c * (p ^ m * φ ^ a) ^ e (x)` sends the image of `W(k)` onto itself exactly when
  `c + m * e = 0`.
* `WittVector.FractionRing.isLocalizationAway_p`,
  `WittVector.FractionRing.isFractionRing_localizationAway_p`: for a field `k`, inverting `p` gives
  the fraction field of `W(k)`.
* `WittVector.FractionRing.valuation_frobenius`: for a perfect field `k`, the Frobenius
  preserves the valuation of `K(p, k)` attached to the discrete valuation ring `W(k)`.
* `WittVector.FractionRing.isUniformizer_natCast`: `p` is a uniformizer of this valuation.
* `WittVector.FractionRing.exists_minimalPeriod_frobenius_eq`: for an algebraically closed field
  `k`, the Frobenius of `K(p, k)` has elements of every minimal period.
* `TauCeti.WittVector.awayAddVal`: the additive `p`-adic valuation of `W(k)[1/p]`, normalized by
  `v(p) = 1`; its ring of integers is `W(k)` (`TauCeti.WittVector.integers_awayAddVal`), and maps
  induced by ring maps `W(k) → W(L)` preserve it
  (`TauCeti.WittVector.awayAddVal_awayNatCastMap`).
* `TauCeti.WittVector.surjective_awayNatCastMap_frobenius_pow`: the powers of the Frobenius are
  surjective on `W(S)[1/p]` for every commutative ring `S`.
* `TauCeti.WittVector.isUnit_algebraMap_away_of_isNilpotent_coeff`: over a ring `S` of
  characteristic `p`, a Witt vector whose first coordinates are nilpotent and whose next one is a
  unit becomes a unit in `W(S)[1/p]`.
* `TauCeti.WittVector.isUnit_of_forall_awayAddVal_eq`: for a ring `S` with `p = 0`, an element of
  `W(S)[1/p]` with the same finite valuation at all perfect field points of `S` is a unit.
* `TauCeti.WittVector.FractionRing.map`: the map `K(p, k) →+* K(p, L)` induced by an injective
  map `k → L` of domains; `map_algebraMap` evaluates it on `W(k)`.
* `TauCeti.WittVector.FractionRing.map_frobenius`: for perfect rings, `map` commutes with the
  Frobenius.
-/

public section

universe u

open scoped Isocrystal

namespace WittVector.FractionRing

section Domain

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p]

omit [IsDomain k] in
variable {p k} in
/-- An iterate of the Frobenius of `K(p, k)` on the image of `x ∈ W(k)` is the image of the same
iterate of the Witt vector Frobenius on `x`. -/
@[simp]
theorem iterate_frobenius_algebraMap (m : ℕ) (x : WittVector p k) :
    (FractionRing.frobenius p k)^[m] (algebraMap (WittVector p k) K(p, k) x) =
      algebraMap (WittVector p k) K(p, k) (WittVector.frobenius^[m] x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    -- The Frobenius of `K(p, k)` is the extension of `frobeniusEquiv p k` to the fraction field.
    simp [FractionRing.frobenius]

omit [IsDomain k] in
/-- The Frobenius `φ(p, k)` of `K(p, k)` extends the Frobenius of the Witt vectors `W(k)`. -/
@[simp]
theorem frobenius_algebraMap (a : WittVector p k) :
    φ(p, k) (algebraMap (WittVector p k) K(p, k) a) =
      algebraMap (WittVector p k) K(p, k) (WittVector.frobenius a) :=
  iterate_frobenius_algebraMap 1 a

/-- In the fraction field `K(p, k)` of the Witt vectors `W(k)` of a perfect domain `k` of
characteristic `p` (which is `W(k)[1/p]` when `k` is a field), the equation `φ(a) p ^ n = a` with
`n ≥ 1` only has the solution `a = 0`. -/
theorem eq_zero_of_frobenius_mul_p_pow_eq {a : K(p, k)} {n : ℕ} (hn : n ≠ 0)
    (ha : φ(p, k) a * (p : K(p, k)) ^ n = a) : a = 0 := by
  by_contra ha0
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) a
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at ha0
  have hinj := IsFractionRing.injective (WittVector p k) K(p, k)
  have hAy : algebraMap (WittVector p k) K(p, k) y ≠ 0 := by simpa using hinj.ne hy0
  have hAFy : algebraMap (WittVector p k) K(p, k) (WittVector.frobenius y) ≠ 0 := by
    have : WittVector.frobenius y ≠ 0 := by simpa using (frobenius_bijective p k).injective.ne hy0
    simpa using hinj.ne this
  -- Clear denominators: `F(x) p ^ n y = x F(y)` in `W(k)`.
  have hW :
      WittVector.frobenius x * (p : WittVector p k) ^ n * y = x * WittVector.frobenius y := by
    apply hinj
    rw [map_div₀, frobenius_algebraMap, frobenius_algebraMap] at ha
    simp only [map_mul, map_pow, map_natCast]
    field_simp at ha
    linear_combination ha
  -- Write `x = p ^ m u` and `y = p ^ l w` with `u, w` of nonzero constant coefficient; after
  -- cancelling `p ^ (m + l)`, the constant coefficients give `0 = u₀ w₀ ^ p`.
  obtain ⟨m, u, hu, rfl⟩ := exists_eq_pow_p_mul x hx0
  obtain ⟨l, w, hw, rfl⟩ := exists_eq_pow_p_mul y hy0
  simp only [map_mul, map_pow, map_natCast] at hW
  have hcancel :
      WittVector.frobenius u * (p : WittVector p k) ^ n * w = u * WittVector.frobenius w := by
    apply mul_left_cancel₀ (pow_ne_zero (m + l) (WittVector.p_ne_zero p k))
    linear_combination hW
  have h0 := congrArg WittVector.constantCoeff hcancel
  simp only [map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn, mul_zero, zero_mul,
    WittVector.constantCoeff_apply, coeff_frobenius_charP] at h0
  exact mul_ne_zero hu (pow_ne_zero _ hw) h0.symm

omit [IsDomain k] in
/-- Every iterate of the Frobenius `φ(p, k)` maps the image of `W(k)` in `K(p, k)` onto itself. -/
@[simp]
theorem image_iterate_frobenius_range_algebraMap (d : ℕ) :
    φ(p, k)^[d] '' Set.range (algebraMap (WittVector p k) K(p, k)) =
      Set.range (algebraMap (WittVector p k) K(p, k)) := by
  have h : φ(p, k)^[d] ∘ algebraMap (WittVector p k) K(p, k) =
      algebraMap (WittVector p k) K(p, k) ∘ WittVector.frobenius^[d] :=
    funext (iterate_frobenius_algebraMap d)
  rw [← Set.range_comp, h, ((frobenius_bijective p k).surjective.iterate d).range_comp]

omit [IsDomain k] in
/-- The Frobenius `φ(p, k)` maps the image of `W(k)` in `K(p, k)` onto itself. -/
@[simp]
theorem image_frobenius_range_algebraMap :
    φ(p, k) '' Set.range (algebraMap (WittVector p k) K(p, k)) =
      Set.range (algebraMap (WittVector p k) K(p, k)) :=
  image_iterate_frobenius_range_algebraMap p k 1

open scoped Pointwise in
/-- Let `Φ(x) = p ^ m * φ ^ a (x)` be the Frobenius of a rank-one `φ ^ a`-module over `K(p, k)`.
Then `p ^ c * Φ ^ e` maps the standard lattice `W(k)` onto itself exactly when `c + m * e = 0`.
Here `Φ ^ e` is semilinear for `φ ^ (a * e)`. -/
theorem image_zpow_mul_iterate_range_algebraMap_eq_iff (a e : ℕ) (m c : ℤ) :
    (fun x : K(p, k) => (p : K(p, k)) ^ c *
        (fun y : K(p, k) => (p : K(p, k)) ^ m * φ(p, k)^[a] y)^[e] x) ''
        Set.range (algebraMap (WittVector p k) K(p, k)) =
      Set.range (algebraMap (WittVector p k) K(p, k)) ↔ c + m * e = 0 := by
  have hp : (p : K(p, k)) ≠ 0 := WittVector.FractionRing.p_ne_zero p k
  -- The twisted norm of `p ^ m` is an ordinary power, because the Frobenius fixes `p`.
  have hiter (x : K(p, k)) : (p : K(p, k)) ^ c *
      (fun y : K(p, k) => (p : K(p, k)) ^ m * φ(p, k)^[a] y)^[e] x =
        (p : K(p, k)) ^ (c + m * e) * φ(p, k)^[a * e] x := by
    have h := MonoidHom.iterate_mul_map_eq_twistedNorm_mul
      ((φ(p, k) ^ a : K(p, k) →+* K(p, k)) : K(p, k) →* K(p, k)) ((p : K(p, k)) ^ m) e x
    rw [MonoidHom.twistedNorm_eq_pow_of_apply_eq_self _ (by simp)] at h
    simp only [MonoidHom.coe_ofClass, RingHom.coe_pow, ← Function.iterate_mul] at h
    rw [h, zpow_add₀ hp, zpow_mul, zpow_natCast, mul_assoc]
  have hrange : Set.range (algebraMap (WittVector p k) K(p, k)) =
      ((1 : Submodule (WittVector p k) K(p, k)) : Set K(p, k)) :=
    Set.ext fun _ => Submodule.mem_one.symm
  have hsmul (q : K(p, k)) :
      (fun y => q * y) '' ((1 : Submodule (WittVector p k) K(p, k)) : Set K(p, k)) =
        ((q • 1 : Submodule (WittVector p k) K(p, k)) : Set K(p, k)) := by
    simp only [Submodule.coe_pointwise_smul, ← Set.image_smul, smul_eq_mul]
  have hu : ¬IsUnit (p : WittVector p k) := fun h => by
    simpa using h.map (WittVector.constantCoeff (p := p) (R := k))
  -- The image is the lattice `p ^ (c + m * e) • W(k)`, and these lattices are pairwise distinct.
  have hinj := (Submodule.strictAnti_span_singleton_zpow (E := K(p, k))
    (WittVector.p_ne_zero p k) hu).injective.eq_iff (a := c + m * e) (b := 0)
  simp only [hiter]
  rw [← Set.image_image (fun y => (p : K(p, k)) ^ (c + m * e) * y) φ(p, k)^[a * e],
    image_iterate_frobenius_range_algebraMap, hrange]
  rw [hsmul, SetLike.coe_set_eq, Submodule.smul_one_eq_span]
  simpa only [map_natCast, zpow_zero, ← Submodule.one_eq_span] using hinj

end Domain

/-! ### Inverting the image of `p` -/

/-- If `K(p, k)` is `W(k)[1/p]`, for instance by `isLocalizationAway_p`, and `W(k)` is an
`R`-algebra, then `K(p, k)` is also the localization of `W(k)` at the image of `p : R`. -/
instance isLocalizationAway_algebraMap_natCast {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]
    {R : Type*} [CommSemiring R] [Algebra R (WittVector p k)]
    [h : IsLocalization.Away (p : WittVector p k) K(p, k)] :
    IsLocalization.Away (algebraMap R (WittVector p k) p) K(p, k) := by
  rwa [map_natCast]

/-! ### The `p`-adic valuation -/

section Valuation

open IsDedekindDomain.HeightOneSpectrum

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

omit [PerfectRing k p] in
/-- Over a field `k` of characteristic `p`, perfect or not, inverting `p` gives the fraction field
of the Witt vectors. -/
instance isLocalizationAway_p : IsLocalization.Away (p : WittVector p k) K(p, k) := by
  refine (IsLocalization.iff_of_le_of_exists_dvd _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (WittVector.p_ne_zero p k)) fun x hx ↦ ?_).mpr
      inferInstance
  -- Write `x = V^n u` with `u` a unit. Then `x` divides `V^n u * V^n u⁻¹ = V^(2n) 1 = p ^ (2n)`.
  obtain ⟨n, u, hu, rfl⟩ := verschiebung_nonzero (nonZeroDivisors.ne_zero hx)
  obtain ⟨v, hv⟩ := (isUnit_of_coeff_zero_ne_zero u hu).exists_right_inv
  have h : verschiebung^[n + n] (1 : WittVector p k) = p ^ (n + n) := by
    simpa [Function.comp_def, verschiebung_frobenius, mul_right_iterate, iterate_map_one] using
      (congrFun (verschiebung_frobenius_comm.comp_iterate (n + n)) (1 : WittVector p k)).symm
  exact ⟨_, ⟨n + n, rfl⟩, verschiebung^[n] v, by
    rw [iterate_verschiebung_mul, ← iterate_map_mul, hv, iterate_map_one, h]⟩

omit [PerfectRing k p] in
/-- For a field `k` of characteristic `p`, perfect or not, the ring `W(k)[1/p]` is the fraction
field of `W(k)`. -/
instance isFractionRing_localizationAway_p :
    IsFractionRing (WittVector p k) (Localization.Away (p : WittVector p k)) :=
  IsLocalization.isLocalization_of_algEquiv _
    (IsLocalization.algEquiv (Submonoid.powers (p : WittVector p k)) K(p, k) _)

/-- For a perfect field `k`, the Frobenius `φ(p, k)` preserves the valuation of `K(p, k)` attached
to the discrete valuation ring `W(k)`. -/
@[simp]
theorem valuation_frobenius (x : K(p, k)) :
    (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k) (φ(p, k) x) =
      (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k) x :=
  -- `φ(p, k)` is the fraction-field extension of the ring automorphism `frobeniusEquiv p k`,
  -- which maps the maximal ideal of the local ring `W(k)` to itself.
  valuation_ringEquivOfRingEquiv (frobeniusEquiv p k)
    (IsLocalRing.map_ringEquiv_maximalIdeal (frobeniusEquiv p k)).symm x

/-- For a perfect field `k`, the valuation of `K(p, k)` attached to the discrete valuation ring
`W(k)` takes the value `exp (-1)` at `p`. -/
theorem valuation_natCast_p :
    (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k) (p : K(p, k)) =
      WithZero.exp (-1) := by
  simpa using TauCeti.IsDiscreteValuationRing.valuation_algebraMap_of_irreducible K(p, k)
    (WittVector.irreducible p (k := k))

/-- For a perfect field `k`, `p` is a uniformizer of the valuation of `K(p, k)` attached to the
discrete valuation ring `W(k)`. -/
theorem isUniformizer_natCast :
    ((IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)).IsUniformizer
      (p : K(p, k)) := by
  simpa using TauCeti.IsDiscreteValuationRing.isUniformizer_algebraMap_of_irreducible K(p, k)
    (WittVector.irreducible p (k := k))

end Valuation

/-! ### Periodic elements of the Frobenius -/

/-- For an algebraically closed field `k` of characteristic `p`, the Frobenius of `K(p, k)` has an
element of minimal period `n` for every `n`. For `n = 0` this is an element that is not periodic. -/
theorem exists_minimalPeriod_frobenius_eq (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] [IsAlgClosed k] (n : ℕ) :
    ∃ x : K(p, k), Function.minimalPeriod (FractionRing.frobenius p k) x = n := by
  -- a Witt vector whose coordinates have period `n`, or periods `1, 2, 3, …` if `n = 0`
  choose ξ hξ using fun i : ℕ ↦ IsSepClosed.exists_minimalPeriod_pow_eq k
    (Fact.out : p.Prime).one_lt (CharP.cast_eq_zero k p)
    (show (if n = 0 then i + 1 else n) ≠ 0 by split_ifs <;> omega)
  refine ⟨algebraMap (WittVector p k) K(p, k) (WittVector.mk p ξ),
    Nat.dvd_right_iff_eq.1 fun m ↦ ?_⟩
  have h : Function.IsPeriodicPt (FractionRing.frobenius p k) m
      (algebraMap (WittVector p k) K(p, k) (WittVector.mk p ξ)) ↔
        ∀ i, (if n = 0 then i + 1 else n) ∣ m := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_frobenius_algebraMap,
      (IsFractionRing.injective (WittVector p k) K(p, k)).eq_iff, WittVector.ext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [iterate_frobenius_coeff, coeff_mk, ← hξ i, ← Function.isPeriodicPt_iff_minimalPeriod_dvd,
      Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate]
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, h]
  split_ifs with hn
  · subst hn
    exact ⟨fun h ↦ zero_dvd_iff.2 (Nat.eq_zero_of_dvd_of_lt (h m) m.lt_succ_self),
      fun h _ ↦ (zero_dvd_iff.1 h) ▸ dvd_zero _⟩
  · exact forall_const ℕ

end WittVector.FractionRing

/-! ### The valuation of `W(k)[1/p]` -/

namespace TauCeti.WittVector

section Away

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- **The `p`-adic valuation of `W(k)[1/p]`**, for a perfect field `k` of characteristic `p`,
written additively and normalized by `v(p) = 1`. -/
noncomputable def awayAddVal :
    AddValuation (Localization.Away (p : WittVector p k)) (WithTop ℤ) :=
  ((IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)).addVal.comap
    (IsLocalization.algEquiv (Submonoid.powers (p : WittVector p k))
      (Localization.Away (p : WittVector p k)) K(p, k)).toRingEquiv.toRingHom

variable {p k}

theorem awayAddVal_apply (x : Localization.Away (p : WittVector p k)) :
    awayAddVal p k x = ((IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation
      K(p, k)).addVal (IsLocalization.algEquiv (Submonoid.powers (p : WittVector p k))
        (Localization.Away (p : WittVector p k)) K(p, k) x) :=
  (rfl)

/-- The valuation of `W(k)[1/p]` is normalized by `v(p) = 1`. -/
@[simp]
theorem awayAddVal_natCast_p :
    awayAddVal p k (p : Localization.Away (p : WittVector p k)) = 1 := by
  rw [awayAddVal_apply, map_natCast]
  exact Valuation.addVal_eq_coe.mpr (WittVector.FractionRing.valuation_natCast_p p k)

/-- `W(k)` is the ring of integers of the valuation of `W(k)[1/p]`. -/
theorem integers_awayAddVal :
    (AddValuation.toValuation (awayAddVal p k)).Integers (WittVector p k) := by
  have key (x : Localization.Away (p : WittVector p k)) :
      AddValuation.toValuation (awayAddVal p k) x ≤ 1 ↔
        (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
          (IsLocalization.algEquiv (Submonoid.powers (p : WittVector p k)) _ K(p, k) x) ≤ 1 := by
    rw [← Valuation.mem_integer_iff, AddValuation.mem_integer_toValuation_iff, awayAddVal_apply,
      ← AddValuation.expNeg_le_one_iff, Valuation.expNeg_addVal]
  have hK := TauCeti.IsDiscreteValuationRing.integers_valuation_maximalIdeal
    (R := WittVector p k) K(p, k)
  refine ⟨IsFractionRing.injective _ _, fun x ↦ (key _).mpr ?_, fun x hx ↦ ?_⟩
  · rw [AlgEquiv.commutes]
    exact hK.map_le_one x
  · obtain ⟨y, hy⟩ := hK.exists_of_le_one ((key x).mp hx)
    exact ⟨y, (IsLocalization.algEquiv (Submonoid.powers (p : WittVector p k)) _ K(p, k)).injective
      ((AlgEquiv.commutes _ y).trans hy)⟩

/-- An element of `W(k)` has valuation `n` exactly when it is `p ^ n` times a unit. -/
theorem awayAddVal_algebraMap_eq_natCast_iff {x : WittVector p k} {n : ℕ} :
    awayAddVal p k (algebraMap _ _ x) = n ↔ Associated ((p : WittVector p k) ^ n) x := by
  let := IsFractionRing.toField (WittVector p k) (K := Localization.Away (p : WittVector p k))
  have hv := integers_awayAddVal (p := p) (k := k)
  have hp : awayAddVal p k (algebraMap _ _ ((p : WittVector p k) ^ n)) = n := by simp
  rw [← hp, eq_comm, ← AddValuation.toValuation_eq_toValuation_iff, ← dvd_dvd_iff_associated,
    hv.dvd_iff_le, hv.dvd_iff_le, and_comm, le_antisymm_iff]

/-- An element of `W(k)` has positive valuation exactly when its residue in `k` is zero. -/
@[simp]
theorem awayAddVal_algebraMap_pos_iff {x : WittVector p k} :
    0 < awayAddVal p k (algebraMap _ _ x) ↔ x.coeff 0 = 0 := by
  have h0 := integers_awayAddVal.zero_le_map_algebraMap x
  rw [← not_iff_not, not_lt, h0.ge_iff_eq', ← Nat.cast_zero, awayAddVal_algebraMap_eq_natCast_iff,
    WittVector.associated_p_pow_iff]
  simp [isUnit_iff_ne_zero]

/-- Every element of `W(k)[1/p]` of nonnegative valuation is congruent to exactly one Teichmüller
representative modulo the elements of positive valuation. -/
theorem existsUnique_awayAddVal_sub_teichmuller_pos {c : Localization.Away (p : WittVector p k)}
    (hc : 0 ≤ awayAddVal p k c) :
    ∃! s : k, 0 < awayAddVal p k (c - algebraMap _ _ (WittVector.teichmuller p s)) := by
  obtain ⟨y, rfl⟩ := integers_awayAddVal.exists_of_le_one
    ((AddValuation.mem_integer_toValuation_iff _).mpr hc)
  simp only [← map_sub, awayAddVal_algebraMap_pos_iff, WittVector.sub_coeff_zero,
    WittVector.teichmuller_coeff_zero, sub_eq_zero]
  exact existsUnique_eq'

/-- The map `W(k)[1/p] → W(L)[1/p]` induced by a ring map `W(k) → W(L)` preserves the
valuations. For `L = k` and a power of the Frobenius of `W(k)`, this says that the Frobenius of
`W(k)[1/p]` is an isometry. -/
@[simp]
theorem awayAddVal_awayNatCastMap {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (f : WittVector p k →+* WittVector p L) (x : Localization.Away (p : WittVector p k)) :
    awayAddVal p L (Localization.awayNatCastMap p f x) = awayAddVal p k x := by
  let e := IsLocalization.algEquiv (Submonoid.powers (p : WittVector p k))
    (Localization.Away (p : WittVector p k)) K(p, k)
  let e' := IsLocalization.algEquiv (Submonoid.powers (p : WittVector p L))
    (Localization.Away (p : WittVector p L)) K(p, L)
  have h := TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible (φ := f)
    (σ := (e' : _ →+* K(p, L)).comp
      ((Localization.awayNatCastMap p f).comp (e.symm : K(p, k) →+* _)))
    (fun x ↦ by simp) (π := (p : WittVector p k))
    (by rw [map_natCast]; exact WittVector.irreducible p) (e x)
  rw [awayAddVal_apply, awayAddVal_apply, Valuation.addVal_apply, Valuation.addVal_apply]
  refine congrArg WithZero.negLog (Eq.trans ?_ h)
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe,
    AlgEquiv.symm_apply_apply]

/-- The powers of the Frobenius are surjective on `W(S)[1/p]`, for every commutative ring `S`. -/
theorem surjective_awayNatCastMap_frobenius_pow {S : Type*} [CommRing S] (r : ℕ) :
    Function.Surjective (Localization.awayNatCastMap p
      ((WittVector.frobenius : WittVector p S →+* WittVector p S) ^ r)) := by
  intro y
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (p : WittVector p S) y
  have hp := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (p : WittVector p S)) (p : WittVector p S)).pow (n + r)
  -- As `F ^ r (V ^ r w) = p ^ r w`, the element `V ^ r w / p ^ (n + r)` maps to `w / p ^ n = y`.
  obtain ⟨z, hz⟩ := hp.dvd (a := algebraMap _ _ (WittVector.verschiebung^[r] w))
  refine ⟨z, hp.mul_left_cancel ?_⟩
  have := congrArg (Localization.awayNatCastMap p
    ((WittVector.frobenius : WittVector p S →+* WittVector p S) ^ r)) hz
  rw [Localization.awayNatCastMap_algebraMap, RingHom.coe_pow,
    WittVector.iterate_frobenius_iterate_verschiebung, map_mul, ← hw, map_mul, map_pow, map_pow,
    Localization.awayNatCastMap_algebraMap,
    map_natCast ((WittVector.frobenius : WittVector p S →+* WittVector p S) ^ r)] at this
  rw [← this, pow_add]
  ring

/-- Let `S` be a ring of characteristic `p`. A Witt vector `x` over `S` whose coordinates `x_i`, for
`i < n`, are nilpotent and whose coordinate `x_n` is a unit becomes a unit in `W(S)[1/p]`. -/
theorem isUnit_algebraMap_away_of_isNilpotent_coeff {S : Type*} [CommRing S] [CharP S p]
    {x : WittVector p S} {n : ℕ} (hx : ∀ i < n, IsNilpotent (x.coeff i))
    (hxn : IsUnit (x.coeff n)) :
    IsUnit (algebraMap _ (Localization.Away (p : WittVector p S)) x) := by
  obtain ⟨k, hk⟩ : ∃ k, ∀ i < n, x.coeff i ^ k = 0 := by
    choose! e he using hx
    exact ⟨∑ i ∈ Finset.range n, e i, fun i hi ↦ pow_eq_zero_of_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)) (he i hi)⟩
  -- For `j = n + k` the vector `F ^ j x` is `p ^ n` times a unit `z`, with inverse `w`. It follows
  -- that `x * V ^ j w = p ^ (n + j)`.
  set z := (WittVector.frobenius^[k] x).shift n
  have hz : WittVector.verschiebung^[n] z = WittVector.frobenius^[k] x :=
    .symm <| WittVector.eq_iterate_verschiebung fun i hi ↦ by
      rw [WittVector.iterate_frobenius_coeff]
      exact pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (hk i hi)
  obtain ⟨w, hw⟩ : ∃ w, z * w = 1 := (WittVector.isUnit_iff_isUnit_coeff_zero.mpr (by
    rw [WittVector.shift_coeff, WittVector.iterate_frobenius_coeff, add_zero]
    exact hxn.pow _)).exists_right_inv
  have hF : WittVector.frobenius^[n + k] x = z * (p : WittVector p S) ^ n := by
    rw [Function.iterate_add_apply, ← hz, ← WittVector.verschiebung_frobenius_comm.iterate_iterate,
      WittVector.iterate_verschiebung_iterate_frobenius]
  have hp : WittVector.frobenius^[n + k] ((p : WittVector p S) ^ n) = (p : WittVector p S) ^ n := by
    simp [← RingHom.coe_pow]
  have hj : x * WittVector.verschiebung^[n + k] w = (p : WittVector p S) ^ (n + (n + k)) := by
    rw [mul_comm, WittVector.iterate_verschiebung_mul_left, hF, ← mul_assoc, mul_comm w, hw,
      one_mul, ← hp, WittVector.iterate_verschiebung_iterate_frobenius, pow_add _ n (n + k)]
  refine isUnit_of_mul_isUnit_left (y := algebraMap _ _ (WittVector.verschiebung^[n + k] w)) ?_
  rw [← map_mul, hj, map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit _).pow _

/-- **Perfect fields detect units of `W(S)[1/p]`.** Let `S` be a ring with `p = 0`. An element of
`W(S)[1/p]` whose images in `W(K)[1/p]`, for all ring maps from `S` to perfect fields `K` of
characteristic `p`, have the same finite valuation `n` is a unit. The perfect fields may be taken in
the universe of `S`. -/
theorem isUnit_of_forall_awayAddVal_eq {S : Type u} [CommRing S]
    (hp : (p : S) = 0) {x : Localization.Away (p : WittVector p S)} {n : ℤ}
    (hx : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      awayAddVal p K (Localization.awayNatCastMap p (WittVector.map φ) x) = n) : IsUnit x := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · have : Subsingleton (Localization.Away (p : WittVector p S)) :=
      Module.subsingleton (WittVector p S) _
    exact isUnit_of_subsingleton x
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  obtain ⟨N, y, hy⟩ := IsLocalization.Away.surj (p : WittVector p S) x
  have hK ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K) :
      awayAddVal p K (algebraMap _ _ (WittVector.map φ y)) = (n + N : ℤ) := by
    rw [← Localization.awayNatCastMap_algebraMap, ← hy]
    simp [AddValuation.map_mul, AddValuation.map_pow, hx φ]
  obtain ⟨P, hP⟩ := Ideal.exists_maximal S
  obtain ⟨M, hM⟩ : ∃ M : ℕ, n + N = M := by
    obtain ⟨K, _, _, _, φ, -⟩ := P.exists_ringHom_perfectField_ker_eq hp
    have := integers_awayAddVal.zero_le_map_algebraMap (WittVector.map φ y)
    rw [hK] at this
    exact Int.eq_ofNat_of_zero_le (by exact_mod_cast this)
  have hcoeff ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K) :=
    WittVector.associated_p_pow_iff.mp (awayAddVal_algebraMap_eq_natCast_iff.mp
      ((hK φ).trans (by rw [hM, WithTop.coe_natCast]) : _ = ((M : ℕ) : WithTop ℤ)))
  refine isUnit_of_mul_isUnit_left (hy ▸ isUnit_algebraMap_away_of_isNilpotent_coeff (n := M)
    (fun i hi ↦ nilpotent_iff_mem_prime.mpr fun Q hQ ↦ ?_) ?_)
  · obtain ⟨K, _, _, _, φ, rfl⟩ := Q.exists_ringHom_perfectField_ker_eq hp
    simpa [RingHom.mem_ker] using (hcoeff φ).1 i hi
  · by_contra hu
    obtain ⟨Q, hQ, hyQ⟩ := exists_max_ideal_of_mem_nonunits hu
    obtain ⟨K, _, _, _, φ, hφ⟩ := Q.exists_ringHom_perfectField_ker_eq hp
    refine (hcoeff φ).2.ne_zero ?_
    rwa [← hφ, RingHom.mem_ker, ← WittVector.map_coeff] at hyQ

end Away

end TauCeti.WittVector

/-! ### Maps of coefficient rings -/

namespace TauCeti.WittVector.FractionRing

open _root_.WittVector.FractionRing (frobenius_algebraMap)

section Map

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [IsDomain k] [CharP k p]
  {L : Type*} [CommRing L] [IsDomain L] [CharP L p]

/-- An injective map of domains induces a map of their Witt vector fraction fields. -/
noncomputable def map (i : k →+* L) (hi : Function.Injective i) : K(p, k) →+* K(p, L) :=
  IsFractionRing.map (j := _root_.WittVector.map i)
    (_root_.WittVector.map_injective (p := p) i hi)

omit [IsDomain k] [CharP k p] in
/-- The map of fraction fields agrees with the Witt vector map on integral inputs. -/
@[simp]
theorem map_algebraMap (i : k →+* L) (hi : Function.Injective i) {a : WittVector p k} :
    map (p := p) i hi (algebraMap (WittVector p k) K(p, k) a) =
      algebraMap (WittVector p L) K(p, L) (_root_.WittVector.map i a) := by
  rw [map, TauCeti.IsFractionRing.map_algebraMap]

omit [IsDomain k] in
/-- The map of fraction fields commutes with Frobenius over perfect rings. -/
@[simp]
theorem map_frobenius [PerfectRing k p] [PerfectRing L p]
    (i : k →+* L) (hi : Function.Injective i) (x : K(p, k)) :
    map (p := p) i hi (φ(p, k) x) = φ(p, L) (map (p := p) i hi x) := by
  have h : (map (p := p) i hi).comp φ(p, k) = φ(p, L).comp (map (p := p) i hi) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (WittVector p k))
    refine RingHom.ext fun a ↦ ?_
    simp only [RingHom.comp_apply, frobenius_algebraMap, map_algebraMap,
      _root_.WittVector.map_frobenius]
  exact DFunLike.congr_fun h x

end Map

end TauCeti.WittVector.FractionRing
