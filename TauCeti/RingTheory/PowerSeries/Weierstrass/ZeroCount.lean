/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree
public import TauCeti.RingTheory.PowerSeries.Entire.GoodZero
public import TauCeti.RingTheory.PowerSeries.Map
public import TauCeti.RingTheory.PowerSeries.MulDistinguished
public import TauCeti.RingTheory.PowerSeries.Restricted.Taylor
public import TauCeti.RingTheory.PowerSeries.RootBound
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscPreparation
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Preparation
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Multiplicities and numbers of zeros of restricted power series

Let `K` be an ultrametric normed field, `f` a nonzero power series over `K` restricted at a
radius `r`, and `L` a complete normed field extension of `K`. The *multiplicity* of a zero
`x ∈ L` of `f` is the order at `0` of the translated series `f(x + T)`, the Taylor translate
`PowerSeries.taylor x f` of `f` read over `L`. Its coefficients are the values at `x` of the Hasse
derivatives of `f`, so the multiplicity is also the index of the first Hasse derivative not
vanishing at `x` (`PowerSeries.isGoodZero_iff_order_taylor_eq`). No factorial is inverted, so this
is the right notion in every characteristic, including for inseparable polynomials. The definition
involves no radius: the multiplicity at `x` is the same for every radius `r ≥ ‖x‖` at which `f` is
restricted.

Weierstrass preparation writes `f = e * P` with `e` a unit of the ring of series restricted at `r`
and `P` a polynomial. Taylor translation by a point `x` of the closed disc is multiplicative, and
the translate of `e` has the nonzero constant term `e(x)`, so the multiplicity of `f` at `x` is the
root multiplicity of `x` as a root of `P`. Hence the zeros of `f` in the closed disc of `L`,
counted with multiplicity, form a finite multiset, the zero multiset of `f` on that disc: it
consists of the roots of `P` in `L` of norm at most `r`. Let `d` be the distinguished degree of `f`
at `r` (the last index whose weighted coefficient norm `‖aₙ‖ rⁿ` attains the Gauss norm) and `l`
its lowest dominant degree (the first such index). Then there are at most `d` zeros in the closed
disc and at most `l` in the open disc `‖x‖ < r`; these bounds, the multiplicities and the
membership criterion hold at every radius `r`. If `r ≥ 0` and `P` splits over `L`, in particular
if `L` is algebraically closed, the bounds are equalities, and there are exactly `d - l` zeros on
the sphere `‖x‖ = r`. If moreover `r ≥ 0` and `P` is monic of degree `d`, all its roots lie in the
closed disc. All counts include the zero `x = 0`. For `ℂ_p` these are the exact zero counts of
`p`-adic analytic functions on closed and open discs.

These counts refine Strassmann's bound
`TauCeti.PowerSeries.IsDistinguished.encard_setOf_evalAt_eq_zero_le` for the number of distinct
zeros. At a radius on the boundary of convergence they are stated through the active indices `d`
and `l` themselves, since the shape of the Newton polygon alone does not determine the number of
boundary zeros.

## Main definitions

* `PowerSeries.zeroMultiset f r L`: the zeros of `f` in the closed disc `‖x‖ ≤ r` of `L`, each
  repeated as often as its multiplicity.

## Main results

* `TauCeti.PowerSeries.order_taylor_mul_eq_rootMultiplicity`: on the closed disc, the
  multiplicity of a zero of `e * P` is its root multiplicity for `P`.
* `TauCeti.PowerSeries.order_taylor_map_eq_rootMultiplicity`: the same in a complete normed field
  extension.
* `TauCeti.PowerSeries.IsDistinguished.card_filter_roots_map_norm_le_le`,
  `TauCeti.PowerSeries.IsDistinguished.card_filter_roots_map_norm_le_eq`,
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_roots_map_norm_lt_le`,
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_roots_map_norm_lt_eq` and
  `TauCeti.PowerSeries.card_filter_roots_map_norm_eq_eq`: the roots of the preparation polynomial
  in the closed disc and in the open disc number at most, and when it splits exactly, the
  distinguished and the lowest dominant degree of the series; when it splits, the roots on the
  sphere number the difference.
* `PowerSeries.norm_le_of_mem_zeroMultiset`,
  `PowerSeries.zeroMultiset_eq_of_order_taylor_eq` and
  `PowerSeries.IsRestricted.order_taylor_eq_count_zeroMultiset`: the zero multiset lies in the
  closed disc, is the only multiset there with the multiplicities of `f`, and has them.
* `PowerSeries.zeroMultiset_zero`: the zero series has the zero multiset `0`.
* `PowerSeries.zeroMultiset_eq_zero_of_neg`: the zero multiset is `0` at a negative radius.
* `PowerSeries.zeroMultiset_zero_right`: at the radius `0` it consists of `0`, repeated as often as
  the order of `f`.
* `PowerSeries.zeroMultiset_map`: the zero multiset does not change when the coefficients are read
  in an intermediate field, so none of the counts assumes that `K` is complete.
* `PowerSeries.IsRestricted.mem_zeroMultiset_iff`: its points are exactly the zeros of `f` in the
  closed disc.
* `PowerSeries.IsRestricted.filter_zeroMultiset_eq`: the zero multiset on a smaller disc consists
  of the points of the zero multiset on a larger disc lying in the smaller one.
* `TauCeti.PowerSeries.zeroMultiset_eq_filter_roots_map`: the zero multiset of `e * P` consists of
  the roots of `P` in `L` in the closed disc.
* `TauCeti.PowerSeries.IsDistinguished.zeroMultiset_eq_roots_map`: at a radius `r ≥ 0` it is the
  multiset of all roots in `L` of any monic preparation polynomial.
* `TauCeti.PowerSeries.IsDistinguished.card_zeroMultiset_le`,
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_zeroMultiset_norm_lt_le`: the zero multiset
  has at most `d` elements, of which at most `l` lie in the open disc.
* `TauCeti.PowerSeries.IsDistinguished.card_zeroMultiset_eq_of_splits`,
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_zeroMultiset_norm_lt_eq_of_splits` and
  `TauCeti.PowerSeries.card_filter_zeroMultiset_norm_eq_eq_of_splits`: at a radius `r ≥ 0`, if a
  preparation polynomial splits over `L`, exactly `d` zeros in the closed disc, `l` in the open
  disc and `d - l` on the sphere.
* `TauCeti.PowerSeries.IsDistinguished.card_zeroMultiset_eq`,
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_zeroMultiset_norm_lt_eq` and
  `TauCeti.PowerSeries.card_filter_zeroMultiset_norm_eq_eq`: the same counts at a radius `r ≥ 0`
  over an algebraically closed `L`.
* `TauCeti.PowerSeries.IsDiscPreparation.zeroMultiset_eq_roots_map`,
  `TauCeti.PowerSeries.IsDiscPreparation.map_eq_prod_zeroMultiset` and
  `TauCeti.PowerSeries.IsDiscPreparation.eq_prod_zeroMultiset`: at a radius `r ≥ 0`, the zeros on
  the closed disc are the
  roots of the polynomial factor `P` of the normalised preparation `f = P * U`, and when `P` splits
  it is the product of the factors `1 - α⁻¹ X` over them.
* `PowerSeries.IsRestricted.exists_isDiscPreparation_prod_zeroMultiset`: over an algebraically
  closed field, that product is the polynomial factor of a normalised disc preparation.

## References

* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §5.2.2.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §§1 and 3.
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Chapter IV §4.
-/

public section

namespace TauCeti.PowerSeries

section ZeroMultiset

variable {K : Type*} [NormedField K]

open Classical in
/-- The **zero multiset** of `f` on the closed disc `‖x‖ ≤ r` of a normed field extension `L`:
the multiset of points of that disc in which each `x` occurs as often as the multiplicity of `f`
at `x`, the order of the Taylor translate of `f` at `x`. It is unique when it exists
(`PowerSeries.zeroMultiset_eq_of_order_taylor_eq`), and it exists when `f` is a nonzero series
over an ultrametric field restricted at `r` and `L` is complete
(`PowerSeries.IsRestricted.order_taylor_eq_count_zeroMultiset`); otherwise it is `0`. -/
noncomputable def _root_.PowerSeries.zeroMultiset (f : PowerSeries K) (r : ℝ) (L : Type*)
    [NormedField L] [NormedAlgebra K L] : Multiset L :=
  if h : ∃ Z : Multiset L, (∀ z ∈ Z, ‖z‖ ≤ r) ∧ ∀ x : L, ‖x‖ ≤ r →
      (_root_.PowerSeries.taylor x (_root_.PowerSeries.map (algebraMap K L) f)).order = Z.count x
  then h.choose else 0

variable {L : Type*} [NormedField L] [NormedAlgebra K L] {f : PowerSeries K} {r : ℝ}

/-- The zero multiset of `f` on the closed disc of radius `r` lies in that disc. -/
theorem _root_.PowerSeries.norm_le_of_mem_zeroMultiset {x : L} (hx : x ∈ f.zeroMultiset r L) :
    ‖x‖ ≤ r := by
  unfold _root_.PowerSeries.zeroMultiset at hx
  split_ifs at hx with h
  · exact h.choose_spec.1 x hx
  · simp at hx

/-- A multiset of points of the closed disc of radius `r` whose multiplicities are those of the
zeros of `f` is the zero multiset of `f` on that disc. -/
theorem _root_.PowerSeries.zeroMultiset_eq_of_order_taylor_eq [DecidableEq L] {Z : Multiset L}
    (hZ : ∀ z ∈ Z, ‖z‖ ≤ r)
    (hZf : ∀ x : L, ‖x‖ ≤ r →
      (_root_.PowerSeries.taylor x (_root_.PowerSeries.map (algebraMap K L) f)).order =
        Z.count x) :
    f.zeroMultiset r L = Z := by
  unfold _root_.PowerSeries.zeroMultiset
  split_ifs with h
  · have hc : ∀ x : L, ‖x‖ ≤ r →
        (_root_.PowerSeries.taylor x (_root_.PowerSeries.map (algebraMap K L) f)).order =
          h.choose.count x := fun x hx ↦ by convert h.choose_spec.2 x hx
    ext x
    by_cases hx : ‖x‖ ≤ r
    · exact_mod_cast (hc x hx).symm.trans (hZf x hx)
    · rw [Multiset.count_eq_zero.mpr fun h' ↦ hx (h.choose_spec.1 x h'),
        Multiset.count_eq_zero.mpr fun h' ↦ hx (hZ x h')]
  · exact absurd ⟨Z, hZ, fun x hx ↦ by convert hZf x hx⟩ h

/-- **Base change.** The zeros in `L` of a series over `K` are the zeros of the series with its
coefficients read in an intermediate field `K'`. -/
@[simp]
theorem _root_.PowerSeries.zeroMultiset_map {K' : Type*} [NormedField K'] [NormedAlgebra K K']
    [NormedAlgebra K' L] [IsScalarTower K K' L] (f : PowerSeries K) (r : ℝ) :
    (_root_.PowerSeries.map (algebraMap K K') f).zeroMultiset r L = f.zeroMultiset r L := by
  have h : _root_.PowerSeries.map (algebraMap K' L) (_root_.PowerSeries.map (algebraMap K K') f) =
      _root_.PowerSeries.map (algebraMap K L) f := by
    rw [IsScalarTower.algebraMap_eq K K' L, _root_.PowerSeries.map_comp, RingHom.comp_apply]
  unfold _root_.PowerSeries.zeroMultiset
  rw [h]

/-- The zero series has the zero multiset `0`: no point of the disc has a finite multiplicity. -/
@[simp]
theorem _root_.PowerSeries.zeroMultiset_zero (r : ℝ) :
    (0 : PowerSeries K).zeroMultiset r L = 0 := by
  unfold _root_.PowerSeries.zeroMultiset
  split_ifs with h
  · refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
    simpa using h.choose_spec.2 x (h.choose_spec.1 x hx)
  · rfl

/-- At a negative radius the closed disc is empty, and so is the zero multiset. -/
theorem _root_.PowerSeries.zeroMultiset_eq_zero_of_neg (hr : r < 0) : f.zeroMultiset r L = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x hx ↦
    ((norm_nonneg x).trans (_root_.PowerSeries.norm_le_of_mem_zeroMultiset hx)).not_gt hr

/-- At the radius `0` the closed disc is the point `0`, so the zero multiset of `f` consists of
`0`, repeated as often as the order of `f`. For `f = 0` it is empty. -/
@[simp]
theorem _root_.PowerSeries.zeroMultiset_zero_right :
    f.zeroMultiset 0 L = Multiset.replicate f.order.toNat 0 := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have hf : _root_.PowerSeries.map (algebraMap K L) f ≠ 0 :=
    (_root_.PowerSeries.map_eq_zero f (algebraMap K L)).not.mpr hf0
  have hn : (_root_.PowerSeries.map (algebraMap K L) f).order.toNat = f.order.toNat := by
    congr 1
    exact _root_.PowerSeries.order_map_of_injective (algebraMap K L).injective f
  refine _root_.PowerSeries.zeroMultiset_eq_of_order_taylor_eq
    (fun z hz ↦ by simp [Multiset.eq_of_mem_replicate hz]) fun x hx ↦ ?_
  obtain rfl := norm_le_zero_iff.mp hx
  rw [← hn, Multiset.count_replicate_self, _root_.PowerSeries.taylor_zero,
    _root_.PowerSeries.coe_toNat_order hf]

/-- At the radius `0` the zero multiset of a series with nonzero constant term is empty. -/
theorem _root_.PowerSeries.zeroMultiset_zero_right_of_constantCoeff_ne_zero
    (h : _root_.PowerSeries.constantCoeff f ≠ 0) : f.zeroMultiset 0 L = 0 := by
  rw [_root_.PowerSeries.zeroMultiset_zero_right,
    _root_.PowerSeries.order_eq_zero_iff_constantCoeff_ne_zero.mpr h, ENat.toNat_zero,
    Multiset.replicate_zero]

end ZeroMultiset

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r : ℝ}

/-- **Multiplicities of zeros on a closed disc.** Let `e` be a unit of the ring of series over a
complete ultrametric normed field restricted at `r`, and `P` a nonzero polynomial. At every point
`x` with `‖x‖ ≤ r`, the multiplicity of `e * P` at `x`, the order of its Taylor translate at `x`,
is the multiplicity of `x` as a root of `P`. -/
theorem order_taylor_mul_eq_rootMultiplicity [CompleteSpace K]
    {e : PowerSeries.IsRestricted.subring (R := K) r} (he : IsUnit e) {P : Polynomial K}
    (hP : P ≠ 0) {x : K} (hx : ‖x‖ ≤ r) :
    (_root_.PowerSeries.taylor x ((e : PowerSeries K) * P)).order = P.rootMultiplicity x := by
  -- The translate of the unit has the nonzero constant term `e(x)`.
  have hu : (e : PowerSeries K).evalAt x ≠ 0 := by
    simpa using (he.map (_root_.PowerSeries.IsRestricted.evalAtHom K hx)).ne_zero
  have h0 : (_root_.PowerSeries.taylor x (e : PowerSeries K)).order = 0 := by
    simpa using (_root_.PowerSeries.order_eq_nat (n := 0)).mpr
      ⟨by simpa using hu, fun i hi ↦ absurd hi i.not_lt_zero⟩
  rw [_root_.PowerSeries.IsRestricted.taylor_mul e.property (isRestricted_polynomial P) hx,
    _root_.PowerSeries.order_mul, h0, zero_add]
  exact _root_.PowerSeries.isGoodZero_iff_order_taylor_eq.mp
    (_root_.PowerSeries.isGoodZero_coe_iff_of_field.mpr ⟨hP, rfl⟩)

variable {L : Type*} [NormedField L] [NormedAlgebra K L] {d l : ℕ}
  {f : PowerSeries K} {e : PowerSeries.IsRestricted.subring (R := K) r} {P : Polynomial K}

/-- Over a normed field extension `L`, the factorization `f = e * P` becomes the factorization of
the mapped series into the mapped unit and the mapped polynomial. -/
private theorem map_eq_restrictedMap_mul [IsUltrametricDist L]
    (hf : (e : PowerSeries K) * P = f) :
    ∃ e' : PowerSeries.IsRestricted.subring (R := L) r, (IsUnit e → IsUnit e') ∧
      _root_.PowerSeries.map (algebraMap K L) f =
        (e' : PowerSeries L) * (P.map (algebraMap K L) : Polynomial L) := by
  have hφ : ∀ a : K, ‖algebraMap K L a‖ ≤ 1 * ‖a‖ := fun a ↦ by rw [norm_algebraMap', one_mul]
  refine ⟨TauCeti.MvPowerSeries.restrictedMap (algebraMap K L) hφ e, fun he ↦ he.map _, ?_⟩
  rw [← hf, map_mul, ← coe_restrictedMap_powerSeries _ hφ, Polynomial.polynomial_map_coe]

/-- The mapped polynomial factor has the lowest dominant degree of the series. -/
private theorem IsLowestDominant.map_polynomial (hl : IsLowestDominant r l f) (hr : 0 < r)
    (he : IsUnit e) (hf : (e : PowerSeries K) * P = f) :
    IsLowestDominant r l (P.map (algebraMap K L) : PowerSeries L) := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨e', he', hmap⟩ := map_eq_restrictedMap_mul (L := L) hf
  have h := hl.map (algebraMap K L) (norm_algebraMap' L)
  rw [hmap] at h
  exact h.of_isUnit_mul hr (he' he)

/-- The mapped polynomial factor has the distinguished degree of the series. -/
private theorem IsDistinguished.map_polynomial (hd : IsDistinguished r d f) (hr : 0 < r)
    (he : IsUnit e) (hf : (e : PowerSeries K) * P = f) :
    IsDistinguished r d (P.map (algebraMap K L) : PowerSeries L) := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨e', he', hmap⟩ := map_eq_restrictedMap_mul (L := L) hf
  have h := hd.map (algebraMap K L) (norm_algebraMap' L)
  rw [hmap] at h
  exact h.of_isUnit_mul hr (he' he)

/-- **Zeros in the open disc.** Let `f = e * P` over an ultrametric normed field `K`, with `e` a
series restricted at `r`, and let `l` be the lowest dominant degree of `f` at `r`. In any normed
field extension `L`, the polynomial `P` has at most `l` roots `x` with `‖x‖ < r`, counted with
multiplicity. -/
theorem IsLowestDominant.card_filter_roots_map_norm_lt_le (hl : IsLowestDominant r l f)
    (hf : (e : PowerSeries K) * P = f) :
    ((P.map (algebraMap K L)).roots.filter (‖·‖ < r)).card ≤ l := by
  rcases lt_or_ge 0 r with hr | hr
  · have : IsUltrametricDist L := .of_normedAlgebra K
    obtain ⟨e', -, hmap⟩ := map_eq_restrictedMap_mul (L := L) hf
    have h := hl.map (algebraMap K L) (norm_algebraMap' L)
    rw [hmap] at h
    obtain ⟨i, hi⟩ := exists_isLowestDominant hr e'.property (left_ne_zero_of_mul h.ne_zero)
    obtain ⟨j, hj⟩ := exists_isLowestDominant hr (isRestricted_polynomial _)
      (right_ne_zero_of_mul h.ne_zero)
    rw [h.unique (hi.mul hj hr (norm_mul _ _))]
    exact hj.card_filter_roots_norm_lt_le.trans (Nat.le_add_left _ _)
  · rw [Multiset.filter_eq_nil.mpr fun x _ hx ↦ (hx.trans_le hr).not_ge (norm_nonneg x)]
    simp

/-- **Zeros in the open disc, split case.** Let `f = e * P` over an ultrametric normed field `K`,
with `e` a unit of the ring of series restricted at `r ≥ 0`, and let `l` be the lowest dominant
degree of `f` at `r`. In any normed field extension `L` over which `P` splits, `P` has exactly `l`
roots `x` with `‖x‖ < r`, counted with multiplicity. -/
theorem IsLowestDominant.card_filter_roots_map_norm_lt_eq (hl : IsLowestDominant r l f)
    (hr : 0 ≤ r) (he : IsUnit e) (hf : (e : PowerSeries K) * P = f)
    (hs : (P.map (algebraMap K L)).Splits) :
    ((P.map (algebraMap K L)).roots.filter (‖·‖ < r)).card = l := by
  rcases hr.eq_or_lt with rfl | hr
  · obtain rfl := hl.eq_zero_of_radius_eq_zero
    exact Nat.le_zero.mp (hl.card_filter_roots_map_norm_lt_le hf)
  have : IsUltrametricDist L := .of_normedAlgebra K
  exact (hl.map_polynomial hr he hf).card_filter_roots_norm_lt_eq hr.le hs

/-- **Zeros in the closed disc.** Let `f = e * P` over an ultrametric normed field `K`, with `e` a
series restricted at `r`, and let `d` be the distinguished degree of `f` at `r`. In any normed field
extension `L`, the polynomial `P` has at most `d` roots `x` with `‖x‖ ≤ r`, counted with
multiplicity. -/
theorem IsDistinguished.card_filter_roots_map_norm_le_le (hd : IsDistinguished r d f)
    (hf : (e : PowerSeries K) * P = f) :
    ((P.map (algebraMap K L)).roots.filter (‖·‖ ≤ r)).card ≤ d := by
  rcases lt_or_ge 0 r with hr | hr
  · have : IsUltrametricDist L := .of_normedAlgebra K
    obtain ⟨e', -, hmap⟩ := map_eq_restrictedMap_mul (L := L) hf
    have h := hd.map (algebraMap K L) (norm_algebraMap' L)
    rw [hmap] at h
    obtain ⟨i, hi⟩ := exists_isDistinguished hr e'.property (left_ne_zero_of_mul h.ne_zero)
    obtain ⟨j, hj⟩ := exists_isDistinguished hr (isRestricted_polynomial _)
      (right_ne_zero_of_mul h.ne_zero)
    rw [h.unique (hi.mul hj hr (norm_mul _ _))]
    exact hj.card_filter_roots_norm_le_le.trans (Nat.le_add_left _ _)
  · rw [Multiset.filter_eq_nil.mpr fun x hx hxr ↦ ?_]
    · simp
    obtain rfl := le_antisymm hr ((norm_nonneg x).trans hxr)
    obtain rfl := norm_le_zero_iff.mp hxr
    refine hd.constantCoeff_ne_zero_of_radius_eq_zero (hf ▸ ?_)
    have hP := Polynomial.coeff_zero_eq_zero_of_zero_isRoot (Polynomial.mem_roots'.mp hx).2
    rw [Polynomial.coeff_map, map_eq_zero] at hP
    simp [hP]

/-- **Zeros in the closed disc, split case.** Let `f = e * P` over an ultrametric normed field `K`,
with `e` a unit of the ring of series restricted at `r ≥ 0`, and let `d` be the distinguished
degree of `f` at `r`. In any normed field extension `L` over which `P` splits, `P` has exactly `d`
roots `x` with `‖x‖ ≤ r`, counted with multiplicity. -/
theorem IsDistinguished.card_filter_roots_map_norm_le_eq (hd : IsDistinguished r d f)
    (hr : 0 ≤ r) (he : IsUnit e) (hf : (e : PowerSeries K) * P = f)
    (hs : (P.map (algebraMap K L)).Splits) :
    ((P.map (algebraMap K L)).roots.filter (‖·‖ ≤ r)).card = d := by
  rcases hr.eq_or_lt with rfl | hr
  · obtain rfl := hd.eq_zero_of_radius_eq_zero
    exact Nat.le_zero.mp (hd.card_filter_roots_map_norm_le_le hf)
  have : IsUltrametricDist L := .of_normedAlgebra K
  exact (hd.map_polynomial hr he hf).card_filter_roots_norm_le_eq hr.le hs

/-- **Zeros on the sphere, split case.** Let `f = e * P` over an ultrametric normed field `K`, with
`e` a unit of the ring of series restricted at `r ≥ 0`, and let `d` and `l` be the distinguished
and lowest dominant degrees of `f` at `r`. In any normed field extension `L` over which `P`
splits, `P` has exactly `d - l` roots `x` with `‖x‖ = r`, counted with multiplicity. -/
theorem card_filter_roots_map_norm_eq_eq (hd : IsDistinguished r d f)
    (hl : IsLowestDominant r l f) (hr : 0 ≤ r) (he : IsUnit e) (hf : (e : PowerSeries K) * P = f)
    (hs : (P.map (algebraMap K L)).Splits) :
    ((P.map (algebraMap K L)).roots.filter (‖·‖ = r)).card = d - l := by
  rcases hr.eq_or_lt with rfl | hr
  · obtain rfl := hd.eq_zero_of_radius_eq_zero
    rw [Nat.zero_sub, ← Nat.le_zero]
    exact (Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ ↦ le_of_eq)).trans
      (hd.card_filter_roots_map_norm_le_le hf)
  have : IsUltrametricDist L := .of_normedAlgebra K
  exact card_filter_roots_norm_eq_eq (hd.map_polynomial hr he hf) (hl.map_polynomial hr he hf)
    hr.le hs

variable [CompleteSpace L]

/-- **Multiplicities of zeros in an extension.** Let `f = e * P` over an ultrametric normed field
`K`, with `e` a unit of the ring of series restricted at `r` and `P` a nonzero polynomial.
In any complete normed field extension `L` of `K`, at every point `x` with `‖x‖ ≤ r`, the
multiplicity of `f` at `x` is the multiplicity of `x` as a root of `P`. -/
theorem order_taylor_map_eq_rootMultiplicity (he : IsUnit e) (hP : P ≠ 0)
    (hf : (e : PowerSeries K) * P = f) {x : L} (hx : ‖x‖ ≤ r) :
    (_root_.PowerSeries.taylor x (_root_.PowerSeries.map (algebraMap K L) f)).order =
      (P.map (algebraMap K L)).rootMultiplicity x := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨e', he', hmap⟩ := map_eq_restrictedMap_mul (L := L) hf
  rw [hmap]
  exact order_taylor_mul_eq_rootMultiplicity (he' he)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hP) hx

/-- **The zero multiset of a factorization.** Let `f = e * P` over an ultrametric normed field,
with `e` a unit of the ring of series restricted at `r`. In any complete normed field extension `L`,
the zero multiset of `f` on the closed disc of radius `r` consists of the roots of `P` in `L` of
norm at most `r`. -/
theorem zeroMultiset_eq_filter_roots_map (he : IsUnit e) (hf : (e : PowerSeries K) * P = f) :
    f.zeroMultiset r L = (P.map (algebraMap K L)).roots.filter (‖·‖ ≤ r) := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · subst hf
    simp
  refine _root_.PowerSeries.zeroMultiset_eq_of_order_taylor_eq
    (fun z hz ↦ (Multiset.mem_filter.mp hz).2) fun x hx ↦ ?_
  rw [order_taylor_map_eq_rootMultiplicity he hP hf hx,
    Multiset.count_filter_of_pos (p := (‖·‖ ≤ r)) hx, Polynomial.count_roots]

/-- **The zero multiset is the root multiset.** Let `f = e * P` over an ultrametric normed field,
with `e` a unit of the ring of series restricted at `r ≥ 0` and `P` monic of the distinguished
degree `d` of `f` at `r`. In any complete normed field extension `L`, the zero multiset of `f` on
the closed disc of radius `r` is the multiset of roots of `P` in `L`. -/
theorem IsDistinguished.zeroMultiset_eq_roots_map (hd : IsDistinguished r d f) (hr : 0 ≤ r)
    (he : IsUnit e) (hP : P.IsMonicOfDegree d) (hf : (e : PowerSeries K) * P = f) :
    f.zeroMultiset r L = (P.map (algebraMap K L)).roots := by
  rw [zeroMultiset_eq_filter_roots_map he hf, Multiset.filter_eq_self]
  intro z hz
  rcases hr.eq_or_lt with rfl | hr
  · obtain rfl := hd.eq_zero_of_radius_eq_zero
    rw [Polynomial.isMonicOfDegree_zero_iff.mp hP, Polynomial.map_one, Polynomial.roots_one] at hz
    exact absurd hz (Multiset.notMem_zero z)
  have : IsUltrametricDist L := .of_normedAlgebra K
  exact (hd.map_polynomial hr he hf).norm_le_of_eval_eq_zero (MulHomClass.isPowMul normHom) hr
    (hP.map (algebraMap K L)) (Polynomial.mem_roots'.mp hz).2

/-- **Exactly `d` zeros in the closed disc, split case.** Let `f = e * P` over an ultrametric
normed field, with `e` a unit of the ring of series restricted at `r ≥ 0`, and let `d` be the
distinguished degree of `f` at `r`. In any complete normed field extension over which `P` splits,
the zeros of `f` in the closed disc of radius `r`, counted with multiplicity, number exactly `d`. -/
theorem IsDistinguished.card_zeroMultiset_eq_of_splits (hd : IsDistinguished r d f)
    (hr : 0 ≤ r) (he : IsUnit e) (hf : (e : PowerSeries K) * P = f)
    (hs : (P.map (algebraMap K L)).Splits) : (f.zeroMultiset r L).card = d := by
  rw [zeroMultiset_eq_filter_roots_map he hf]
  exact hd.card_filter_roots_map_norm_le_eq hr he hf hs

/-- **Exactly `l` zeros in the open disc, split case.** Let `f = e * P` over an ultrametric normed
field, with `e` a unit of the ring of series restricted at `r ≥ 0`, and let `l` be the lowest
dominant degree of `f` at `r`. In any complete normed field extension over which `P` splits, the
zeros of `f` in the open disc of radius `r`, counted with multiplicity, number exactly `l`. -/
theorem IsLowestDominant.card_filter_zeroMultiset_norm_lt_eq_of_splits
    (hl : IsLowestDominant r l f) (hr : 0 ≤ r) (he : IsUnit e)
    (hf : (e : PowerSeries K) * P = f) (hs : (P.map (algebraMap K L)).Splits) :
    ((f.zeroMultiset r L).filter (‖·‖ < r)).card = l := by
  rw [zeroMultiset_eq_filter_roots_map he hf, Multiset.filter_filter,
    Multiset.filter_congr (q := (‖·‖ < r)) fun x _ ↦ and_iff_left_of_imp le_of_lt]
  exact hl.card_filter_roots_map_norm_lt_eq hr he hf hs

/-- **Exactly `d - l` zeros on the sphere, split case.** Let `f = e * P` over an ultrametric normed
field, with `e` a unit of the ring of series restricted at `r ≥ 0`, and let `d` and `l` be the
distinguished and lowest dominant degrees of `f` at `r`. In any complete normed field extension
over which `P` splits, the zeros `x` of `f` with `‖x‖ = r`, counted with multiplicity, number
exactly `d - l`. -/
theorem card_filter_zeroMultiset_norm_eq_eq_of_splits (hd : IsDistinguished r d f)
    (hl : IsLowestDominant r l f) (hr : 0 ≤ r) (he : IsUnit e)
    (hf : (e : PowerSeries K) * P = f) (hs : (P.map (algebraMap K L)).Splits) :
    ((f.zeroMultiset r L).filter (‖·‖ = r)).card = d - l := by
  rw [zeroMultiset_eq_filter_roots_map he hf, Multiset.filter_filter,
    Multiset.filter_congr (q := (‖·‖ = r)) fun x _ ↦ and_iff_left_of_imp le_of_eq]
  exact card_filter_roots_map_norm_eq_eq hd hl hr he hf hs

omit [IsUltrametricDist K] in
/-- Weierstrass preparation over a complete extension `L` of a series with coefficients in `K`. The
field `K` need not be complete. -/
private theorem IsDistinguished.exists_isUnit_isMonicOfDegree_mul_eq_map [IsUltrametricDist L]
    (hd : IsDistinguished r d f) (hr : 0 < r) (hfr : f.IsRestricted r) :
    ∃ (e : PowerSeries.IsRestricted.subring (R := L) r) (P : Polynomial L), IsUnit e ∧
      P.IsMonicOfDegree d ∧ (e : PowerSeries L) * P =
        _root_.PowerSeries.map (algebraMap K L) f := by
  have hd' := hd.map (algebraMap K L) (norm_algebraMap' L)
  exact hd'.exists_isUnit_isMonicOfDegree_mul_eq (isUnit_iff_ne_zero.mpr hd'.coeff_ne_zero) hr
    (_root_.MvPowerSeries.isRestricted_map (C := 1) _ (algebraMap K L)
      (fun a ↦ by rw [norm_algebraMap', one_mul]) hfr)

/-- **Multiplicities in the zero multiset.** Let `f` be a nonzero power series over an
ultrametric normed field `K`, restricted at `r`. In any complete normed field extension `L`,
the multiplicity of `f` at every point `x` of the closed disc `‖x‖ ≤ r` of `L` is the multiplicity
of `x` in the zero multiset of `f` on that disc. -/
theorem _root_.PowerSeries.IsRestricted.order_taylor_eq_count_zeroMultiset [DecidableEq L]
    (hfr : f.IsRestricted r) (hf0 : f ≠ 0) {x : L} (hx : ‖x‖ ≤ r) :
    (_root_.PowerSeries.taylor x (_root_.PowerSeries.map (algebraMap K L) f)).order =
      (f.zeroMultiset r L).count x := by
  rcases le_or_gt r 0 with hr | hr
  · -- The disc is the point `0`, whose multiplicity is the order of `f`.
    obtain rfl := le_antisymm hr ((norm_nonneg x).trans hx)
    obtain rfl := norm_le_zero_iff.mp hx
    have hf : _root_.PowerSeries.map (algebraMap K L) f ≠ 0 :=
      (_root_.PowerSeries.map_eq_zero f (algebraMap K L)).not.mpr hf0
    set n := (_root_.PowerSeries.map (algebraMap K L) f).order.toNat
    have h0 :
        (_root_.PowerSeries.taylor (0 : L) (_root_.PowerSeries.map (algebraMap K L) f)).order =
          (Multiset.replicate n (0 : L)).count 0 := by
      rw [Multiset.count_replicate_self, _root_.PowerSeries.taylor_zero,
        _root_.PowerSeries.coe_toNat_order hf]
    rw [_root_.PowerSeries.zeroMultiset_eq_of_order_taylor_eq (Z := Multiset.replicate n 0)
      (fun z hz ↦ by simp [Multiset.eq_of_mem_replicate hz])
      fun x hx ↦ by rwa [norm_le_zero_iff.mp hx], h0]
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨d, hd⟩ := exists_isDistinguished hr hfr hf0
  obtain ⟨e, P, he, hP, hf⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq_map (L := L) hr hfr
  have hd' := hd.map (algebraMap K L) (norm_algebraMap' L)
  rw [← _root_.PowerSeries.zeroMultiset_map (K' := L), hd'.zeroMultiset_eq_roots_map hr.le he hP hf,
    Algebra.algebraMap_self, Polynomial.map_id, Polynomial.count_roots]
  simpa using order_taylor_map_eq_rootMultiplicity (L := L) he hP.ne_zero hf hx

/-- **Members of the zero multiset.** Let `f` be a nonzero power series over an ultrametric
normed field `K`, restricted at `r`. In any complete normed field extension `L`, the points of
the zero multiset of `f` on the closed disc of radius `r` are exactly the zeros of `f` in that
disc. -/
theorem _root_.PowerSeries.IsRestricted.mem_zeroMultiset_iff (hfr : f.IsRestricted r)
    (hf0 : f ≠ 0) {x : L} :
    x ∈ f.zeroMultiset r L ↔
      ‖x‖ ≤ r ∧ (_root_.PowerSeries.map (algebraMap K L) f).evalAt x = 0 := by
  classical
  by_cases hx : ‖x‖ ≤ r
  · rw [← Multiset.count_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞),
      ← hfr.order_taylor_eq_count_zeroMultiset hf0 hx,
      _root_.PowerSeries.order_ne_zero_iff_constCoeff_eq_zero,
      _root_.PowerSeries.constantCoeff_taylor]
    exact (and_iff_right hx).symm
  · exact iff_of_false (fun h ↦ hx (_root_.PowerSeries.norm_le_of_mem_zeroMultiset h))
      fun h ↦ hx h.1

/-- **Nested zero multisets.** Let `f` be a power series over an ultrametric normed
field `K`, restricted at `s`. In any complete normed field extension `L`, for `r ≤ s` the zero
multiset of `f` on the closed disc of radius `r` consists of the points of norm at most `r` of its
zero multiset on the closed disc of radius `s`. -/
theorem _root_.PowerSeries.IsRestricted.filter_zeroMultiset_eq {s : ℝ} (hfs : f.IsRestricted s)
    (hrs : r ≤ s) : (f.zeroMultiset s L).filter (‖·‖ ≤ r) = f.zeroMultiset r L := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  refine (_root_.PowerSeries.zeroMultiset_eq_of_order_taylor_eq
    (fun z hz ↦ (Multiset.mem_filter.mp hz).2) fun x hx ↦ ?_).symm
  rw [Multiset.count_filter_of_pos (p := (‖·‖ ≤ r)) hx,
    hfs.order_taylor_eq_count_zeroMultiset hf0 (hx.trans hrs)]

/-- **At most `d` zeros in the closed disc.** Let `f` be a power series over an ultrametric
normed field, restricted at `r` and distinguished of degree `d` there. In any complete normed
field extension, the zeros of `f` in the closed disc of radius `r`, counted with multiplicity,
number at most `d`. -/
theorem IsDistinguished.card_zeroMultiset_le (hd : IsDistinguished r d f)
    (hfr : f.IsRestricted r) : (f.zeroMultiset r L).card ≤ d := by
  rcases le_or_gt r 0 with hr | hr
  · rcases hr.lt_or_eq with hr | rfl
    · simp [_root_.PowerSeries.zeroMultiset_eq_zero_of_neg hr]
    · simp [_root_.PowerSeries.zeroMultiset_zero_right_of_constantCoeff_ne_zero
        hd.constantCoeff_ne_zero_of_radius_eq_zero]
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨e, P, he, hP, hf⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq_map (L := L) hr hfr
  rw [← _root_.PowerSeries.zeroMultiset_map (K' := L),
    (hd.map (algebraMap K L) (norm_algebraMap' L)).zeroMultiset_eq_roots_map hr.le he hP hf]
  exact (Polynomial.card_roots' _).trans
    (Polynomial.natDegree_map_le.trans hP.natDegree_eq.le)

namespace IsDiscPreparation

variable {U : PowerSeries K}

/-- The case `L = K` of `IsDiscPreparation.zeroMultiset_eq_roots_map`. -/
private theorem zeroMultiset_eq_roots [CompleteSpace K] (h : IsDiscPreparation r d f P U)
    (hr : 0 < r) : f.zeroMultiset r K = P.roots := by
  have ha : IsUnit P.leadingCoeff := (Polynomial.leadingCoeff_ne_zero.mpr h.ne_zero).isUnit
  obtain ⟨e, he, hω, -, hf⟩ := exists_isUnit_isMonicOfDegree_mul_eq_of_isUnit_leadingCoeff ha
    h.natDegree_eq (h.isUnit hr) (U := ⟨U, h.isRestricted⟩) h.eq_mul
  rw [h.isDistinguished.zeroMultiset_eq_roots_map hr.le he hω hf, Algebra.algebraMap_self,
    Polynomial.map_id, Units.smul_def, Polynomial.roots_smul_of_ne_zero _ (Units.ne_zero _)]

/-- **The zero multiset of a normalised disc preparation.** If `f = P * U` is the normalised
preparation of `f` on the closed disc of radius `r ≥ 0` over an ultrametric normed field `K`, then
in any complete normed field extension `L` the zero multiset of `f` on that disc is the multiset of
roots of `P` in `L`. -/
theorem zeroMultiset_eq_roots_map (h : IsDiscPreparation r d f P U) (hr : 0 ≤ r) :
    f.zeroMultiset r L = (P.map (algebraMap K L)).roots := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  rcases hr.eq_or_lt with rfl | hr
  · have hd := h.isDistinguished
    obtain rfl := hd.eq_zero_of_radius_eq_zero
    rw [_root_.PowerSeries.zeroMultiset_zero_right_of_constantCoeff_ne_zero
        hd.constantCoeff_ne_zero_of_radius_eq_zero,
      Polynomial.eq_C_of_natDegree_eq_zero h.natDegree_eq, Polynomial.map_C, Polynomial.roots_C]
  rw [← _root_.PowerSeries.zeroMultiset_map (K' := L)]
  exact (h.map (algebraMap K L) (norm_algebraMap' L)).zeroMultiset_eq_roots hr

/-- **The disc polynomial is the product over the zeros.** If `f = P * U` is the normalised
preparation of `f` on the closed disc of radius `r ≥ 0` over an ultrametric normed field
`K`, and `P` splits over a complete normed field extension `L`, then `P` is the product of the
factors `1 - α⁻¹ X` over the zeros `α` of `f` in the closed disc of `L`, counted with
multiplicity. -/
theorem map_eq_prod_zeroMultiset (h : IsDiscPreparation r d f P U) (hr : 0 ≤ r)
    (hs : (P.map (algebraMap K L)).Splits) :
    P.map (algebraMap K L) =
      ((f.zeroMultiset r L).map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod := by
  rw [h.zeroMultiset_eq_roots_map hr]
  exact hs.eq_prod_roots_of_coeff_zero_eq_one
    (by rw [Polynomial.coeff_map, h.coeff_zero_eq_one, map_one])

end IsDiscPreparation

/-- **At most `l` zeros in the open disc.** Let `f` be a power series over an ultrametric
normed field, restricted at `r` with lowest dominant degree `l` there. In any complete normed
field extension, the zeros of `f` in the open disc of radius `r`, counted with multiplicity, number
at most `l`. -/
theorem IsLowestDominant.card_filter_zeroMultiset_norm_lt_le (hl : IsLowestDominant r l f)
    (hfr : f.IsRestricted r) : ((f.zeroMultiset r L).filter (‖·‖ < r)).card ≤ l := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Multiset.filter_eq_nil.mpr fun x _ hx ↦ (hx.trans_le hr).not_ge (norm_nonneg x)]
    simp
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨d, hd⟩ := exists_isDistinguished hr hfr hl.ne_zero
  obtain ⟨e, P, he, hP, hf⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq_map (L := L) hr hfr
  rw [← _root_.PowerSeries.zeroMultiset_map (K' := L),
    (hd.map (algebraMap K L) (norm_algebraMap' L)).zeroMultiset_eq_roots_map hr.le he hP hf]
  exact (hl.map (algebraMap K L) (norm_algebraMap' L)).card_filter_roots_map_norm_lt_le hf

variable [IsAlgClosed L]

/-- **Exactly `d` zeros in the closed disc.** Let `f` be a power series over an ultrametric
normed field, restricted at `r ≥ 0` and distinguished of degree `d` there. In any algebraically
closed complete normed field extension, the zeros of `f` in the closed disc of radius `r`, counted
with multiplicity, number exactly `d`. -/
theorem IsDistinguished.card_zeroMultiset_eq (hd : IsDistinguished r d f) (hr : 0 ≤ r)
    (hfr : f.IsRestricted r) : (f.zeroMultiset r L).card = d := by
  rcases hr.eq_or_lt with rfl | hr
  · obtain rfl := hd.eq_zero_of_radius_eq_zero
    exact Nat.le_zero.mp (hd.card_zeroMultiset_le hfr)
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨e, P, he, _, hf⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq_map (L := L) hr hfr
  rw [← _root_.PowerSeries.zeroMultiset_map (K' := L)]
  exact (hd.map (algebraMap K L) (norm_algebraMap' L)).card_zeroMultiset_eq_of_splits hr.le he hf
    (IsAlgClosed.splits _)

/-- **Exactly `l` zeros in the open disc.** Let `f` be a power series over an ultrametric
normed field, restricted at `r ≥ 0` with lowest dominant degree `l` there. In any algebraically
closed complete normed field extension, the zeros of `f` in the open disc of radius `r`, counted
with multiplicity, number exactly `l`. -/
theorem IsLowestDominant.card_filter_zeroMultiset_norm_lt_eq (hl : IsLowestDominant r l f)
    (hr : 0 ≤ r) (hfr : f.IsRestricted r) : ((f.zeroMultiset r L).filter (‖·‖ < r)).card = l := by
  rcases hr.eq_or_lt with rfl | hr
  · obtain rfl := hl.eq_zero_of_radius_eq_zero
    exact Nat.le_zero.mp (hl.card_filter_zeroMultiset_norm_lt_le hfr)
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨d, hd⟩ := exists_isDistinguished hr hfr hl.ne_zero
  obtain ⟨e, P, he, _, hf⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq_map (L := L) hr hfr
  rw [← _root_.PowerSeries.zeroMultiset_map (K' := L)]
  exact (hl.map (algebraMap K L) (norm_algebraMap' L)).card_filter_zeroMultiset_norm_lt_eq_of_splits
    hr.le he hf (IsAlgClosed.splits _)

/-- **Exactly `d - l` zeros on the sphere.** Let `f` be a power series over an ultrametric
normed field, restricted at `r ≥ 0`, distinguished of degree `d` and with lowest dominant degree
`l` there. In any algebraically closed complete normed field extension, the zeros `x` of `f` with
`‖x‖ = r`, counted with multiplicity, number exactly `d - l`. -/
theorem card_filter_zeroMultiset_norm_eq_eq (hd : IsDistinguished r d f)
    (hl : IsLowestDominant r l f) (hr : 0 ≤ r) (hfr : f.IsRestricted r) :
    ((f.zeroMultiset r L).filter (‖·‖ = r)).card = d - l := by
  rcases hr.eq_or_lt with rfl | hr
  · obtain rfl := hd.eq_zero_of_radius_eq_zero
    rw [Nat.zero_sub, ← Nat.le_zero]
    exact (Multiset.card_le_card (Multiset.filter_le ..)).trans (hd.card_zeroMultiset_le hfr)
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨e, P, he, _, hf⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq_map (L := L) hr hfr
  rw [← _root_.PowerSeries.zeroMultiset_map (K' := L)]
  exact card_filter_zeroMultiset_norm_eq_eq_of_splits
    (hd.map (algebraMap K L) (norm_algebraMap' L)) (hl.map (algebraMap K L) (norm_algebraMap' L))
    hr.le he hf (IsAlgClosed.splits _)

/-- **The disc polynomial over an algebraically closed field.** If `f = P * U` is the normalised
preparation of `f` on the closed disc of radius `r ≥ 0` over an algebraically closed complete
ultrametric normed field `K`, then `P` is the product of the factors `1 - α⁻¹ X` over the zeros
`α` of `f` in that disc, counted with multiplicity. -/
theorem IsDiscPreparation.eq_prod_zeroMultiset [CompleteSpace K] [IsAlgClosed K] {U : PowerSeries K}
    (h : IsDiscPreparation r d f P U) (hr : 0 ≤ r) :
    P = ((f.zeroMultiset r K).map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod := by
  simpa using h.map_eq_prod_zeroMultiset (L := K) hr (IsAlgClosed.splits _)

/-- **Normalised disc preparation by the zeros.** Let `f` be a power series with constant
coefficient `1` over an algebraically closed complete ultrametric normed field `K`, restricted at
`r ≥ 0`. Then the product of the factors `1 - α⁻¹ X` over the zeros `α` of `f` in the closed disc
of radius `r`, counted with multiplicity, is the polynomial factor of the normalised preparation
of `f` on that disc. -/
theorem _root_.PowerSeries.IsRestricted.exists_isDiscPreparation_prod_zeroMultiset
    [CompleteSpace K] [IsAlgClosed K]
    (hfr : f.IsRestricted r) (hr : 0 ≤ r) (h0 : _root_.PowerSeries.constantCoeff f = 1) :
    ∃ (d : ℕ) (U : PowerSeries K), IsDiscPreparation r d f
      ((f.zeroMultiset r K).map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod U := by
  rcases hr.eq_or_lt with rfl | hr
  · have h := isDiscPreparation_zero h0
    exact ⟨0, f, h.eq_prod_zeroMultiset le_rfl ▸ h⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h0
  obtain ⟨d, hd⟩ := exists_isDistinguished hr hfr hf0
  obtain ⟨P, U, h⟩ := hd.exists_isDiscPreparation hr hfr h0
  exact ⟨d, U, h.eq_prod_zeroMultiset hr.le ▸ h⟩

end TauCeti.PowerSeries
