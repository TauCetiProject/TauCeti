/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.PowerSeries.Entire.GoodZero
public import TauCeti.RingTheory.PowerSeries.MulDistinguished
public import TauCeti.RingTheory.PowerSeries.Restricted.Map
public import TauCeti.RingTheory.PowerSeries.Restricted.Taylor
public import TauCeti.RingTheory.PowerSeries.RootBound
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscPreparation
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Preparation
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.RingTheory.PowerSeries.Active
import TauCeti.RingTheory.PowerSeries.Convergence
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Weierstrass.Map
import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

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

At a radius `r > 0`, Weierstrass preparation over `L` writes `f = e * P` with `e` a unit of the
ring of series restricted at `r` and `P` a polynomial. Taylor translation by a point `x` of the
closed disc is multiplicative, and the translate of `e` has the nonzero constant term `e(x)`, so
the multiplicity of `f` at `x` is the root multiplicity of `x` as a root of `P`. Hence the zeros of
`f` in the closed disc of `L`, counted with multiplicity, form a finite multiset, the zero multiset
of `f` on that disc: it consists of the roots of `P` in `L` of norm at most `r`. The distinguished
degree of `f` at `r`, when it exists, is the last index `d` whose weighted coefficient norm `‖aₙ‖
rⁿ` attains the Gauss norm, and its lowest dominant degree is the first such index `l`, when that
norm is positive. There are at most `d` zeros in the closed disc if `d` exists, and at most `l` in
the open disc `‖x‖ < r` if `l` exists; both exist when `r > 0`. These bounds on the zero multiset
hold at every radius `r`, and so do the multiplicities and the membership criterion for `f` nonzero
and restricted at `r`. If `r ≥ 0` and `P` splits over `L`, in particular if `L` is algebraically
closed, the bounds are equalities, and there are exactly `d - l` zeros on the sphere `‖x‖ = r`. If
`r ≥ 0` and `P` has degree at most `d`, all its roots lie in the closed disc. The zero `x = 0` is
counted with its multiplicity whenever it lies in the region counted. For `ℂ_p` these are the exact
zero counts of `p`-adic analytic functions on closed and open discs.

These statements concern zeros of `f` when `f` is nonzero and restricted at `r` and `L` is
complete. In general the zero multiset is a totalized object: it is empty when no multiset has the
multiplicities of `f` on the disc, even if `f` vanishes at some point of it.

These counts refine Strassmann's bound
`TauCeti.PowerSeries.IsDistinguished.encard_setOf_evalAt_eq_zero_le` for the number of distinct
zeros. At a radius on the boundary of convergence they are stated through the active indices `d`
and `l` themselves, since the shape of the Newton polygon alone does not determine the number of
boundary zeros.

## Main definitions

* `PowerSeries.zeroMultiset f r L`: the multiset of points of the closed disc `‖x‖ ≤ r` of `L` in
  which each point occurs as often as its multiplicity as a zero of `f`, or `0` when there is no
  such multiset.

## Main results

* `TauCeti.PowerSeries.order_taylor_mul_eq_rootMultiplicity`: over a complete `K`, on the closed
  disc, the multiplicity of a zero of `e * P` is its root multiplicity for `P`.
* `TauCeti.PowerSeries.order_taylor_map_eq_rootMultiplicity`: the same in a complete normed field
  extension.
* `TauCeti.PowerSeries.IsDistinguished.card_filter_roots_map_norm_le_le`,
  `TauCeti.PowerSeries.IsDistinguished.card_filter_roots_map_norm_le_eq`,
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_roots_map_norm_lt_le`,
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_roots_map_norm_lt_eq` and
  `TauCeti.PowerSeries.card_filter_roots_map_norm_eq_eq`: the roots of the preparation polynomial
  in the closed disc and in the open disc number at most the distinguished and the lowest dominant
  degree of the series; at a radius `r ≥ 0`, if it splits, these bounds are equalities and the
  roots on the sphere number the difference.
* `PowerSeries.norm_le_of_mem_zeroMultiset`,
  `PowerSeries.zeroMultiset_eq_of_order_taylor_eq` and
  `PowerSeries.IsRestricted.order_taylor_eq_count_zeroMultiset`: the zero multiset lies in the
  closed disc and is the only multiset there with the multiplicities of `f`. It has them when `f`
  is nonzero and restricted at `r` and `L` is complete.
* `PowerSeries.zeroMultiset_zero`: the zero series has the zero multiset `0`.
* `PowerSeries.zeroMultiset_eq_zero_of_neg`: the zero multiset is `0` at a negative radius.
* `PowerSeries.zeroMultiset_zero_right`: at the radius `0` it consists of `0`, repeated as often as
  the order of `f`.
* `PowerSeries.card_filter_zeroMultiset_norm_eq_sub`: the number of points of norm `r` in the zero
  multiset on the closed disc of radius `r` is the number of all its points minus the number of
  those of norm less than `r`, for every `f` and `r`.
* `PowerSeries.order_taylor_eq_count_zeroMultiset_of_zeroMultiset_ne_zero`,
  `PowerSeries.mem_zeroMultiset_iff_of_zeroMultiset_ne_zero` and
  `PowerSeries.filter_zeroMultiset_eq_of_zeroMultiset_ne_zero`: a nonempty zero multiset records
  the multiplicities of `f`, and membership and nesting are as for restricted series.
* `PowerSeries.zeroMultiset_map`: the zero multiset does not change when the coefficients are read
  in an intermediate field, so none of the counts assumes that `K` is complete.
* `PowerSeries.IsRestricted.mem_zeroMultiset_iff`: if `f` is nonzero and restricted at `r` and `L`
  is complete, its points are exactly the zeros of `f` in the closed disc.
* `PowerSeries.IsRestricted.filter_zeroMultiset_eq`: if `f` is restricted at the larger radius and
  `L` is complete, the zero multiset on a smaller disc consists of the points of the zero multiset
  on the larger disc lying in the smaller one.
* `PowerSeries.IsRestricted.isGoodZero_count_zeroMultiset`: over a complete `K`, the multiplicities
  in the zero multiset are the orders of the good zeros of a nonzero restricted series.
* `IsUnit.zeroMultiset_eq_filter_roots_map`: the zero multiset of `e * P` consists of
  the roots of `P` in `L` in the closed disc (both are empty by convention when `P = 0`).
* `TauCeti.PowerSeries.IsDistinguished.zeroMultiset_eq_roots_map`: at a radius `r ≥ 0` it is the
  multiset of all roots in `L` of any preparation polynomial of degree at most the distinguished
  degree.
* `TauCeti.PowerSeries.IsDistinguished.card_zeroMultiset_le`,
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_zeroMultiset_norm_lt_le`: the zero multiset
  has at most `d` elements, and at most `l` of its elements lie in the open disc. Neither bound
  asks `f` to be restricted at `r`; both are bounds on the multiset, not on the zeros of `f`.
* `TauCeti.PowerSeries.IsDistinguished.norm_lt_of_mem_zeroMultiset`: if `f` is distinguished but not
  restricted at `r`, the zero multiset has no point on the sphere.
* `TauCeti.PowerSeries.IsDistinguished.card_zeroMultiset_eq_of_splits`,
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_zeroMultiset_norm_lt_eq_of_splits` and
  `TauCeti.PowerSeries.card_filter_zeroMultiset_norm_eq_eq_of_splits`: at a radius `r ≥ 0`, if a
  preparation polynomial splits over `L`, exactly `d` zeros in the closed disc, `l` in the open
  disc and `d - l` on the sphere.
* `TauCeti.PowerSeries.IsDistinguished.card_zeroMultiset_eq`,
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_zeroMultiset_norm_lt_eq` and
  `TauCeti.PowerSeries.card_filter_zeroMultiset_norm_eq_eq`: the same counts for a series
  restricted at a radius `r ≥ 0`, over an algebraically closed complete `L`.
* `TauCeti.PowerSeries.IsDistinguished.exists_card_eq_isGoodZero`: over a complete algebraically
  closed field, a series restricted at `c ≥ 0` and distinguished of degree `s` there has exactly
  `s` zeros in the closed disc, counted with multiplicity.
* `TauCeti.PowerSeries.IsDiscPreparation.zeroMultiset_eq_roots_map`,
  `TauCeti.PowerSeries.IsDiscPreparation.map_eq_prod_zeroMultiset` and
  `TauCeti.PowerSeries.IsDiscPreparation.eq_prod_zeroMultiset`: at a radius `r ≥ 0`, the zeros on
  the closed disc are the
  roots of the polynomial factor `P` of the normalised preparation `f = P * U`, and when `P` splits
  it is the product of the factors `1 - α⁻¹ X` over them.
* `PowerSeries.IsRestricted.exists_isDiscPreparation_prod_zeroMultiset`: over an algebraically
  closed complete field, at a radius `r ≥ 0` and for `f` with `f(0) = 1`, that product is the
  polynomial factor of a normalised disc preparation.

## References

* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §5.2.2.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §§1 and 3.
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Chapter IV §4.
-/

public section

open scoped Topology
open Filter

namespace TauCeti.PowerSeries

section ZeroMultiset

variable {K : Type*} [NormedField K]

open Classical in
/-- The **zero multiset** of `f` on the closed disc `‖x‖ ≤ r` of a normed field extension `L`:
the multiset of points of that disc in which each `x` occurs as often as the multiplicity of `f`
at `x`, the order of the Taylor translate of `f` at `x`. It is unique when it exists
(`PowerSeries.zeroMultiset_eq_of_order_taylor_eq`), and it exists when `f` is a nonzero series
over an ultrametric field restricted at `r` and `L` is complete
(`PowerSeries.IsRestricted.order_taylor_eq_count_zeroMultiset`). When no multiset with this
property exists, it is `0`. -/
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

/-- The number of points of norm `r` in the zero multiset of `f` on the closed disc of radius `r` is
the number of all its points minus the number of those of norm less than `r`. Points are counted
with multiplicity, and `f` need not be restricted at `r`. -/
theorem _root_.PowerSeries.card_filter_zeroMultiset_norm_eq_sub (f : PowerSeries K) (r : ℝ) :
    ((f.zeroMultiset r L).filter (‖·‖ = r)).card =
      (f.zeroMultiset r L).card - ((f.zeroMultiset r L).filter (‖·‖ < r)).card := by
  classical
  rw [← Multiset.card_sub (Multiset.filter_le _ _), Multiset.sub_filter_eq_filter_not]
  exact congrArg Multiset.card <| Multiset.filter_congr fun x hx ↦ ⟨fun h ↦ h.not_lt,
    (_root_.PowerSeries.norm_le_of_mem_zeroMultiset hx).eq_of_not_lt⟩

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

/-- A nonempty zero multiset records the multiplicities of `f`: at every point `x` of the closed
disc, the order of the Taylor translate of `f` at `x` is the multiplicity of `x` in the multiset.
No restrictedness of `f` is assumed; see
`PowerSeries.IsRestricted.order_taylor_eq_count_zeroMultiset` for a criterion which gives the same
without nonemptiness. -/
theorem _root_.PowerSeries.order_taylor_eq_count_zeroMultiset_of_zeroMultiset_ne_zero
    [DecidableEq L] (h : f.zeroMultiset r L ≠ 0) {x : L} (hx : ‖x‖ ≤ r) :
    (_root_.PowerSeries.taylor x (_root_.PowerSeries.map (algebraMap K L) f)).order =
      (f.zeroMultiset r L).count x := by
  unfold _root_.PowerSeries.zeroMultiset at h ⊢
  split_ifs at h ⊢ with hZ
  · convert hZ.choose_spec.2 x hx
  · exact absurd rfl h

/-- If the zero multiset of `f` on the closed disc of radius `r` records the multiplicities of `f`
there, its points are the zeros of `f` in that disc. -/
private theorem mem_zeroMultiset_iff_of_order_taylor_eq [DecidableEq L]
    (h : ∀ x : L, ‖x‖ ≤ r →
      (_root_.PowerSeries.taylor x (_root_.PowerSeries.map (algebraMap K L) f)).order =
        (f.zeroMultiset r L).count x) {x : L} :
    x ∈ f.zeroMultiset r L ↔
      ‖x‖ ≤ r ∧ (_root_.PowerSeries.map (algebraMap K L) f).evalAt x = 0 := by
  by_cases hx : ‖x‖ ≤ r
  · rw [← Multiset.count_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞), ← h x hx,
      _root_.PowerSeries.order_taylor_ne_zero_iff]
    exact (and_iff_right hx).symm
  · exact iff_of_false (fun h ↦ hx (_root_.PowerSeries.norm_le_of_mem_zeroMultiset h))
      fun h ↦ hx h.1

/-- If the zero multiset of `f` on the closed disc of radius `s` has the multiplicities of `f` on
the closed disc of radius `r`, its points in the latter disc form the zero multiset there. -/
private theorem filter_zeroMultiset_eq_of_order_taylor_eq [DecidableEq L] {s : ℝ}
    (h : ∀ x : L, ‖x‖ ≤ r →
      (_root_.PowerSeries.taylor x (_root_.PowerSeries.map (algebraMap K L) f)).order =
        (f.zeroMultiset s L).count x) :
    (f.zeroMultiset s L).filter (‖·‖ ≤ r) = f.zeroMultiset r L :=
  (_root_.PowerSeries.zeroMultiset_eq_of_order_taylor_eq
    (fun _ hz ↦ (Multiset.mem_filter.mp hz).2) fun x hx ↦ by
      rw [Multiset.count_filter_of_pos (p := (‖·‖ ≤ r)) hx, h x hx]).symm

/-- **Members of a nonempty zero multiset.** If the zero multiset of `f` on the closed disc of
radius `r` is nonempty, its points are exactly the points of that disc at which the totalized value
of `f` is `0`. No restrictedness of `f` is assumed; see
`PowerSeries.IsRestricted.mem_zeroMultiset_iff` for a criterion without nonemptiness. -/
theorem _root_.PowerSeries.mem_zeroMultiset_iff_of_zeroMultiset_ne_zero
    (h : f.zeroMultiset r L ≠ 0) {x : L} :
    x ∈ f.zeroMultiset r L ↔
      ‖x‖ ≤ r ∧ (_root_.PowerSeries.map (algebraMap K L) f).evalAt x = 0 := by
  classical
  exact mem_zeroMultiset_iff_of_order_taylor_eq fun _ hx ↦
    _root_.PowerSeries.order_taylor_eq_count_zeroMultiset_of_zeroMultiset_ne_zero h hx

/-- **Nested zero multisets, nonempty case.** If the zero multiset of `f` on the closed disc of
radius `s` is nonempty, then for `r ≤ s` its points of norm at most `r` form the zero multiset of
`f` on the closed disc of radius `r`. No restrictedness of `f` is assumed; see
`PowerSeries.IsRestricted.filter_zeroMultiset_eq` for a criterion without nonemptiness. -/
theorem _root_.PowerSeries.filter_zeroMultiset_eq_of_zeroMultiset_ne_zero {s : ℝ}
    (h : f.zeroMultiset s L ≠ 0) (hrs : r ≤ s) :
    (f.zeroMultiset s L).filter (‖·‖ ≤ r) = f.zeroMultiset r L := by
  classical
  exact filter_zeroMultiset_eq_of_order_taylor_eq fun _ hx ↦
    _root_.PowerSeries.order_taylor_eq_count_zeroMultiset_of_zeroMultiset_ne_zero h (hx.trans hrs)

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
@[simp]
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

/-- At the radius `0` the zero multiset of a series with nonzero constant term is empty. As a simp
lemma it is tried before `PowerSeries.zeroMultiset_zero_right`. -/
@[simp high]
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
  · obtain rfl := hl.degree_eq_zero_of_radius_eq_zero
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
  · obtain rfl := hd.degree_eq_zero_of_radius_eq_zero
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
  · obtain rfl := hd.degree_eq_zero_of_radius_eq_zero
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
norm at most `r`. For `P = 0` both multisets are empty by convention. -/
theorem _root_.IsUnit.zeroMultiset_eq_filter_roots_map (he : IsUnit e)
    (hf : (e : PowerSeries K) * P = f) :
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
with `e` a unit of the ring of series restricted at `r ≥ 0` and `P` of degree at most the
distinguished degree `d` of `f` at `r`. In any complete normed field extension `L`, the zero
multiset of `f` on
the closed disc of radius `r` is the multiset of roots of `P` in `L`. -/
theorem IsDistinguished.zeroMultiset_eq_roots_map (hd : IsDistinguished r d f) (hr : 0 ≤ r)
    (he : IsUnit e) (hP : P.natDegree ≤ d) (hf : (e : PowerSeries K) * P = f) :
    f.zeroMultiset r L = (P.map (algebraMap K L)).roots := by
  rw [he.zeroMultiset_eq_filter_roots_map hf, Multiset.filter_eq_self]
  intro z hz
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨e', he', hmap⟩ := map_eq_restrictedMap_mul (L := L) hf
  exact (hd.map (algebraMap K L) (norm_algebraMap' L)).norm_le_of_mem_roots_of_isUnit_mul hr
    (he' he) (Polynomial.natDegree_map_le.trans hP) hmap.symm hz

/-- **Exactly `d` zeros in the closed disc, split case.** Let `f = e * P` over an ultrametric
normed field, with `e` a unit of the ring of series restricted at `r ≥ 0`, and let `d` be the
distinguished degree of `f` at `r`. In any complete normed field extension over which `P` splits,
the zeros of `f` in the closed disc of radius `r`, counted with multiplicity, number exactly `d`. -/
theorem IsDistinguished.card_zeroMultiset_eq_of_splits (hd : IsDistinguished r d f)
    (hr : 0 ≤ r) (he : IsUnit e) (hf : (e : PowerSeries K) * P = f)
    (hs : (P.map (algebraMap K L)).Splits) : (f.zeroMultiset r L).card = d := by
  rw [he.zeroMultiset_eq_filter_roots_map hf]
  exact hd.card_filter_roots_map_norm_le_eq hr he hf hs

/-- **Exactly `l` zeros in the open disc, split case.** Let `f = e * P` over an ultrametric normed
field, with `e` a unit of the ring of series restricted at `r ≥ 0`, and let `l` be the lowest
dominant degree of `f` at `r`. In any complete normed field extension over which `P` splits, the
zeros of `f` in the open disc of radius `r`, counted with multiplicity, number exactly `l`. -/
theorem IsLowestDominant.card_filter_zeroMultiset_norm_lt_eq_of_splits
    (hl : IsLowestDominant r l f) (hr : 0 ≤ r) (he : IsUnit e)
    (hf : (e : PowerSeries K) * P = f) (hs : (P.map (algebraMap K L)).Splits) :
    ((f.zeroMultiset r L).filter (‖·‖ < r)).card = l := by
  rw [he.zeroMultiset_eq_filter_roots_map hf, Multiset.filter_filter,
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
  rw [he.zeroMultiset_eq_filter_roots_map hf, Multiset.filter_filter,
    Multiset.filter_congr (q := (‖·‖ = r)) fun x _ ↦ and_iff_left_of_imp le_of_eq]
  exact card_filter_roots_map_norm_eq_eq hd hl hr he hf hs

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
    rw [_root_.PowerSeries.zeroMultiset_zero_right, Multiset.count_replicate_self,
      _root_.PowerSeries.taylor_zero,
      _root_.PowerSeries.order_map_of_injective (algebraMap K L).injective,
      _root_.PowerSeries.coe_toNat_order hf0]
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨d, hd⟩ := exists_isDistinguished hr hfr hf0
  obtain ⟨e, P, he, hP, hf⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq_map (L := L) hr.le hfr
  have hd' := hd.map (algebraMap K L) (norm_algebraMap' L)
  rw [← _root_.PowerSeries.zeroMultiset_map (K' := L),
    hd'.zeroMultiset_eq_roots_map hr.le he hP.natDegree_eq.le hf,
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
  exact mem_zeroMultiset_iff_of_order_taylor_eq fun _ hx ↦
    hfr.order_taylor_eq_count_zeroMultiset hf0 hx

/-- **Nested zero multisets.** Let `f` be a power series over an ultrametric normed
field `K`, restricted at `s`. In any complete normed field extension `L`, for `r ≤ s` the zero
multiset of `f` on the closed disc of radius `r` consists of the points of norm at most `r` of its
zero multiset on the closed disc of radius `s`. -/
theorem _root_.PowerSeries.IsRestricted.filter_zeroMultiset_eq {s : ℝ} (hfs : f.IsRestricted s)
    (hrs : r ≤ s) : (f.zeroMultiset s L).filter (‖·‖ ≤ r) = f.zeroMultiset r L := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  exact filter_zeroMultiset_eq_of_order_taylor_eq fun _ hx ↦
    hfs.order_taylor_eq_count_zeroMultiset hf0 (hx.trans hrs)

/-- **Multiplicities as orders of good zeros.** Let `f` be a nonzero power series over a complete
ultrametric normed field `K`, restricted at `r`. At every point `x` of the closed disc `‖x‖ ≤ r` of
`K`, the series `f` has a good zero whose order is the multiplicity of `x` in the zero multiset of
`f` on that disc; the order `0` means that `f` does not vanish at `x`. -/
theorem _root_.PowerSeries.IsRestricted.isGoodZero_count_zeroMultiset [CompleteSpace K]
    [DecidableEq K] (hfr : f.IsRestricted r) (hf0 : f ≠ 0) {x : K} (hx : ‖x‖ ≤ r) :
    f.IsGoodZero x ((f.zeroMultiset r K).count x) :=
  _root_.PowerSeries.isGoodZero_iff_order_taylor_eq.mpr <| by
    simpa using hfr.order_taylor_eq_count_zeroMultiset (L := K) hf0 hx

/-- The case of `TauCeti.PowerSeries.IsDistinguished.card_zeroMultiset_le` in which `f` is
restricted at `r`. -/
private theorem IsDistinguished.card_zeroMultiset_le_of_isRestricted (hd : IsDistinguished r d f)
    (hfr : f.IsRestricted r) : (f.zeroMultiset r L).card ≤ d := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [_root_.PowerSeries.zeroMultiset_eq_zero_of_neg hr]
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨e, P, he, hP, hf⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq_map (L := L) hr hfr
  rw [← _root_.PowerSeries.zeroMultiset_map (K' := L),
    (hd.map (algebraMap K L) (norm_algebraMap' L)).zeroMultiset_eq_roots_map hr he
      hP.natDegree_eq.le hf]
  exact (Polynomial.card_roots' _).trans
    (Polynomial.natDegree_map_le.trans hP.natDegree_eq.le)

namespace IsDiscPreparation

variable {U : PowerSeries K}

/-- The case `L = K` of `IsDiscPreparation.zeroMultiset_eq_roots_map`. -/
private theorem zeroMultiset_eq_roots [CompleteSpace K] (h : IsDiscPreparation r d f P U)
    (hr : 0 < r) : f.zeroMultiset r K = P.roots := by
  rw [h.isDistinguished.zeroMultiset_eq_roots_map hr.le (h.isUnit hr)
      h.natDegree_eq.le (mul_comm (P : PowerSeries K) U ▸ h.eq_mul).symm,
    Algebra.algebraMap_self, Polynomial.map_id]

/-- **The zero multiset of a normalised disc preparation.** If `f = P * U` is the normalised
preparation of `f` on the closed disc of radius `r ≥ 0` over an ultrametric normed field `K`, then
in any complete normed field extension `L` the zero multiset of `f` on that disc is the multiset of
roots of `P` in `L`. -/
theorem zeroMultiset_eq_roots_map (h : IsDiscPreparation r d f P U) (hr : 0 ≤ r) :
    f.zeroMultiset r L = (P.map (algebraMap K L)).roots := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  rcases hr.eq_or_lt with rfl | hr
  · have hd := h.isDistinguished
    obtain rfl := hd.degree_eq_zero_of_radius_eq_zero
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

/-- **At most `l` recorded points in the open disc.** Let `f` be a power series over an ultrametric
normed field with lowest dominant degree `l` at `r`. In any complete normed field extension, the
points of norm less than `r` in the zero multiset of `f` on the closed disc of radius `r` number at
most `l`. The series need not be restricted at `r` itself. -/
theorem IsLowestDominant.card_filter_zeroMultiset_norm_lt_le (hl : IsLowestDominant r l f) :
    ((f.zeroMultiset r L).filter (‖·‖ < r)).card ≤ l := by
  classical
  set Z := (f.zeroMultiset r L).filter (‖·‖ < r) with hZ
  rcases Z.empty_or_exists_mem with h0 | ⟨x, hx⟩
  · simp [h0]
  have hr : 0 < r := (norm_nonneg x).trans_lt (Multiset.mem_filter.mp hx).2
  have hZne : f.zeroMultiset r L ≠ 0 := fun h ↦ by simp [hZ, h] at hx
  -- At a radius `s < r` close to `r`, the distinguished degree of `f` is `l`.
  have hev : ∀ᶠ s in 𝓝[<] r, (IsDistinguished s l f ∧ IsLowestDominant s l f) ∧
      (∀ y ∈ Z.toFinset, ‖y‖ < s) ∧ 0 < s ∧ s < r := by
    refine (hl.eventually_isDistinguished_and_isLowestDominant hr).and <|
      ((Z.toFinset.eventually_all.mpr fun y hy ↦ ?_).and <|
        (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hr)).and
          self_mem_nhdsWithin)
    exact eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hy)).2)
  obtain ⟨s, ⟨hd, -⟩, hZs, hs, hsr⟩ := hev.exists
  have hfs : f.IsRestricted s :=
    hl.hasGaussNorm.isRestricted_of_abs_lt ((abs_of_pos hs).trans_lt hsr)
  refine le_trans (Multiset.card_le_card ?_) (hd.card_zeroMultiset_le_of_isRestricted (L := L) hfs)
  rw [← _root_.PowerSeries.filter_zeroMultiset_eq_of_zeroMultiset_ne_zero hZne hsr.le]
  exact Multiset.le_filter.mpr ⟨Multiset.filter_le _ _,
    fun y hy ↦ (hZs y (Multiset.mem_toFinset.mpr hy)).le⟩

omit [CompleteSpace L] in
/-- Let `f` be a power series over an ultrametric normed field, distinguished but not restricted at
`r`. In any normed field extension, every point of the zero multiset of `f` on the closed disc of
radius `r` has norm less than `r`. -/
theorem IsDistinguished.norm_lt_of_mem_zeroMultiset (hd : IsDistinguished r d f)
    (hfr : ¬f.IsRestricted r) {z : L} (hz : z ∈ f.zeroMultiset r L) : ‖z‖ < r := by
  classical
  have : IsUltrametricDist L := .of_normedAlgebra K
  refine (_root_.PowerSeries.norm_le_of_mem_zeroMultiset hz).lt_of_ne fun hzr ↦ ?_
  have hZ : f.zeroMultiset r L ≠ 0 := fun h ↦ by simp [h] at hz
  -- At every point of the sphere the series diverges, so its totalized value is `0`. As the point
  -- `z` of the sphere is recorded, all of them are, and there are infinitely many.
  have hmem (x : L) (hx : ‖x‖ = r) : x ∈ f.zeroMultiset r L := by
    refine (_root_.PowerSeries.mem_zeroMultiset_iff_of_zeroMultiset_ne_zero hZ).mpr ⟨hx.le, ?_⟩
    rw [_root_.PowerSeries.evalAt_map_algebraMap, _root_.PowerSeries.evalAt_def]
    exact tsum_eq_zero_of_not_summable fun h ↦
      hfr (hx ▸ _root_.PowerSeries.isRestricted_norm_of_summable h)
  -- A nonzero term past the degree `d` is strictly smaller than the term of degree `d`, so some
  -- `u : L` has `0 < ‖u‖ < 1`, and the norm of `L` is not discrete.
  obtain ⟨m, hdm, hm⟩ : ∃ m, d < m ∧ f.coeff m ≠ 0 := by
    by_contra! h
    exact hfr (isRestricted_of_forall_coeff_eq_zero (n := d + 1) h)
  have hr0 : 0 < r := hzr ▸ norm_pos_iff.mpr fun h ↦
    hfr (by rw [← hzr, h, norm_zero]; exact _root_.PowerSeries.isRestricted_zero_radius f)
  have hlt : ‖f.coeff m‖ * r ^ m < ‖f.coeff d‖ * r ^ d :=
    (hd.norm_coeff_mul_pow_lt m hdm).trans_eq hd.norm_coeff_mul_pow_eq.symm
  have hpos : 0 < ‖f.coeff m‖ * r ^ m := mul_pos (norm_pos_iff.mpr hm) (pow_pos hr0 m)
  set u : L := f.coeff m • z ^ m / f.coeff d • z ^ d with hu
  have hun : ‖u‖ = ‖f.coeff m‖ * r ^ m / (‖f.coeff d‖ * r ^ d) := by
    simp [hu, norm_smul, hzr]
  have hu0 : 0 < ‖u‖ := hun ▸ div_pos hpos (hpos.trans hlt)
  have hu1 : ‖u‖ < 1 := hun ▸ (div_lt_one (hpos.trans hlt)).mpr hlt
  let : NontriviallyNormedField L := .ofNormNeOne ⟨u, norm_pos_iff.mp hu0, hu1.ne⟩
  -- The sphere is open, hence infinite.
  have hinf : (Metric.sphere (0 : L) r).Infinite := infinite_of_mem_nhds z
    ((IsUltrametricDist.isOpen_sphere 0 hr0.ne').mem_nhds (mem_sphere_zero_iff_norm.mpr hzr))
  exact hinf ((f.zeroMultiset r L).finite_toSet.subset fun x hx ↦
    hmem x (mem_sphere_zero_iff_norm.mp hx))

/-- **At most `d` recorded points in the closed disc.** Let `f` be a power series over an
ultrametric normed field, distinguished of degree `d` at `r`. In any complete normed field
extension, the zero multiset of `f` on the closed disc of radius `r` has at most `d` elements. The
series need not be restricted at `r` itself. -/
theorem IsDistinguished.card_zeroMultiset_le (hd : IsDistinguished r d f) :
    (f.zeroMultiset r L).card ≤ d := by
  by_cases hfr : f.IsRestricted r
  · exact hd.card_zeroMultiset_le_of_isRestricted hfr
  -- All recorded points lie in the open disc, and the lowest dominant degree is at most `d`.
  obtain ⟨l, hld, hl⟩ := hd.exists_isLowestDominant_le
  rw [← Multiset.filter_eq_self.mpr fun z hz ↦ hd.norm_lt_of_mem_zeroMultiset hfr hz]
  exact hl.card_filter_zeroMultiset_norm_lt_le.trans hld

variable [IsAlgClosed L]

/-- **Exactly `d` zeros in the closed disc.** Let `f` be a power series over an ultrametric
normed field, restricted at `r ≥ 0` and distinguished of degree `d` there. In any algebraically
closed complete normed field extension, the zeros of `f` in the closed disc of radius `r`, counted
with multiplicity, number exactly `d`. -/
theorem IsDistinguished.card_zeroMultiset_eq (hd : IsDistinguished r d f) (hr : 0 ≤ r)
    (hfr : f.IsRestricted r) : (f.zeroMultiset r L).card = d := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨e, P, he, _, hf⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq_map (L := L) hr hfr
  rw [← _root_.PowerSeries.zeroMultiset_map (K' := L)]
  exact (hd.map (algebraMap K L) (norm_algebraMap' L)).card_zeroMultiset_eq_of_splits hr he hf
    (IsAlgClosed.splits _)

/-- **Zeros in a closed disc, with multiplicity.** Over a complete algebraically closed field, the
zeros of a series `f` restricted at `c ≥ 0` and distinguished of degree `s` there, in the closed
disc of radius `c` and counted with multiplicity, form a multiset `Z` with exactly `s` elements:
`f` has a good zero of order `Z.count a` at every `a` of norm at most `c`. -/
theorem IsDistinguished.exists_card_eq_isGoodZero [CompleteSpace K] [IsAlgClosed K] [DecidableEq K]
    {c : ℝ} {s : ℕ} (hfd : IsDistinguished c s f) (hc : 0 ≤ c) (hfr : f.IsRestricted c) :
    ∃ Z : Multiset K, Multiset.card Z = s ∧ (∀ a ∈ Z, ‖a‖ ≤ c) ∧
      ∀ a, ‖a‖ ≤ c → f.IsGoodZero a (Z.count a) :=
  ⟨f.zeroMultiset c K, hfd.card_zeroMultiset_eq hc hfr,
    fun _ ↦ _root_.PowerSeries.norm_le_of_mem_zeroMultiset,
    fun _ ↦ hfr.isGoodZero_count_zeroMultiset hfd.ne_zero⟩

/-- **Exactly `l` zeros in the open disc.** Let `f` be a power series over an ultrametric
normed field, restricted at `r ≥ 0` with lowest dominant degree `l` there. In any algebraically
closed complete normed field extension, the zeros of `f` in the open disc of radius `r`, counted
with multiplicity, number exactly `l`. -/
theorem IsLowestDominant.card_filter_zeroMultiset_norm_lt_eq (hl : IsLowestDominant r l f)
    (hr : 0 ≤ r) (hfr : f.IsRestricted r) : ((f.zeroMultiset r L).filter (‖·‖ < r)).card = l := by
  rcases hr.eq_or_lt with rfl | hr
  · obtain rfl := hl.degree_eq_zero_of_radius_eq_zero
    exact Nat.le_zero.mp (hl.card_filter_zeroMultiset_norm_lt_le)
  have : IsUltrametricDist L := .of_normedAlgebra K
  obtain ⟨d, hd⟩ := exists_isDistinguished hr hfr hl.ne_zero
  obtain ⟨e, P, he, _, hf⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq_map (L := L) hr.le hfr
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
  rw [f.card_filter_zeroMultiset_norm_eq_sub r, hd.card_zeroMultiset_eq hr hfr,
    hl.card_filter_zeroMultiset_norm_lt_eq hr hfr]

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
