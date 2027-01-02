/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.ExtendFrom

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import TauCeti.Analysis.Normed.Field.Lipschitz
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.ENNReal.Inv
import TauCeti.Topology.EMetricSpace.Compact
import TauCeti.Topology.EMetricSpace.Lipschitz.Compact
import TauCeti.Topology.Instances.ENNReal.Semicontinuous

/-!
# Hölder functions: a `dist` criterion, extension from a dense set, sums, and the seminorm

A Hölder bound stated with `dist` is equivalent to `HolderOnWith`, which Mathlib phrases with
`edist`. A function with bounded oscillation which satisfies a Hölder bound between nearby points
is Hölder, which turns Hölder bounds on the pieces of a cover into one on the whole set, and is
Hölder with every smaller exponent, with a constant depending on the scale; in particular, so is a
function which is Lipschitz between nearby points, and a locally Lipschitz function is Hölder of
every exponent at most one on each compact subset of its domain. Hence a family of functions
which are `β`-Hölder with a common constant and tend to zero uniformly tends to zero in every
exponent `γ < β`: eventually its `γ`-Hölder constants are as small as we like. On a compact interval
`[a, b]`, lowering the exponent from `r` to `s` multiplies the constant by `(b - a) ^ (r - s)`.
Local Hölder bounds around the points of a compact set are uniform on a thickening of the set.

A function which is Hölder continuous on a dense subset `s` of a pseudo-emetric space and takes
values in a complete pseudo-emetric space extends to a function which is Hölder continuous on the
whole space, with the same constant and exponent.

For a positive exponent, the function has a limit along `s` at every point of the closure of `s`
(Mathlib's `extendFrom`), and the Hölder inequality passes from `s × s` to its closure because both
of its sides are continuous; the closure of a dense set is the whole space. At a point of `s` the
limit is inseparable from the value of the function, and equal to it when the target is separated.
In general, the extension that agrees with the function on `s` is the function itself on `s` and
the limit off `s`. For exponent zero the Hölder condition only bounds the distances by the
constant, and the extension is the function itself on `s` and a constant off `s`, which need not
be continuous. If the values on `s` lie in a complete set, so do those of the extension on the
closure.

This is how an almost-everywhere Hölder estimate becomes a Hölder continuous representative: a set
of full measure for a measure that is positive on open sets is dense.

Sums, differences and finite sums of Hölder functions, also with natural multiplicities, are
Hölder, with the sum of the constants, so a sum over a finite type with a common constant `C` is
Hölder with constant `card ι * C`; a scalar multiple `a • f` is Hölder with the constant
multiplied by `‖a‖₊`; the reciprocal of a Hölder function bounded away from zero is Hölder; the
second differences `f (x + h) + f (x - h) - 2 f x` of a Hölder function on a normed group are
bounded by twice its constant times `‖h‖ ^ r`; and a pointwise limit of Hölder functions with a
common constant is Hölder with that constant.
Postcomposition with an isometry keeps the constant and the exponent, and postcomposition with a
`K`-Lipschitz map keeps the exponent and multiplies the constant by `K`; precomposition with a
`K`-Lipschitz map keeps the exponent `r` and multiplies the constant by `K ^ r`. A function bounded
by `M` is Hölder of exponent zero with constant `2 M`. A function that is Hölder on the closure of a
bounded set is bounded there by its bound on the frontier plus its constant times `(diam s) ^ r`,
and a function that is Hölder on a bounded set stays within its constant times `(diam s) ^ r` of a
constant.

Finally, on a pseudo-emetric space Mathlib's extended Hölder seminorm `eHolderNorm r f` is the
supremum of the difference quotients `edist (f x) (f y) / edist x y ^ r` over pairs of distinct
points, the form in which Hölder seminorms are written in analysis texts. On a pseudometric space
`eHolderNorm r f ≤ C` (for `C : ℝ≥0`) is equivalent to `HolderWith C r f`, so a finite seminorm is
the least Hölder constant, and for `r = 1` the least Lipschitz constant; if `f` is not Hölder, the
seminorm is `∞`. On a metric space `eHolderNorm r f ≤ C` is equivalent to the Hölder inequality for
every extended constant `C : ℝ≥0∞`. Its truncation `nnHolderNorm r f` is homogeneous in scalar
multiples of `f`, whether or not `f` is Hölder. On any pseudo-emetric space, the seminorm is lower
semicontinuous for pointwise convergence, unchanged by postcomposition with an isometry (in
particular by an isometric star), and satisfies the Leibniz estimate `[f g]_r ≤ ‖f‖_∞ [g]_r + ‖g‖_∞
[f]_r` for products of bounded maps into a seminormed ring.

For an `α`-Hölder `f` and a `β`-Hölder `g` between pseudo-extended metric spaces, the
`α β`-Hölder seminorm of `f ∘ g` is at most the seminorm of `f` times the `α`-th power of the
seminorm of `g`.

A map between pseudo-emetric spaces that
is Hölder of positive exponent on every compact subset of a set is continuous on that set
(`TauCeti.continuousOn_of_forall_isCompact_holderOnWith`). A map with a Hölder bound of positive
real exponent on a set, stated with `dist` and a real constant, is continuous on that set
(`TauCeti.continuousOn_of_dist_le_mul_rpow`, and its norm form for functions on `ℝ`,
`TauCeti.continuousOn_of_norm_sub_le_mul_rpow`).

## Main declarations

* `HolderOnWith.of_dist_le`: a Hölder bound stated with `dist` gives `HolderOnWith`; the converse
  is Mathlib's `HolderOnWith.dist_le`.
* `HolderOnWith.edist_toReal_le`: the real extended-distance bound for a Hölder map on a
  pseudometric domain.
* `HolderOnWith.sub`: differences preserve the exponent and add the Hölder constants.
* `MemHolder.sub`: the difference of two `r`-Hölder functions is `r`-Hölder.
* `HolderOnWith.norm_mul_increment_sub_le`: the product increment differs from the sum of the
  two left-point increments by a remainder of order `α + β`.
* `holderOnWith_iff_dist_le`: `HolderOnWith` is equivalent to the Hölder bound stated with `dist`.
* `HolderOnWith.isBounded_image`, `HolderOnWith.isBounded_image_of_ediam_ne_top`: a function Hölder
  on a bounded set, or on a set of finite extended diameter, has bounded image.
* `HolderOnWith.of_le_of_edist_le`, `HolderOnWith.of_le_of_dist_le`: a function satisfying a
  `β`-Hölder bound between points at distance less than `δ > 0`, with values within distance `D` of
  each other at points further apart, is `γ`-Hölder for `γ ≤ β`, with constant
  `K δ^(β - γ) + D δ^(-γ)`; the two state the bounds with `edist` and with `dist`.
* `TauCeti.exists_forall_holderOnWith_of_edist_le`: for `γ < β`, a `β`-Hölder function with a given
  constant and small enough oscillation has an arbitrarily small `γ`-Hölder constant.
* `TendstoUniformlyOn.eventually_holderOnWith`: functions `β`-Hölder with a common constant that
  tend to a constant map uniformly are eventually `γ`-Hölder with any given positive constant, for
  `γ < β`.
* `LipschitzOnWith.holderOnWith_of_norm_le`: a bounded `L`-Lipschitz function with norm bound
  `M` is Hölder of any exponent at most one with constant `L + 2 M`;
  `TauCeti.holderWith_of_norm_le_of_norm_sub_le` is the same bound for a function on a subset of
  a seminormed group, with real constants and the Lipschitz bound stated with norms.
* `TauCeti.exists_holderOnWith_of_lipschitzOnWith`: for `α < 1`, an `L`-Lipschitz function with a
  small enough bound has an arbitrarily small `α`-Hölder constant.
* `LocallyLipschitzOn.exists_holderOnWith_of_isCompact`: a function locally Lipschitz on `s` is
  Hölder of any exponent at most one on each compact subset of `s`.
* `TotallyBounded.exists_holderOnWith_of_dist_lt`: a function satisfying a `β`-Hölder bound
  between nearby points of a totally bounded set is `γ`-Hölder on the set for every `γ ≤ β`.
* `HolderOnWith.of_dist_lt_of_dist_le`: a function satisfying a Hölder bound with constant `K`
  between points at distance less than `δ`, with values within distance `D` of each other, is
  Hölder with constant `K + D δ^(-r)`.
* `HolderOnWith.comp_const_smul`: precomposing with a rescaling `z ↦ a • z` multiplies the Hölder
  constant by `‖a‖ ^ r`.
* `HolderOnWith.dist_le_mul_rpow_of_mem_ball`: on a ball of radius `ρ`, a Hölder function with
  constant `C` and exponent `r` stays within `C ρ^r` of its value at the centre.
* `HolderOnWith.extend_of_dense`: a Hölder function on a dense set extends to a Hölder
  function on the whole space.
* `Isometry.comp_holderOnWith`, `Isometry.comp_holderWith`: postcomposition with an isometry
  preserves Hölder bounds.
* `Isometry.holderWith_comp_iff`: postcomposition with an isometry preserves global Hölder bounds
  in both directions.
* `LipschitzWith.comp_holderOnWith`, `LipschitzWith.comp_holderWith`: postcomposition with a
  `K`-Lipschitz map keeps the exponent and multiplies the Hölder constant by `K`.
* `HolderWith.comp_lipschitzWith_one`: precomposition with a `1`-Lipschitz map keeps the Hölder
  constant and exponent.
* `HolderOnWith.comp_lipschitzOnWith`: precomposition with a `K`-Lipschitz map keeps the exponent
  and multiplies the Hölder constant by `K ^ r`.
* `HolderWith.sum`: a finite sum of Hölder functions is Hölder.
* `HolderOnWith.congr`: Hölder continuity on a set transfers to a function agreeing there.
* `HolderOnWith.prodMk`: a pair of Hölder functions with a common exponent is Hölder.
* `HolderOnWith.add`: sums of Hölder functions on a set.
* `TauCeti.exists_forall_holderOnWith_of_finite`: finitely many Hölder functions on a set have
  a common Hölder constant.
* `HolderOnWith.smul`: scalar multiples of Hölder functions on a set.
* `HolderWith.norm_add_add_sub_two_nsmul_le`: the second differences of an `r`-Hölder function
  with constant `C` are at most `2 C ‖h‖ ^ r`.
* `HolderOnWith.inv₀`: the reciprocal of a Hölder function bounded away from zero is Hölder.
* `HolderOnWith.of_tendsto`, `HolderWith.of_tendsto`: a pointwise limit of Hölder functions with
  a common constant is Hölder with that constant.
* `HolderOnWith.of_subset_closure`: a Hölder bound on `s` holds on every `t ⊆ closure s` at whose
  points the function is continuous within `s`.
* `HolderOnWith.tendsto_extendFrom`, `HolderOnWith.holderOnWith_extendFrom`,
  `HolderOnWith.extendFrom_closure`: a function Hölder on `s` with a positive exponent and complete
  values converges along `s` at each point, and its limit extension `extendFrom s f` is Hölder on
  the closure of `s`.
* `HolderOnWith.exists_eqOn_holderOnWith_closure`: a function Hölder on `s` of any exponent, with
  complete values, agrees on `s` with a function Hölder on the closure of `s`;
  `HolderOnWith.exists_eqOn_holderOnWith_closure_mapsTo` adds that the extension maps the closure
  into any complete set that contains the values on `s`, such as a closed ball.
* `holderWith_zero_of_nnnorm_le`: a function bounded by `M` is Hölder of exponent zero with
  constant `2 M`.
* `IsCompact.exists_holderOnWith_thickening_and_isBounded_image`,
  `IsCompact.exists_holderOnWith_thickening_and_norm_le`: a function which is Hölder near each
  point of a compact set `K` is Hölder with one constant, and bounded, on a thickening of `K`.
* `IsCompact.exists_holderOnWith_of_forall_holderOnWith_ball_inter`: Hölder bounds on the
  parts in a compact set `s` of balls around its points, proportional to a bound of the function,
  give a Hölder bound on `s` with a constant depending only on the balls and the weights.
* `IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`: if `s` lies in a compact set `k` and
  every point of `k` has a neighbourhood `T` with `f` Hölder on `T ∩ s`, then `f` is Hölder on `s`;
  the points of `k` need not lie in `s`, so Hölder bounds up to the frontier of an open set with
  compact closure patch to a Hölder bound on the set.
* `TauCeti.exists_holderOnWith_inter_ball_of_forall_isCompact`: conversely, a function that is
  Hölder on every compact subset of a relative neighbourhood `S` of a point of `S` is Hölder on a
  relative ball around it, with no local compactness assumption.
* `IsCompact.exists_holderOnWith_of_eventuallyEq`: a function that is constant near each point of
  a compact set `K` is Hölder of every exponent on `K`.
* `le_mul_edist_rpow_iff`: between distinct points, a bound by a multiple of `edist x y ^ r` is a
  bound on the difference quotient.
* `eHolderNorm_le_iff`: `eHolderNorm r f ≤ C` if and only if the Hölder inequality holds with the
  extended constant `C`.
* `edist_le_eHolderNorm_mul`: the Hölder inequality holds with the Hölder seminorm as constant.
* `MemHolder.eHolderNorm_comp_le`, `MemHolder.nnHolderNorm_comp_le`: the Hölder seminorm of a
  composition of Hölder functions.
* `eHolderNorm_eq_iSup`, `eHolderNorm_eq_iSup_dist`: the Hölder seminorm is the supremum of the
  difference quotients.
* `TauCeti.eHolderNorm_of_subsingleton`, `TauCeti.eHolderNorm_eq_edist_div_of_forall_eq_or_eq`:
  the Hölder seminorm on a space with at most one point is `0`, and on a space with at most two
  points it is the single difference quotient.
* `TauCeti.edist_div_rpow_le_eHolderNorm`: each difference quotient is at most the Hölder seminorm.
* `TauCeti.eHolderNorm_smul`, `nnHolderNorm_smul`: scalar homogeneity of Mathlib's `eHolderNorm` on
  pseudo-emetric spaces, and of `nnHolderNorm` without assuming that the map is Hölder.
* `TauCeti.eHolderNorm_le_coe_iff`, `TauCeti.eHolderNorm_le_coe_iff_of_ne_zero_or`: on a
  pseudometric space, `eHolderNorm r f ≤ C` if and only if `HolderWith C r f`; on a pseudo-emetric
  space this holds for `C ≠ 0`.
* `MemHolder.holderWith_nnHolderNorm`: on a pseudometric space, the Hölder seminorm of a Hölder map
  is itself a Hölder constant.
* `TauCeti.eHolderNorm_one_le_coe_iff`: on a pseudometric space, `eHolderNorm 1 f ≤ K` if and only
  if `f` is `K`-Lipschitz.
* `TauCeti.lowerSemicontinuous_eHolderNorm`: the Hölder seminorm is lower semicontinuous for
  pointwise convergence.
* `Isometry.eHolderNorm_comp`, `TauCeti.eHolderNorm_star`: postcomposition with an isometry, such
  as an isometric star, does not change the Hölder seminorm.
* `TauCeti.eHolderNorm_mul_le`: the Leibniz estimate for the Hölder seminorm of a product.
-/

public section

open Set Filter Topology
open scoped NNReal ENNReal

/-- A Hölder bound stated with `dist` gives `HolderOnWith`, which is phrased with `edist`. This is
the converse of `HolderOnWith.dist_le`. -/
theorem HolderOnWith.of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- For functions `X` and `Y` into a seminormed ring, not necessarily commutative, that are Hölder
on `S` with constants `Cx`, `Cy` and exponents `α`, `β`, the sum of the two left-point increments
approximates the product increment between `u, v ∈ S` with error at most
`Cx * Cy * dist v u ^ (α + β)`. -/
theorem HolderOnWith.norm_mul_increment_sub_le {D R : Type*} [PseudoMetricSpace D]
    [NonUnitalSeminormedRing R] {X Y : D → R} {S : Set D} {Cx Cy α β : ℝ≥0}
    (hX : HolderOnWith Cx α X S) (hY : HolderOnWith Cy β Y S) {u v : D}
    (hu : u ∈ S) (hv : v ∈ S) :
    ‖X v * Y v - X u * Y u - ((X v - X u) * Y u + X u * (Y v - Y u))‖ ≤
      (Cx : ℝ) * Cy * dist v u ^ ((α : ℝ) + β) := by
  have hXuv := hX.dist_le hv hu
  have hYuv := hY.dist_le hv hu
  rw [dist_eq_norm] at hXuv hYuv
  have hcross : X v * Y v - X u * Y u - ((X v - X u) * Y u + X u * (Y v - Y u)) =
      (X v - X u) * (Y v - Y u) := by noncomm_ring
  rw [hcross, Real.rpow_add_of_nonneg dist_nonneg α.coe_nonneg β.coe_nonneg, mul_mul_mul_comm]
  exact (norm_mul_le _ _).trans <|
    mul_le_mul hXuv hYuv (norm_nonneg _) ((norm_nonneg _).trans hXuv)

/-- The sum of two functions that are Hölder on `s` with a common exponent is Hölder on `s`, with
the sum of the constants. Compare Mathlib's `HolderWith.add`. -/
theorem HolderOnWith.add {X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    {C C' r : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C r f s)
    (hg : HolderOnWith C' r g s) : HolderOnWith (C + C') r (f + g) s := fun x hx y hy => by
  simp only [Pi.add_apply, ENNReal.coe_add, add_mul]
  exact (edist_add_add_le (f x) (g x) (f y) (g y)).trans (add_le_add (hf x hx y hy) (hg x hx y hy))

/-- The negation of a function Hölder on `s` is Hölder on `s` with the same constant and
exponent. -/
theorem HolderOnWith.neg {X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X} (hf : HolderOnWith C r f s) :
    HolderOnWith C r (-f) s := fun x hx y hy => by
  simpa only [Pi.neg_apply, edist_neg_neg] using hf x hx y hy

/-- The difference of two Hölder functions on a set has the same exponent and the sum
of their Hölder constants. -/
theorem HolderOnWith.sub {X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    {C D r : ℝ≥0} {f g : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hg : HolderOnWith D r g s) :
    HolderOnWith (C + D) r (f - g) s := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- The negation of a Hölder function is Hölder with the same constant and exponent. -/
theorem HolderWith.neg {X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) : HolderWith C r (-f) :=
  holderOnWith_univ.1 ((hf.holderOnWith univ).neg)

/-- The difference of two `r`-Hölder functions is `r`-Hölder. Compare `MemHolder.add`. -/
theorem MemHolder.sub {X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y] {r : ℝ≥0}
    {f g : X → Y} (hf : MemHolder r f) (hg : MemHolder r g) : MemHolder r (f - g) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  -- `HolderWith` is `HolderOnWith` on `univ`, where `HolderOnWith.sub` applies.
  exact ⟨C + D, holderOnWith_univ.1 ((hC.holderOnWith univ).sub (hD.holderOnWith univ))⟩

/-- `HolderOnWith` is equivalent to the Hölder bound stated with `dist`. Compare
`lipschitzOnWith_iff_dist_le_mul`. -/
theorem holderOnWith_iff_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X} :
    HolderOnWith C r f s ↔ ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ) :=
  ⟨fun hf _ hx _ hy => hf.dist_le hx hy, HolderOnWith.of_dist_le⟩

/-- A function Hölder on a set of finite extended diameter, with values in a pseudometric space, has
bounded image. -/
theorem HolderOnWith.isBounded_image_of_ediam_ne_top {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoMetricSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X} (hf : HolderOnWith C r f s)
    (hs : Metric.ediam s ≠ ∞) : Bornology.IsBounded (f '' s) :=
  Metric.isBounded_iff_ediam_ne_top.2 <| ne_top_of_le_ne_top (ENNReal.mul_ne_top
    ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg hs)) hf.ediam_image_le

/-- A function Hölder on a bounded set has bounded image. Compare
`LipschitzWith.isBounded_image`. -/
theorem HolderOnWith.isBounded_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X} (hf : HolderOnWith C r f s)
    (hs : Bornology.IsBounded s) : Bornology.IsBounded (f '' s) :=
  hf.isBounded_image_of_ediam_ne_top (Metric.isBounded_iff_ediam_ne_top.1 hs)

/-- Postcomposition with an isometry preserves a Hölder bound on a set, with the same constant
and exponent. -/
theorem Isometry.comp_holderOnWith {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {g : Y → Z} (hg : Isometry g) {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) : HolderOnWith C r (g ∘ f) s := fun x hx y hy => by
  simpa only [Function.comp_apply, hg.edist_eq] using hf x hx y hy

/-- Postcomposition with an isometry preserves a global Hölder bound, with the same constant and
exponent. -/
theorem Isometry.comp_holderWith {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {g : Y → Z} (hg : Isometry g) {C r : ℝ≥0} {f : X → Y}
    (hf : HolderWith C r f) : HolderWith C r (g ∘ f) :=
  holderOnWith_univ.mp (hg.comp_holderOnWith (hf.holderOnWith univ))

/-- Postcomposition with a `K`-Lipschitz map preserves a Hölder bound on a set with the same
exponent, multiplying the constant by `K`. -/
theorem LipschitzWith.comp_holderOnWith {X Y Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] {K : ℝ≥0} {g : Y → Z} (hg : LipschitzWith K g)
    {C r : ℝ≥0} {f : X → Y} {s : Set X} (hf : HolderOnWith C r f s) :
    HolderOnWith (K * C) r (g ∘ f) s := by
  have h := hg.holderWith.comp_holderOnWith hf
  rwa [NNReal.coe_one, NNReal.rpow_one, one_mul] at h

/-- Postcomposition with a `K`-Lipschitz map preserves a global Hölder bound with the same
exponent, multiplying the constant by `K`. -/
theorem LipschitzWith.comp_holderWith {X Y Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] {K : ℝ≥0} {g : Y → Z} (hg : LipschitzWith K g)
    {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) : HolderWith (K * C) r (g ∘ f) :=
  holderOnWith_univ.mp (hg.comp_holderOnWith (hf.holderOnWith univ))

/-- Precomposition with a `1`-Lipschitz map preserves a global Hölder bound, with the same constant
and exponent. -/
theorem HolderWith.comp_lipschitzWith_one {X Y Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] {C r : ℝ≥0} {g : Y → Z} {f : X → Y}
    (hg : HolderWith C r g) (hf : LipschitzWith 1 f) : HolderWith C r (g ∘ f) := by
  have h := hg.comp (holderWith_one.2 hf)
  rwa [mul_one, NNReal.one_rpow, mul_one] at h

/-- An `r`-Hölder function on `t` after a map that is `K`-Lipschitz on `s` and maps `s` into `t`
is `r`-Hölder on `s`, with constant `C K ^ r`. -/
theorem HolderOnWith.comp_lipschitzOnWith {X Y Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] {C r K : ℝ≥0} {g : Y → Z} {t : Set Y}
    (hg : HolderOnWith C r g t) {f : X → Y} {s : Set X} (hf : LipschitzOnWith K f s)
    (hst : MapsTo f s t) : HolderOnWith (C * K ^ (r : ℝ)) r (g ∘ f) s := by
  simpa only [mul_one] using hg.comp hf.holderOnWith hst

/-- Postcomposition with an isometry neither creates nor destroys a global Hölder bound: `g ∘ f`
is Hölder with constant `C` and exponent `r` exactly when `f` is. -/
theorem Isometry.holderWith_comp_iff {X Y Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] {g : Y → Z} (hg : Isometry g) {C r : ℝ≥0}
    {f : X → Y} : HolderWith C r (g ∘ f) ↔ HolderWith C r f := by
  simp only [HolderWith, Function.comp_apply, hg.edist_eq]

/-- A map between pseudo-emetric spaces that satisfies the `β`-Hölder bound with constant `K`
between points of `s` at distance less than `δ > 0`, and whose values at points of `s` at distance
at least `δ` lie within distance `D` of each other, is `γ`-Hölder on `s` for every `γ ≤ β`, with
constant `K δ^(β - γ) + D δ^(-γ)`. The distances may be infinite. Compare Mathlib's
`HolderOnWith.of_le`, which bounds the domain instead of the values. -/
theorem HolderOnWith.of_le_of_edist_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {K D δ β γ : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : ∀ x ∈ s, ∀ y ∈ s, edist x y < δ → edist (f x) (f y) ≤ K * edist x y ^ (β : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, δ ≤ edist x y → edist (f x) (f y) ≤ D) (hγβ : γ ≤ β) (hδ : 0 < δ) :
    HolderOnWith (K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) γ f s := by
  have hγβ' : (γ : ℝ) ≤ β := NNReal.coe_le_coe.2 hγβ
  intro x hx y hy
  rw [ENNReal.coe_add, add_mul]
  rcases lt_or_ge (edist x y) δ with h | h
  · refine le_trans ?_ le_self_add
    calc edist (f x) (f y) ≤ K * edist x y ^ (β : ℝ) := hf x hx y hy h
      _ = K * edist x y ^ ((β : ℝ) - γ) * edist x y ^ (γ : ℝ) := by
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hγβ') γ.coe_nonneg,
          sub_add_cancel]
      _ ≤ ↑(K * δ ^ ((β : ℝ) - γ)) * edist x y ^ (γ : ℝ) := by
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hγβ')]
        gcongr
  · refine le_trans ?_ le_add_self
    calc edist (f x) (f y) ≤ D := hD x hx y hy h
      _ = ↑(D * δ ^ (-(γ : ℝ))) * (δ : ℝ≥0∞) ^ (γ : ℝ) := by
        rw [← ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg, ← ENNReal.coe_mul, mul_assoc,
          ← NNReal.rpow_add hδ.ne', neg_add_cancel, NNReal.rpow_zero, mul_one]
      _ ≤ ↑(D * δ ^ (-(γ : ℝ))) * edist x y ^ (γ : ℝ) := by gcongr

/-- A function that satisfies the `β`-Hölder bound with constant `K` between points of `s` at
distance less than `δ > 0`, and whose values at points of `s` at distance at least `δ` lie within
distance `D` of each other, is
`γ`-Hölder on `s` for every `γ ≤ β`, with constant `K δ^(β - γ) + D δ^(-γ)`: the `β`-Hölder bound
is used at distances less than `δ` and the bound `D` at larger distances. A small scale makes the
coefficient of `K` small at the price of a large coefficient of `D`. For `β = 1` the hypothesis is
a Lipschitz bound between nearby points, as given by a derivative bound on balls of radius `δ`.
Compare Mathlib's `HolderOnWith.of_le`, which bounds the domain instead of the values. -/
theorem HolderOnWith.of_le_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K D δ β γ : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, δ ≤ dist x y → dist (f x) (f y) ≤ D) (hγβ : γ ≤ β) (hδ : 0 < δ) :
    HolderOnWith (K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) γ f s := by
  refine HolderOnWith.of_le_of_edist_le (fun x hx y hy h => ?_) (fun x hx y hy h => ?_) hγβ hδ
  · rw [eDist_nnDist] at h ⊢
    rw [eDist_nnDist, ← ENNReal.coe_rpow_of_nonneg _ β.coe_nonneg]
    exact_mod_cast hf x hx y hy (by exact_mod_cast h)
  · rw [eDist_nnDist] at h ⊢
    exact_mod_cast hD x hx y hy (by exact_mod_cast h)

/-- A function that satisfies the Hölder bound with constant `K` and exponent `r` between points of
`s` at distance less than `δ > 0`, and whose values at points of `s` at distance at least `δ` lie
within distance `D` of each other, is Hölder on `s` with constant `K + D δ^(-r)`. This passes from
Hölder bounds on the pieces of a cover of `s` to a Hölder bound on `s`, with `δ` a Lebesgue number
of the cover (`lebesgue_number_lemma_of_metric`). -/
theorem HolderOnWith.of_dist_lt_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K D δ r : ℝ≥0} {f : X → Y} {s : Set X} (hδ : 0 < δ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (r : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, δ ≤ dist x y → dist (f x) (f y) ≤ D) :
    HolderOnWith (K + D * δ ^ (-(r : ℝ))) r f s := by
  simpa using HolderOnWith.of_le_of_dist_le hf hD le_rfl hδ

/-- A function that is `r`-Hölder on a compact interval `[a, b]` is `s`-Hölder there for every
`s ≤ r`, with the constant multiplied by `(b - a) ^ (r - s)`. This is Mathlib's
`HolderOnWith.of_le` with the diameter of `[a, b]` as the bound on distances. -/
theorem HolderOnWith.of_le_Icc {Y : Type*} [PseudoEMetricSpace Y] {C r s : ℝ≥0} {f : ℝ → Y}
    {a b : ℝ} (hf : HolderOnWith C r f (Set.Icc a b)) (hsr : s ≤ r) :
    HolderOnWith (C * (b - a).toNNReal ^ (r - s : ℝ)) s f (Set.Icc a b) :=
  hf.of_le (fun _ hx _ hy => (Metric.edist_le_ediam_of_mem hx hy).trans_eq (Real.ediam_Icc a b))
    hsr

/-- A function that is `β`-Hölder on `s` with constant `K` and bounded in norm by `D` there is
`γ`-Hölder on `s` for every `γ ≤ β`, with constant `K δ^(β - γ) + 2 D δ^(-γ)` for every scale
`δ > 0`. This is `HolderOnWith.of_le_of_edist_le` with the oscillation bounded by `2 D`. -/
theorem HolderOnWith.of_le_of_norm_le {X Y : Type*} [PseudoEMetricSpace X]
    [SeminormedAddCommGroup Y] {K D δ β γ : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith K β f s) (hD : ∀ x ∈ s, ‖f x‖ ≤ D) (hγβ : γ ≤ β) (hδ : 0 < δ) :
    HolderOnWith (K * δ ^ ((β : ℝ) - γ) + 2 * D * δ ^ (-(γ : ℝ))) γ f s := by
  refine HolderOnWith.of_le_of_edist_le (fun x hx y hy _ => hf x hx y hy) (fun x hx y hy _ => ?_)
    hγβ hδ
  rw [eDist_nnDist, ENNReal.coe_le_coe, two_mul, ← NNReal.coe_le_coe, coe_nnDist, NNReal.coe_add]
  exact (dist_le_norm_add_norm _ _).trans (add_le_add (hD x hx) (hD y hy))

/-- A `β`-Hölder function with constant `K` bounded in norm by `D` is `γ`-Hölder for every
`γ ≤ β`, with constant `K δ^(β - γ) + 2 D δ^(-γ)` for every scale `δ > 0`. -/
theorem HolderWith.of_le_of_norm_le {X Y : Type*} [PseudoEMetricSpace X]
    [SeminormedAddCommGroup Y] {K D δ β γ : ℝ≥0} {f : X → Y} (hf : HolderWith K β f)
    (hD : ∀ x, ‖f x‖ ≤ D) (hγβ : γ ≤ β) (hδ : 0 < δ) :
    HolderWith (K * δ ^ ((β : ℝ) - γ) + 2 * D * δ ^ (-(γ : ℝ))) γ f :=
  holderOnWith_univ.1 ((hf.holderOnWith univ).of_le_of_norm_le (fun x _ => hD x) hγβ hδ)

/-- **A small oscillation makes the lower Hölder constants small.** For `γ < β`, a constant `K` and
`ε > 0` there is `D > 0` such that every map that is `β`-Hölder with constant `K` on a set `s`, and
whose values on `s` lie within distance `D` of each other, is `γ`-Hölder on `s` with constant
`ε`. -/
theorem TauCeti.exists_forall_holderOnWith_of_edist_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {β γ : ℝ≥0} (hγβ : γ < β) (K : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ ⦃f : X → Y⦄ ⦃s : Set X⦄, HolderOnWith K β f s →
      (∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ D) → HolderOnWith ε γ f s := by
  -- A scale `δ > 0` at which the `β`-Hölder bound contributes less than `ε / 2`.
  obtain ⟨δ, hδ, hδ0⟩ := ((eventually_mul_rpow_lt_nhdsGT_zero (sub_pos.2 (NNReal.coe_lt_coe.2 hγβ))
    K (half_pos (NNReal.coe_pos.2 hε))).and self_mem_nhdsWithin).exists
  lift δ to ℝ≥0 using (mem_Ioi.1 hδ0).le
  replace hδ : K * δ ^ ((β : ℝ) - γ) < ε / 2 := by exact_mod_cast hδ
  have hδ0 : 0 < δ := by exact_mod_cast mem_Ioi.1 hδ0
  refine ⟨ε / 2 * δ ^ (γ : ℝ), by positivity, fun f s hf hD ↦
    (HolderOnWith.of_le_of_edist_le (fun x hx y hy _ ↦ hf x hx y hy)
      (fun x hx y hy _ ↦ hD x hx y hy) hγβ.le hδ0).mono_const ?_⟩
  rw [mul_assoc, ← NNReal.rpow_add hδ0.ne', add_neg_cancel, NNReal.rpow_zero, mul_one]
  exact (add_le_add hδ.le le_rfl).trans (add_halves ε).le

/-- **Convergence in every lower Hölder exponent.** If the maps `u i` are eventually `β`-Hölder on
`s` with a common constant `K` and converge uniformly on `s` to a constant map, then for `γ < β`
their `γ`-Hölder constants on `s` tend to zero: for every `ε > 0`, eventually `u i` is `γ`-Hölder
on `s` with constant `ε`. For `γ = β` this fails: on `ℝ`, with `0 < β ≤ 1` and
`v x = min (|x| ^ β) 1`, the differences `x ↦ v (x + t) - v x` tend to zero uniformly as `t → 0`
and are `β`-Hölder with a common constant, but comparing the points `-t` and `0` shows that their
`β`-Hölder constants are at least `2` for small `t > 0`. -/
theorem TendstoUniformlyOn.eventually_holderOnWith {ι X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {l : Filter ι} {u : ι → X → Y} {y₀ : Y} {s : Set X} {K β γ ε : ℝ≥0}
    (hu : TendstoUniformlyOn u (fun _ ↦ y₀) l s) (hK : ∀ᶠ i in l, HolderOnWith K β (u i) s)
    (hγβ : γ < β) (hε : 0 < ε) : ∀ᶠ i in l, HolderOnWith ε γ (u i) s := by
  obtain ⟨D, hD, h⟩ := TauCeti.exists_forall_holderOnWith_of_edist_le (X := X) (Y := Y) hγβ K hε
  filter_upwards [hK, EMetric.tendstoUniformlyOn_iff.1 hu (D / 2)
    (ENNReal.half_pos (ENNReal.coe_ne_zero.2 hD.ne'))] with i hKi hDi
  exact h hKi fun x hx y hy ↦ (edist_triangle_left _ _ y₀).trans
    ((add_le_add (hDi x hx).le (hDi y hy).le).trans (ENNReal.add_halves _).le)

/-- A function that is Hölder continuous with constant `C` and exponent `r` on the ball
`ball x₀ ρ` stays within `C ρ^r` of its value at the centre. -/
theorem HolderOnWith.dist_le_mul_rpow_of_mem_ball {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C r : ℝ≥0} {f : X → Y} {x₀ x : X} {ρ : ℝ}
    (hf : HolderOnWith C r f (Metric.ball x₀ ρ)) (hx : x ∈ Metric.ball x₀ ρ) :
    dist (f x) (f x₀) ≤ C * ρ ^ (r : ℝ) :=
  hf.dist_le_of_le hx (Metric.mem_ball_self (dist_nonneg.trans_lt (Metric.mem_ball.1 hx)))
    (Metric.mem_ball.1 hx).le

/-- A function that is Hölder continuous with constant `C` and exponent `r` on the closure of a
bounded set `s` with nonempty frontier, and bounded in norm by `K` on the frontier, is bounded by
`K + C (diam s) ^ r` on the closure: every point of the closure is within `diam s` of a frontier
point. -/
theorem HolderOnWith.norm_le_add_mul_diam_rpow {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] {C r : ℝ≥0} {f : X → Y} {s : Set X} {K : ℝ}
    (hf : HolderOnWith C r f (closure s)) (hs : Bornology.IsBounded s)
    (hne : (frontier s).Nonempty) (hK : ∀ z ∈ frontier s, ‖f z‖ ≤ K) {x : X}
    (hx : x ∈ closure s) : ‖f x‖ ≤ K + C * Metric.diam s ^ (r : ℝ) := by
  obtain ⟨z, hz⟩ := hne
  have hzc := frontier_subset_closure hz
  have hxz : dist x z ^ (r : ℝ) ≤ Metric.diam s ^ (r : ℝ) :=
    Real.rpow_le_rpow dist_nonneg ((Metric.dist_le_diam_of_mem hs.closure hx hzc).trans_eq
      (Metric.diam_closure s)) r.coe_nonneg
  have hfxz := hf.dist_le hx hzc
  rw [dist_eq_norm] at hfxz
  nlinarith [norm_le_norm_add_norm_sub' (f x) (f z), hK z hz, C.coe_nonneg]

/-- A function that is Hölder continuous with constant `C` and exponent `r` on a bounded set `s`
stays within `C (diam s) ^ r` of a constant on `s`: of its value at any point of `s`, or of any
vector if `s` is empty. -/
theorem HolderOnWith.exists_forall_norm_sub_le {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] {C r : ℝ≥0} {f : X → Y} {s : Set X} (hf : HolderOnWith C r f s)
    (hs : Bornology.IsBounded s) : ∃ e : Y, ∀ x ∈ s, ‖f x - e‖ ≤ C * Metric.diam s ^ (r : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨0, by simp⟩
  · exact ⟨f y, fun x hx => by
      rw [← dist_eq_norm]
      exact hf.dist_le_of_le hx hy (Metric.dist_le_diam_of_mem hs hx hy)⟩

/-- A bounded Lipschitz map is Hölder for every exponent at most one, without a bounded-domain
assumption. The scale-one estimate uses the Lipschitz constant plus twice the value bound. -/
theorem LipschitzOnWith.holderOnWith_of_norm_le {X F : Type*}
    [PseudoEMetricSpace X] [SeminormedAddCommGroup F]
    {s : Set X} {f : X → F}
    {L M α : ℝ≥0} (h : LipschitzOnWith L f s) (hb : ∀ x ∈ s, ‖f x‖ ≤ M) (hα : α ≤ 1) :
    HolderOnWith (L + 2 * M) α f s := by
  simpa using h.holderOnWith.of_le_of_norm_le hb hα one_pos

namespace TauCeti

/-- A function on a subset of a seminormed group, bounded by `M` and with
`‖φ z - φ w‖ ≤ L ‖z - w‖`, is Hölder for every exponent at most one with constant `L + 2 M`. -/
theorem holderWith_of_norm_le_of_norm_sub_le {V E : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup E] {s : Set V} {φ : s → E} {L M : ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    (hM : ∀ z, ‖φ z‖ ≤ M) (hL : ∀ z w, ‖φ z - φ w‖ ≤ L * ‖(z : V) - w‖) :
    HolderWith (L.toNNReal + 2 * M.toNNReal) α φ := by
  have hLip : LipschitzWith L.toNNReal φ := LipschitzWith.of_dist_le_mul fun z w ↦ by
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact (hL z w).trans (by gcongr; exact Real.le_coe_toNNReal L)
  exact holderOnWith_univ.mp (hLip.lipschitzOnWith.holderOnWith_of_norm_le
    (fun z _ ↦ (hM z).trans (Real.le_coe_toNNReal M)) hα)

/-- **A small Lipschitz function has a small Hölder constant.** For `α < 1`, a Lipschitz constant
`L` and `ε > 0`, there is `δ > 0` such that every `L`-Lipschitz function on a set `s` bounded by
`δ` there is `α`-Hölder on `s` with constant `ε`. -/
theorem exists_holderOnWith_of_lipschitzOnWith {X Y : Type*} [PseudoEMetricSpace X]
    [SeminormedAddCommGroup Y] {α : ℝ≥0} (hα1 : α < 1) (L : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃g : X → Y⦄ ⦃s : Set X⦄, LipschitzOnWith L g s →
      (∀ x ∈ s, ‖g x‖ ≤ δ) → HolderOnWith ε α g s := by
  obtain ⟨D, hD, h⟩ := exists_forall_holderOnWith_of_edist_le (X := X) (Y := Y)
    (hα1 : α < 1) L hε
  refine ⟨D / 2, half_pos hD, fun g s hg hb ↦ h hg.holderOnWith fun x hx y hy ↦ ?_⟩
  rw [eDist_nnDist, ENNReal.coe_le_coe, ← add_halves D, ← NNReal.coe_le_coe, coe_nnDist,
    NNReal.coe_add]
  exact (dist_le_norm_add_norm _ _).trans (add_le_add (hb x hx) (hb y hy))

end TauCeti

/-- A function locally Lipschitz on `s`, with values in a pseudometric space, is `α`-Hölder on each
compact subset of `s`, for every `α ≤ 1`. Points of `s` may be at infinite distance. -/
theorem LocallyLipschitzOn.exists_holderOnWith_of_isCompact {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoMetricSpace Y] {s K : Set X} {f : X → Y} {α : ℝ≥0}
    (hf : LocallyLipschitzOn s f) (hα : α ≤ 1) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ C, HolderOnWith C α f K := by
  replace hf := hf.mono hKs
  obtain ⟨D, hD⟩ := Metric.isBounded_iff_nnDist.1
    (hK.image_of_continuousOn hf.continuousOn).isBounded
  -- One Lipschitz constant `L` works at one scale `δ`; further apart, the values are at distance
  -- at most `D`.
  obtain ⟨δ, hδ, L, hL⟩ := hf.exists_forall_lipschitzOnWith_eball_inter hK
  refine ⟨_, HolderOnWith.of_le_of_edist_le (K := L) (D := D) (β := 1) (fun x hx y hy hxy ↦ ?_)
    (fun x hx y hy _ ↦ ?_) hα hδ⟩
  · exact (hL x hx).holderOnWith x ⟨Metric.mem_eball_self (ENNReal.coe_pos.2 hδ), hx⟩ y
      ⟨by rwa [Metric.mem_eball'], hy⟩
  · rw [eDist_nnDist, ENNReal.coe_le_coe]
    exact hD (mem_image_of_mem f hx) (mem_image_of_mem f hy)

/-- A function satisfying a `β`-Hölder bound between points of a totally bounded set `s` at
distance less than `δ > 0` is `γ`-Hölder on all of `s` for every `γ ≤ β`: finitely many balls of
radius `δ` cover `s`, so the values of the function on `s` are bounded. -/
theorem TotallyBounded.exists_holderOnWith_of_dist_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K δ β γ : ℝ≥0} {f : X → Y} {s : Set X} (hs : TotallyBounded s)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ))
    (hγβ : γ ≤ β) (hδ : 0 < δ) :
    ∃ C, HolderOnWith C γ f s := by
  obtain ⟨t, hts, ht, hst⟩ := totallyBounded_iff_subset.1 hs _ (Metric.dist_mem_uniformity hδ)
  -- Each value of `f` on `s` is within `K δ^β` of a value at one of the finitely many centres.
  have hb : Bornology.IsBounded (f '' s) := by
    refine ((Bornology.isBounded_biUnion ht).2 fun y _ ↦
      Metric.isBounded_closedBall (x := f y) (r := K * (δ : ℝ) ^ (β : ℝ))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hst hx)
    refine mem_iUnion₂.2 ⟨y, hy, Metric.mem_closedBall.2 ((hf x hx y (hts hy) hxy).trans ?_)⟩
    gcongr
    exact le_of_lt hxy
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hb
  exact ⟨_, HolderOnWith.of_le_of_dist_le (D := D.toNNReal) hf
    (fun x hx y hy _ ↦ (hD (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans
      (Real.le_coe_toNNReal D)) hγβ hδ⟩

/-- If `g` is `r`-Hölder with constant `C` on `t` and rescaling by `a` maps `s` into `t`, then
`z ↦ g (a • z)` is `r`-Hölder on `s` with constant `C ‖a‖ ^ r`. -/
theorem HolderOnWith.comp_const_smul {𝕜 E X : Type*} [SeminormedAddGroup 𝕜] [PseudoMetricSpace E]
    [Zero E] [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] [PseudoEMetricSpace X] {g : E → X} {C r : ℝ≥0}
    {s t : Set E} (hg : HolderOnWith C r g t) (a : 𝕜) (hst : MapsTo (a • ·) s t) :
    HolderOnWith (C * ‖a‖₊ ^ (r : ℝ)) r (fun z ↦ g (a • z)) s :=
  hg.comp_lipschitzOnWith (TauCeti.lipschitzWith_smul_of_isBoundedSMul a).lipschitzOnWith hst

/-- A finite sum of functions that are Hölder on `t` with a common exponent is Hölder on `t`, with
the sum of the constants. Compare `HolderWith.sum`. -/
theorem HolderOnWith.sum {ι X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    {s : Finset ι} {C : ι → ℝ≥0} {r : ℝ≥0} {f : ι → X → Y} {t : Set X}
    (hf : ∀ i ∈ s, HolderOnWith (C i) r (f i) t) :
    HolderOnWith (∑ i ∈ s, C i) r (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HolderWith.const.holderOnWith t
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) (g := fun x => ∑ i ∈ s, f i x)

/-- A finite sum of Hölder functions with a common exponent is Hölder, with the sum of the
constants. -/
theorem HolderWith.sum {ι X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    {s : Finset ι} {C : ι → ℝ≥0} {r : ℝ≥0} {f : ι → X → Y}
    (hf : ∀ i ∈ s, HolderWith (C i) r (f i)) :
    HolderWith (∑ i ∈ s, C i) r (fun x => ∑ i ∈ s, f i x) :=
  holderOnWith_univ.1 (HolderOnWith.sum fun i hi => (hf i hi).holderOnWith univ)

/-- A natural multiple `n • f` of an `r`-Hölder map `f` with constant `C` is `r`-Hölder with
constant `n C`. Compare Mathlib's `HolderWith.smul`, which needs a normed scalar group. -/
theorem HolderWith.nsmul {X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    {C r : ℝ≥0} {f : X → Y} (n : ℕ) (hf : HolderWith C r f) :
    HolderWith (n * C) r (n • f) := by
  simpa [Finset.sum_const, Pi.smul_def] using
    HolderWith.sum (s := Finset.range n) (C := fun _ ↦ C) (f := fun _ ↦ f) fun _ _ ↦ hf

/-- A sum of `cᵢ` copies of maps `fᵢ` which are `r`-Hölder with constants `Cᵢ` is `r`-Hölder
with constant `∑ cᵢ Cᵢ`. -/
theorem HolderWith.sum_nsmul {ι X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    {C : ι → ℝ≥0} {r : ℝ≥0} (s : Finset ι) (c : ι → ℕ) {f : ι → X → Y}
    (hf : ∀ i ∈ s, HolderWith (C i) r (f i)) :
    HolderWith (∑ i ∈ s, c i * C i) r fun x ↦ ∑ i ∈ s, c i • f i x :=
  HolderWith.sum fun i hi ↦ (hf i hi).nsmul (c i)

/-- A function that agrees on `s` with a function Hölder on `s` is Hölder on `s`, with the same
constant and exponent. -/
theorem HolderOnWith.congr {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C r f s) (h : EqOn f g s) :
    HolderOnWith C r g s := fun x hx y hy => by
  rw [← h hx, ← h hy]
  exact hf x hx y hy

/-- Two functions that are Hölder on `s` with a common exponent give a pair that is Hölder on `s`
with that exponent, with the larger of the two constants: the extended distance on a product is
the maximum of the distances of the components. -/
theorem HolderOnWith.prodMk {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {C D r : ℝ≥0} {f : X → Y} {g : X → Z} {s : Set X}
    (hf : HolderOnWith C r f s) (hg : HolderOnWith D r g s) :
    HolderOnWith (max C D) r (fun x => (f x, g x)) s := fun x hx y hy => by
  rw [Prod.edist_eq]
  exact max_le ((hf x hx y hy).trans (by gcongr; exact le_max_left C D))
    ((hg x hx y hy).trans (by gcongr; exact le_max_right C D))

/-- A sum over a finite type of functions that are Hölder on `t` with a common constant `C` is
Hölder on `t` with constant `card ι * C`. -/
theorem HolderOnWith.fintype_sum {ι X Y : Type*} [Fintype ι] [PseudoEMetricSpace X]
    [SeminormedAddCommGroup Y] {C r : ℝ≥0} {f : ι → X → Y} {t : Set X}
    (hf : ∀ i, HolderOnWith C r (f i) t) :
    HolderOnWith (Fintype.card ι * C) r (fun x => ∑ i, f i x) t := by
  simpa using HolderOnWith.sum (s := Finset.univ) fun i _ => hf i

namespace TauCeti

/-- Finitely many functions, each `r`-Hölder on `t` with its own constant, are `r`-Hölder on `t`
with one common constant. -/
theorem exists_forall_holderOnWith_of_finite {ι X Y : Type*} [Finite ι]
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {r : ℝ≥0} {f : ι → X → Y} {t : Set X}
    (hf : ∀ i, ∃ C, HolderOnWith C r (f i) t) : ∃ C, ∀ i, HolderOnWith C r (f i) t := by
  cases nonempty_fintype ι
  choose C hC using hf
  exact ⟨∑ i, C i, fun i => (hC i).mono_const
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))⟩

end TauCeti

/-- A scalar multiple `a • f` of a function that is Hölder on `s` is Hölder on `s`, with the
constant multiplied by `‖a‖₊`. Compare Mathlib's `HolderWith.smul`. -/
theorem HolderOnWith.smul {X Y 𝕜 : Type*} [PseudoEMetricSpace X] [PseudoMetricSpace Y] [Zero Y]
    [SeminormedAddGroup 𝕜] [SMul 𝕜 Y] [IsBoundedSMul 𝕜 Y] {C r : ℝ≥0} {f : X → Y}
    {s : Set X} (a : 𝕜) (hf : HolderOnWith C r f s) : HolderOnWith (C * ‖a‖₊) r (a • f) s := by
  rw [mul_comm]
  exact (TauCeti.lipschitzWith_smul_of_isBoundedSMul a).comp_holderOnWith hf

/-- The product `fun x ↦ f x • v` of a scalar function that is Hölder on `s` with a fixed vector `v`
is Hölder on `s`, with the constant multiplied by `‖v‖₊`. -/
theorem HolderOnWith.smul_const {X 𝕜 Y : Type*} [PseudoEMetricSpace X] [PseudoMetricSpace 𝕜]
    [Zero 𝕜] [SeminormedAddGroup Y] [SMul 𝕜 Y] [IsBoundedSMul 𝕜 Y] {C r : ℝ≥0} {f : X → 𝕜}
    {s : Set X} (hf : HolderOnWith C r f s) (v : Y) :
    HolderOnWith (C * ‖v‖₊) r (fun x ↦ f x • v) s := by
  simpa only [one_mul, mul_comm C, Function.comp_def, id] using
    (LipschitzWith.id.smul_const v).comp_holderOnWith hf

/-- The second differences of an `r`-Hölder function with constant `C` on a normed group are at
most `2 C ‖h‖ ^ r`. -/
theorem HolderWith.norm_add_add_sub_two_nsmul_le {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) (x h : X) :
    ‖f (x + h) + f (x - h) - 2 • f x‖ ≤ 2 * C * ‖h‖ ^ (r : ℝ) := by
  have h₁ : ‖f (x + h) - f x‖ ≤ C * ‖h‖ ^ (r : ℝ) := by
    simpa [dist_eq_norm] using hf.dist_le (x + h) x
  have h₂ : ‖f (x - h) - f x‖ ≤ C * ‖h‖ ^ (r : ℝ) := by
    simpa [dist_eq_norm] using hf.dist_le (x - h) x
  have heq : f (x + h) + f (x - h) - 2 • f x = (f (x + h) - f x) + (f (x - h) - f x) := by
    rw [two_nsmul]
    abel
  rw [heq]
  linarith [norm_add_le (f (x + h) - f x) (f (x - h) - f x)]

/-- The reciprocal of a function that is Hölder on `s` and bounded away from `0` there, by
`‖f x‖ ≥ m > 0`, is Hölder on `s` with the same exponent and constant `C / m ^ 2`. This
composes `f` with the Lipschitz bound `LipschitzOnWith.inv_of_le_norm` of inversion away from
`0`. -/
theorem HolderOnWith.inv₀ {X 𝕜 : Type*} [PseudoEMetricSpace X] [NormedDivisionRing 𝕜]
    {C r m : ℝ≥0} {f : X → 𝕜} {s : Set X} (hf : HolderOnWith C r f s) (hm : 0 < m)
    (hfm : ∀ x ∈ s, m ≤ ‖f x‖₊) : HolderOnWith (C / m ^ 2) r (fun x ↦ (f x)⁻¹) s := by
  have hinv : LipschitzOnWith (1 / m ^ 2) (fun z : 𝕜 ↦ z⁻¹) {z | m ≤ ‖z‖₊} :=
    LipschitzWith.id.lipschitzOnWith.inv_of_le_norm hm fun _ hz ↦ hz
  simpa [div_eq_mul_inv, mul_comm, Function.comp_def] using hinv.holderOnWith.comp hf hfm

/-- A pointwise limit on `s` of maps that are `r`-Hölder on `s` with a common constant `C` is
`r`-Hölder on `s` with constant `C`. -/
theorem HolderOnWith.of_tendsto {ι X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {l : Filter ι} [l.NeBot] {C r : ℝ≥0} {u : ι → X → Y} {v : X → Y} {s : Set X}
    (hu : ∀ x ∈ s, Tendsto (fun n ↦ u n x) l (𝓝 (v x)))
    (hC : ∀ᶠ n in l, HolderOnWith C r (u n) s) :
    HolderOnWith C r v s := fun x hx y hy ↦
  le_of_tendsto ((hu x hx).edist (hu y hy)) (hC.mono fun _ hn ↦ hn x hx y hy)

/-- A function that is Hölder on `s` and continuous within `s` at the points of `t ⊆ closure s`
is Hölder on `t` with the same constant and exponent: the Hölder inequality passes to the closure
of `s × s` by continuity within that product. -/
theorem HolderOnWith.of_subset_closure {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {C r : ℝ≥0} {f : X → Y} {s t : Set X} (h : HolderOnWith C r f s)
    (hts : t ⊆ closure s) (hf : ∀ x ∈ t, ContinuousWithinAt f s x) : HolderOnWith C r f t := by
  intro a ha b hb
  have hab : (a, b) ∈ closure (s ×ˢ s) := by
    rw [closure_prod_eq]
    exact ⟨hts ha, hts hb⟩
  have h1 : ContinuousWithinAt (fun q : X × X => edist (f q.1) (f q.2)) (s ×ˢ s) (a, b) :=
    ((hf a ha).comp continuousWithinAt_fst mapsTo_fst_prod).edist
      ((hf b hb).comp continuousWithinAt_snd mapsTo_snd_prod)
  have h2 : Continuous fun q : X × X => (C : ℝ≥0∞) * edist q.1 q.2 ^ (r : ℝ) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (ENNReal.continuous_rpow_const.comp continuous_edist)
  exact ContinuousWithinAt.closure_le hab h1 h2.continuousWithinAt
    fun q hq => h q.1 hq.1 q.2 hq.2

/-- A function which is Hölder continuous on `s`, with a positive exponent and values in a complete
space, converges along `s` at each point `x`, to the value at `x` of its extension `extendFrom s f`.
Off the closure of `s` there is nothing to prove, since no point of `s` is near `x`. -/
theorem HolderOnWith.tendsto_extendFrom {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hr : 0 < r) (x : X) :
    Tendsto f (𝓝[s] x) (𝓝 (extendFrom s f x)) := by
  rcases (𝓝[s] x).eq_or_neBot with hx | _
  · simp [hx]
  exact _root_.tendsto_extendFrom (CompleteSpace.complete
    ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le (hf.uniformContinuousOn hr) inf_le_right))

/-- **Hölder functions extend to the closure.** A function which is Hölder continuous on `s`, with
values in a complete pseudo-emetric space, agrees on `s` with a function which is Hölder continuous
on the closure of `s`, with the same constant and exponent. For `r = 0` the Hölder condition only
bounds the distances by `C`, so the extension need not be continuous. Compare
`HolderOnWith.extendFrom_closure`, which identifies the extension with `extendFrom s f` when `Y` is
separated and `r` is positive, and `HolderOnWith.extend_of_dense`, which extends from a dense set to
the whole space. -/
theorem HolderOnWith.exists_eqOn_holderOnWith_closure {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) :
    ∃ g : X → Y, EqOn g f s ∧ HolderOnWith C r g (closure s) := by
  classical
  rcases eq_zero_or_pos r with rfl | hr
  · -- Exponent zero: the condition says `edist ≤ C`; extend by a value of `f` off `s`.
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨f, eqOn_refl _ _, by simp⟩
    refine ⟨s.piecewise f fun _ ↦ f x₀, s.piecewise_eqOn _ _, fun x _ y _ ↦ ?_⟩
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp only [hx, hy, piecewise_eq_of_mem,
      piecewise_eq_of_notMem, not_false_eq_true]
    · exact hf x hx y hy
    · simpa using hf x hx x₀ hx₀
    · simpa using hf x₀ hx₀ y hy
    · simp
  · have heq := s.piecewise_eqOn f (extendFrom s f)
    refine ⟨s.piecewise f (extendFrom s f), heq,
      (hf.congr heq.symm).of_subset_closure subset_rfl fun x _ ↦ ?_⟩
    refine Tendsto.congr' (heq.symm.eventuallyEq_of_mem self_mem_nhdsWithin) ?_
    by_cases hxs : x ∈ s
    · simpa [hxs] using (hf.continuousOn hr x hxs).tendsto
    · simpa [hxs] using hf.tendsto_extendFrom hr x

/-- **Hölder functions extend to the closure within a complete set of values.** A function which is
Hölder continuous on `s` and maps `s` into a complete set `t` agrees on `s` with a function which is
Hölder continuous on the closure of `s`, with the same constant and exponent, and maps the closure
into `t`. For a closed ball `t` of a complete normed space, the extension keeps a bound on the norm,
also for the exponent zero, where it need not be continuous. -/
theorem HolderOnWith.exists_eqOn_holderOnWith_closure_mapsTo {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X} {t : Set Y}
    (hf : HolderOnWith C r f s) (ht : IsComplete t) (hft : MapsTo f s t) :
    ∃ g : X → Y, EqOn g f s ∧ HolderOnWith C r g (closure s) ∧ MapsTo g (closure s) t := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨f, eqOn_refl _ _, by simp, by rwa [closure_empty]⟩
  have : CompleteSpace t := ht.completeSpace_coe
  -- Extend `f`, as a map into the complete space `t`.
  set F : X → t := fun x ↦ if h : f x ∈ t then ⟨f x, h⟩ else ⟨f x₀, hft hx₀⟩
  have hF : ∀ x ∈ s, (F x : Y) = f x := fun x hx ↦ by simp [F, hft hx]
  have hFs : HolderOnWith C r F s := fun x hx y hy ↦ by
    rw [Subtype.edist_eq, hF x hx, hF y hy]
    exact hf x hx y hy
  obtain ⟨g, hgF, hg⟩ := hFs.exists_eqOn_holderOnWith_closure
  exact ⟨fun x ↦ g x, fun x hx ↦ (congrArg Subtype.val (hgF hx)).trans (hF x hx),
    isometry_subtypeVal.comp_holderOnWith hg, fun x _ ↦ (g x).property⟩

/-- The limit extension `extendFrom s f` of a function which is Hölder continuous on `s`, with a
positive exponent and values in a complete pseudo-emetric space, is Hölder continuous on the closure
of `s` with the same constant and exponent. On `s` it is inseparable from `f`, and equal to `f` when
`Y` is separated (`HolderOnWith.extendFrom_closure`). -/
theorem HolderOnWith.holderOnWith_extendFrom {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hr : 0 < r) :
    HolderOnWith C r (extendFrom s f) (closure s) := by
  obtain ⟨g, hgf, hg⟩ := hf.exists_eqOn_holderOnWith_closure
  have h (x : X) (hx : x ∈ closure s) : Inseparable (extendFrom s f x) (g x) := by
    have := mem_closure_iff_nhdsWithin_neBot.1 hx
    exact tendsto_nhds_unique_inseparable (hf.tendsto_extendFrom hr x)
      (((hg.continuousOn hr x hx).mono subset_closure).tendsto.congr'
        (hgf.eventuallyEq_of_mem self_mem_nhdsWithin))
  intro x hx y hy
  rw [(((h x hx).prod (h y hy)).map continuous_edist).eq]
  exact hg x hx y hy

/-- **Hölder functions extend to the closure.** A function which is Hölder continuous on `s`, with
a positive exponent and values in a complete space, has an extension `extendFrom s f`, the limit
of `f` along `s`, which agrees with `f` on `s` and is Hölder continuous on the closure of `s`, with
the same constant and exponent. -/
theorem HolderOnWith.extendFrom_closure {X Y : Type*} [PseudoEMetricSpace X]
    [EMetricSpace Y] [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hr : 0 < r) :
    EqOn (extendFrom s f) f s ∧ HolderOnWith C r (extendFrom s f) (closure s) :=
  ⟨extendFrom_extends (hf.continuousOn hr), hf.holderOnWith_extendFrom hr⟩

/-- **Hölder functions extend from dense sets.** If `f` is Hölder continuous with constant `C` and
exponent `r` on a dense set `s`, and the target is complete, then some function which is Hölder
continuous with constant `C` and exponent `r` on the whole space agrees with `f` on `s`. This is
`HolderOnWith.exists_eqOn_holderOnWith_closure` for a set whose closure is the whole space.
Compare `LipschitzOnWith.extend_real`, which needs no density but only applies to real values. -/
theorem HolderOnWith.extend_of_dense {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X} (hf : HolderOnWith C r f s)
    (hs : Dense s) : ∃ g : X → Y, HolderWith C r g ∧ EqOn f g s := by
  obtain ⟨g, hgf, hg⟩ := hf.exists_eqOn_holderOnWith_closure
  rw [hs.closure_eq, holderOnWith_univ] at hg
  exact ⟨g, hg, hgf.symm⟩

/-- A pointwise limit of maps that are `r`-Hölder with a common constant `C` is `r`-Hölder with
constant `C`. -/
theorem HolderWith.of_tendsto {ι X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {l : Filter ι} [l.NeBot] {C r : ℝ≥0} {u : ι → X → Y} {v : X → Y}
    (hu : ∀ x, Tendsto (fun n ↦ u n x) l (𝓝 (v x))) (hC : ∀ᶠ n in l, HolderWith C r (u n)) :
    HolderWith C r v :=
  holderOnWith_univ.mp <| HolderOnWith.of_tendsto (fun x _ ↦ hu x)
    (hC.mono fun _ hn ↦ holderOnWith_univ.mpr hn)

/-- A function bounded by `M` has oscillation at most `2 M`, which is its Hölder bound of
exponent zero. Compare Mathlib's `HolderWith.holderWith_zero_of_bounded`, which bounds the
oscillation of a Hölder function on a bounded space instead. -/
theorem holderWith_zero_of_nnnorm_le {X Y : Type*} [PseudoEMetricSpace X]
    [SeminormedAddCommGroup Y] {f : X → Y} {M : ℝ≥0} (hf : ∀ x, ‖f x‖₊ ≤ M) :
    HolderWith (2 * M) 0 f := fun x y ↦ by
  rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, eDist_nnDist, ENNReal.coe_le_coe,
    nnDist_eq_nnNorm, two_mul]
  exact (nnNorm_sub_le _ _).trans (add_le_add (hf x) (hf y))

open Metric in
/-- **Local Hölder bounds near a compact set are uniform on a thickening.** If `f` is `α`-Hölder on
a neighbourhood of each point of a compact set `K`, with a constant depending on the point, then on
some open thickening of `K` the function `f` is `α`-Hölder with one constant and has bounded
image. -/
theorem IsCompact.exists_holderOnWith_thickening_and_isBounded_image {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {α : ℝ≥0}
    {f : X → Y} (hf : ∀ x ∈ K, ∃ T ∈ 𝓝 x, ∃ L : ℝ≥0, HolderOnWith L α f T) :
    ∃ δ > 0, ∃ L : ℝ≥0, HolderOnWith L α f (thickening δ K) ∧
      Bornology.IsBounded (f '' thickening δ K) := by
  -- One constant `L` works on the balls of one radius `δ` about the points of `K`.
  obtain ⟨δ, hδ, L, hL⟩ := hK.exists_forall_eball_of_forall_exists_nhds (r := (· ≤ ·))
    (p := fun L T ↦ HolderOnWith L α f T) (fun _ _ hL _ hf ↦ hf.mono_const hL)
    (fun _ _ _ hST hf ↦ hf.mono hST) hf
  have hadd : ((δ / 2 : ℝ≥0) : ℝ≥0∞) + (δ / 2 : ℝ≥0) = δ := by rw [← ENNReal.coe_add, add_halves]
  -- Each point within `δ / 2` of a point of the thickening is in the ball about a point of `K`.
  have hball : ∀ y ∈ thickening (δ / 2 : ℝ≥0) K, ∃ x ∈ K, edist y x < (δ / 2 : ℝ≥0) := fun y hy ↦ by
    simpa only [mem_thickening_iff_exists_edist_lt, ENNReal.ofReal_coe_nnreal] using hy
  -- The values are bounded, since finitely many of these balls cover the thickening.
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (eball · (δ / 2 : ℝ≥0)) fun x _ ↦
    eball_mem_nhds x (ENNReal.coe_pos.2 (half_pos hδ))
  have hb : Bornology.IsBounded (f '' thickening (δ / 2 : ℝ≥0) K) := by
    refine ((Bornology.isBounded_biUnion_finset t (f := fun z ↦ f '' eball z δ)).2 fun z hz ↦
      (hL z (htK z hz)).isBounded_image_of_ediam_ne_top (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) ediam_eball_le)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxK, hyx⟩ := hball y hy
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcover hxK)
    exact mem_iUnion₂.2 ⟨z, hzt, y, (edist_triangle y x z).trans_lt
      ((ENNReal.add_lt_add hyx hxz).trans_eq hadd), rfl⟩
  obtain ⟨D, hD⟩ := isBounded_iff_nnDist.1 hb
  refine ⟨_, NNReal.coe_pos.2 (half_pos hδ), _, HolderOnWith.of_le_of_edist_le (K := L) (D := D)
    (fun y hy y' _ hyy' ↦ ?_) (fun y hy y' hy' _ ↦ ?_) le_rfl (half_pos hδ), hb⟩
  · obtain ⟨x, hxK, hyx⟩ := hball y hy
    have hδ2 : ((δ / 2 : ℝ≥0) : ℝ≥0∞) ≤ δ := ENNReal.coe_le_coe.2 (half_le_self hδ.le)
    refine hL x hxK y (hyx.trans_le hδ2) y' ((edist_triangle_left y' x y).trans_lt ?_)
    exact (ENNReal.add_lt_add hyy' hyx).trans_eq hadd
  · rw [eDist_nnDist, ENNReal.coe_le_coe]
    exact hD (mem_image_of_mem f hy) (mem_image_of_mem f hy')

/-- **Local Hölder bounds near a compact set are uniform on a thickening.** If `f` is `α`-Hölder on
a ball around each point of a compact set `K`, with radii and constants depending on the point, then
on some open thickening of `K` the function `f` is `α`-Hölder with one constant and is bounded in
norm. This is `IsCompact.exists_holderOnWith_thickening_and_isBounded_image` for balls and
norms. -/
theorem IsCompact.exists_holderOnWith_thickening_and_norm_le {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] {K : Set X} (hK : IsCompact K) {α : ℝ≥0} {f : X → Y}
    (hf : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L α f (Metric.ball x r)) :
    ∃ δ > 0, ∃ L M : ℝ≥0, HolderOnWith L α f (Metric.thickening δ K) ∧
      ∀ y ∈ Metric.thickening δ K, ‖f y‖ ≤ M := by
  obtain ⟨δ, hδ, L, hL, hb⟩ := hK.exists_holderOnWith_thickening_and_isBounded_image fun x hx ↦
    let ⟨r, hr, L, hL⟩ := hf x hx
    ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, L, hL⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hb
  exact ⟨δ, hδ, L, M.toNNReal, hL, fun y hy ↦
    (hM _ (mem_image_of_mem f hy)).trans (Real.le_coe_toNNReal M)⟩

/-- **Hölder bounds on the pieces of a cover of a compact set, uniformly.** Let `s` be compact and
assign to each `x ∈ s` a radius `ρ x > 0` and a weight `c x`. Then there is a constant `A` such
that every function `f` which is bounded by `B` on `s` and `α`-Hölder with constant `c x * B` on
`ball x (ρ x) ∩ s` for each `x ∈ s` is `α`-Hölder on `s` with constant `A * B`. The constant
`A` depends only on `s`, `ρ`, `c` and `α`, not on `f` or `B`, so the bound is uniform over a family
of functions with proportional local bounds, as in a priori estimates. -/
theorem IsCompact.exists_holderOnWith_of_forall_holderOnWith_ball_inter {X Y : Type*}
    [PseudoMetricSpace X] [SeminormedAddCommGroup Y] {s : Set X} (hs : IsCompact s) {α : ℝ≥0}
    {ρ : X → ℝ} (hρ : ∀ x ∈ s, 0 < ρ x) (c : X → ℝ≥0) :
    ∃ A : ℝ≥0, ∀ {f : X → Y} {B : ℝ≥0}, (∀ x ∈ s, ‖f x‖ ≤ B) →
      (∀ x ∈ s, HolderOnWith (c x * B) α f (Metric.ball x (ρ x) ∩ s)) →
      HolderOnWith (A * B) α f s := by
  -- One weight `A` works on the balls of one radius `δ`, for all functions at once.
  obtain ⟨δ, hδ, A, hA⟩ := hs.exists_forall_eball_of_forall_exists_nhds (r := (· ≤ ·))
    (p := fun A T ↦ ∀ (f : X → Y) (B : ℝ≥0),
      (∀ x ∈ s, HolderOnWith (c x * B) α f (Metric.ball x (ρ x) ∩ s)) →
        HolderOnWith (A * B) α f (T ∩ s))
    (fun _ _ hA _ h f B hf ↦ (h f B hf).mono_const (by gcongr))
    (fun _ _ _ hST h f B hf ↦ (h f B hf).mono (inter_subset_inter_left _ hST))
    fun x hx ↦ ⟨Metric.ball x (ρ x), Metric.ball_mem_nhds x (hρ x hx), c x, fun _ _ hf ↦ hf x hx⟩
  simp only [Metric.eball_coe] at hA
  refine ⟨A + 2 * δ ^ (-(α : ℝ)), fun {f B} hB hf => ?_⟩
  -- Points of `s` at distance less than `δ` lie in one of these balls, and points at larger
  -- distance are handled by the bound `‖f‖ ≤ B`.
  refine (HolderOnWith.of_dist_lt_of_dist_le (K := A * B) (D := 2 * B) hδ
    (fun x hx y hy hxy => (hA x hx f B hf).dist_le ⟨Metric.mem_ball_self (NNReal.coe_pos.2 hδ), hx⟩
      ⟨Metric.mem_ball'.2 hxy, hy⟩) fun x hx y hy _ => ?_).mono_const (le_of_eq (by ring))
  push_cast
  linarith [dist_le_norm_add_norm (f x) (f y), hB x hx, hB y hy]

open Metric in
/-- **Local Hölder bounds relative to a subset of a compact set are global.** Let `s` be a subset of
a compact set `k`, and suppose that every point of `k` has a neighbourhood `T` such that `f` is
`α`-Hölder on `T ∩ s`. Then `f` is `α`-Hölder on `s`. The points of `k` need not lie in `s`: for an
open set `s` with compact closure `k`, Hölder bounds near the frontier of `s`, holding only on the
part of a neighbourhood inside `s`, give a Hölder bound on all of `s`. Points of `k` may be at
infinite distance. -/
theorem IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoMetricSpace Y] {k s : Set X} (hk : IsCompact k) (hsk : s ⊆ k)
    {α : ℝ≥0} {f : X → Y} (hf : ∀ x ∈ k, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f (T ∩ s)) :
    ∃ K : ℝ≥0, HolderOnWith K α f s := by
  -- One constant `K` works on the balls of one radius `δ`.
  obtain ⟨δ, hδ, K, hK⟩ := hk.exists_forall_eball_of_forall_exists_nhds (r := (· ≤ ·))
    (p := fun K T ↦ HolderOnWith K α f (T ∩ s)) (fun _ _ hK _ hf ↦ hf.mono_const hK)
    (fun _ _ _ hST hf ↦ hf.mono (inter_subset_inter_left _ hST)) hf
  have hδ' : (0 : ℝ≥0∞) < δ := ENNReal.coe_pos.2 hδ
  -- The values on `s` are bounded, since finitely many of these balls cover `k`.
  obtain ⟨t, htk, hcover⟩ := hk.elim_nhds_subcover (eball · δ) fun x _ ↦ eball_mem_nhds x hδ'
  have hb : Bornology.IsBounded (f '' s) := by
    refine ((Bornology.isBounded_biUnion_finset t (f := fun z ↦ f '' (eball z δ ∩ s))).2
      fun z hz ↦ (hK z (htk z hz)).isBounded_image_of_ediam_ne_top (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
        ((ediam_mono inter_subset_left).trans ediam_eball_le))).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcover (hsk hy))
    exact mem_iUnion₂.2 ⟨z, hzt, y, ⟨hyz, hy⟩, rfl⟩
  obtain ⟨D, hD⟩ := isBounded_iff_nnDist.1 hb
  refine ⟨_, HolderOnWith.of_le_of_edist_le (K := K) (D := D) (fun x hx y hy hxy ↦
    hK x (hsk hx) x ⟨mem_eball_self hδ', hx⟩ y ⟨mem_eball'.2 hxy, hy⟩) (fun x hx y hy _ ↦ ?_)
    le_rfl hδ⟩
  rw [eDist_nnDist, ENNReal.coe_le_coe]
  exact hD (mem_image_of_mem f hx) (mem_image_of_mem f hy)

/-- **Hölder bounds on compact sets are local Hölder bounds.** Let `S` be a neighbourhood of
`z ∈ S` within `R`. If `f` is `α`-Hölder on every compact subset of `S`, then it is `α`-Hölder on
the points of `R` in a ball around `z`. The space need not be locally compact: if no ball worked,
pairs of points violating the bound with constants `n → ∞` would converge to `z`, and together with
`z` they form a compact set. -/
theorem TauCeti.exists_holderOnWith_inter_ball_of_forall_isCompact {X Y : Type*}
    [PseudoMetricSpace X] [PseudoEMetricSpace Y] {R S : Set X} {z : X} (hS : S ∈ 𝓝[R] z)
    (hz : z ∈ S) {α : ℝ≥0} {f : X → Y}
    (hf : ∀ K ⊆ S, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α f K) :
    ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α f (R ∩ Metric.ball z r) := by
  obtain ⟨ρ, hρ, hρS⟩ := Metric.mem_nhdsWithin_iff.1 hS
  by_contra! h
  have hpos (n : ℕ) : 0 < ρ / (n + 1) := by positivity
  have hle (n : ℕ) : ρ / (n + 1) ≤ ρ := div_le_self hρ.le (by simp)
  have hlim : Tendsto (fun n : ℕ ↦ ρ / (n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbad (n : ℕ) := h _ (hpos n) n
  simp only [HolderOnWith, not_forall, not_le] at hbad
  choose x hx y hy hxy using hbad
  have hcompact {u : ℕ → X} (hu : ∀ n : ℕ, u n ∈ R ∩ Metric.ball z (ρ / (n + 1))) :
      IsCompact (insert z (range u)) :=
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (Metric.mem_ball.1 (hu n).2).le) hlim)).isCompact_insert_range
  have hsub {u : ℕ → X} (hu : ∀ n : ℕ, u n ∈ R ∩ Metric.ball z (ρ / (n + 1))) :
      insert z (range u) ⊆ S := by
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact hz
    · exact hρS ⟨Metric.ball_subset_ball (hle n) (hu n).2, (hu n).1⟩
  obtain ⟨C, hC⟩ := hf _ (union_subset (hsub hx) (hsub hy)) ((hcompact hx).union (hcompact hy))
  obtain ⟨n, hn⟩ := exists_nat_ge C
  refine (hxy n).not_ge ((hC _ (.inl (.inr ⟨n, rfl⟩)) _ (.inr (.inr ⟨n, rfl⟩))).trans ?_)
  gcongr

/-- A function that is constant near each point of a compact set `K` is `α`-Hölder on `K` for every
exponent `α`, with no upper bound on `α`. Compare
`LocallyLipschitzOn.exists_holderOnWith_of_isCompact`, which needs `α ≤ 1`. -/
theorem IsCompact.exists_holderOnWith_of_eventuallyEq {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} {f : X → Y} (hK : IsCompact K)
    (hf : ∀ x ∈ K, f =ᶠ[𝓝 x] fun _ ↦ f x) (α : ℝ≥0) : ∃ C, HolderOnWith C α f K :=
  -- Near each point `x`, `f` is `0`-Hölder on the level set of `f x`.
  hK.exists_holderOnWith_of_forall_mem_nhds_inter subset_rfl fun x hx ↦
    ⟨_, hf x hx, 0, fun y hy z hz ↦ by simp [hy.1.out, hz.1.out]⟩

/-- Between distinct points `x ≠ y` of a metric space, a bound `a ≤ C * edist x y ^ r` is
equivalent to the bound `a / edist x y ^ r ≤ C` on the difference quotient. -/
theorem le_mul_edist_rpow_iff {X : Type*} [MetricSpace X] {r : ℝ≥0} {a C : ℝ≥0∞}
    {x y : X} (hxy : x ≠ y) :
    a ≤ C * edist x y ^ (r : ℝ) ↔ a / edist x y ^ (r : ℝ) ≤ C :=
  (ENNReal.div_le_iff (ENNReal.rpow_pos (edist_pos.2 hxy) (edist_ne_top x y)).ne'
    (ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg (edist_ne_top x y))).symm

/-- The Hölder seminorm is bounded by an extended constant `C` exactly when the Hölder inequality
holds with constant `C`. -/
theorem eHolderNorm_le_iff {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y] {r : ℝ≥0}
    {f : X → Y} {C : ℝ≥0∞} :
    eHolderNorm r f ≤ C ↔ ∀ x y, edist (f x) (f y) ≤ C * edist x y ^ (r : ℝ) := by
  constructor
  · intro h x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    rw [le_mul_edist_rpow_iff hxy]
    exact (le_iInf₂ fun c hc => ENNReal.div_le_of_le_mul (hc x y)).trans h
  · intro h
    rcases eq_or_ne C ∞ with rfl | hC
    · exact le_top
    lift C to ℝ≥0 using hC
    exact HolderWith.eHolderNorm_le h

/-- The Hölder inequality with the Hölder seminorm as constant. -/
theorem edist_le_eHolderNorm_mul {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y] (r : ℝ≥0)
    (f : X → Y) (x y : X) :
    edist (f x) (f y) ≤ eHolderNorm r f * edist x y ^ (r : ℝ) :=
  eHolderNorm_le_iff.1 le_rfl x y

/-- **The extended Hölder seminorm of a composition.** If `f` is `α`-Hölder and `g` is `β`-Hölder,
then the `α β`-Hölder seminorm of `f ∘ g` is at most `eHolderNorm α f * eHolderNorm β g ^ α`.

The spaces `X'`, `X` and `Z` may be pseudo-extended metric spaces: no separation is needed. -/
theorem MemHolder.eHolderNorm_comp_le {X' X Z : Type*} [PseudoEMetricSpace X']
    [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {α β : ℝ≥0} {f : X → Z} (hf : MemHolder α f)
    {g : X' → X} (hg : MemHolder β g) :
    eHolderNorm (α * β) (f ∘ g) ≤ eHolderNorm α f * eHolderNorm β g ^ (α : ℝ) := by
  -- The infimum defining `eHolderNorm` need not be attained, so bound the seminorm of `f ∘ g` by
  -- `C * D ^ α` for every pair of Hölder constants `C` of `f` and `D` of `g` (`HolderWith.comp`)
  -- and pass to the infimum.
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  have : Nonempty {D // HolderWith D β g} := ⟨⟨D, hD⟩⟩
  conv_rhs => rw [eHolderNorm, eHolderNorm, iInf_subtype', iInf_subtype',
    ENNReal.iInf_rpow_of_nonneg α.coe_nonneg]
  refine ENNReal.le_iInf_mul_iInf ⟨⟨C, hC⟩, ENNReal.coe_ne_top⟩
    ⟨⟨D, hD⟩, ENNReal.rpow_ne_top_of_nonneg α.coe_nonneg ENNReal.coe_ne_top⟩
    fun C D ↦ ?_
  rw [← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul]
  exact (C.property.comp D.property).eHolderNorm_le

/-- **The Hölder seminorm of a composition.** If `f` is `α`-Hölder and `g` is `β`-Hölder, then the
`α β`-Hölder seminorm of `f ∘ g` is at most `nnHolderNorm α f * nnHolderNorm β g ^ α`. For a
`K`-Lipschitz `g` (`β = 1`) the factor is at most `K ^ α`.

The spaces `X'`, `X` and `Z` may be pseudo-extended metric spaces: no separation is needed. -/
theorem MemHolder.nnHolderNorm_comp_le {X' X Z : Type*} [PseudoEMetricSpace X']
    [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {α β : ℝ≥0} {f : X → Z} (hf : MemHolder α f)
    {g : X' → X} (hg : MemHolder β g) :
    nnHolderNorm (α * β) (f ∘ g) ≤ nnHolderNorm α f * nnHolderNorm β g ^ (α : ℝ) := by
  have hf' : (nnHolderNorm α f : ℝ≥0∞) = eHolderNorm α f :=
    ENNReal.coe_toNNReal hf.eHolderNorm_ne_top
  have hg' : (nnHolderNorm β g : ℝ≥0∞) = eHolderNorm β g :=
    ENNReal.coe_toNNReal hg.eHolderNorm_ne_top
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, hf', hg']
  exact coe_nnHolderNorm_le_eHolderNorm.trans (hf.eHolderNorm_comp_le hg)

/-- Each difference quotient `edist (f x) (f y) / edist x y ^ r` is at most the Hölder
seminorm. -/
theorem TauCeti.edist_div_rpow_le_eHolderNorm {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (r : ℝ≥0) (f : X → Y) (x y : X) :
    edist (f x) (f y) / edist x y ^ (r : ℝ) ≤ eHolderNorm r f :=
  le_iInf₂ fun _ hC ↦ ENNReal.div_le_of_le_mul (hC x y)

/-- The Hölder seminorm is the supremum of the difference quotients
`edist (f x) (f y) / edist x y ^ r` over pairs of distinct points. -/
theorem eHolderNorm_eq_iSup {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {r : ℝ≥0}
    {f : X → Y} :
    eHolderNorm r f = ⨆ (x) (y) (_ : x ≠ y), edist (f x) (f y) / edist x y ^ (r : ℝ) := by
  refine le_antisymm
    (ENNReal.le_of_forall_nnreal_gt fun C hC ↦ HolderWith.eHolderNorm_le fun x y ↦ ?_)
    (iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun _ ↦ TauCeti.edist_div_rpow_le_eHolderNorm r f x y)
  rcases eq_or_ne x y with rfl | hxy
  · simp
  exact (ENNReal.div_le_iff_le_mul (.inr ENNReal.coe_ne_top) (.inr (zero_le.trans_lt hC).ne')).1
    ((le_iSup₂_of_le x y (le_iSup (fun _ : x ≠ y ↦ _) hxy)).trans hC.le)

/-- The Hölder seminorm is the supremum of the real difference quotients
`dist (f x) (f y) / dist x y ^ r` over pairs of distinct points. -/
theorem eHolderNorm_eq_iSup_dist {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y] {r : ℝ≥0}
    {f : X → Y} :
    eHolderNorm r f =
      ⨆ (x) (y) (_ : x ≠ y), ENNReal.ofReal (dist (f x) (f y) / dist x y ^ (r : ℝ)) := by
  rw [eHolderNorm_eq_iSup]
  refine iSup_congr fun x => iSup_congr fun y => iSup_congr fun hxy => ?_
  rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (dist_pos.2 hxy) _), edist_dist,
    edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]

/-- Scalar homogeneity of the extended Hölder seminorm on a pseudo-emetric space. Mathlib's
`eHolderNorm_smul` assumes a metric domain, a normed target and a normed ring of scalars. -/
@[simp]
theorem TauCeti.eHolderNorm_smul {X Y 𝕜 : Type*} [PseudoEMetricSpace X] [SeminormedAddGroup Y]
    [SeminormedAddGroup 𝕜] [DistribSMul 𝕜 Y] [NormSMulClass 𝕜 Y] {r : ℝ≥0} (c : 𝕜) (f : X → Y) :
    eHolderNorm r (c • f) = ‖c‖₊ * eHolderNorm r f := by
  simp only [eHolderNorm_eq_iSup, Pi.smul_apply, TauCeti.edist_smul_eq_nnNorm_mul, mul_div_assoc,
    ENNReal.mul_iSup]

/-- Scalar homogeneity of the Hölder seminorm, for every map, whether or not it is `r`-Hölder.
Mathlib's `MemHolder.nnHolderNorm_smul` assumes `MemHolder`; without it, both sides take the junk
value `0` when `‖c‖₊ ≠ 0`. -/
@[simp]
theorem nnHolderNorm_smul {X Y 𝕜 : Type*} [PseudoEMetricSpace X] [SeminormedAddGroup Y]
    [SeminormedAddGroup 𝕜] [DistribSMul 𝕜 Y] [NormSMulClass 𝕜 Y] {r : ℝ≥0} (c : 𝕜) (f : X → Y) :
    nnHolderNorm r (c • f) = ‖c‖₊ * nnHolderNorm r f := by
  rw [nnHolderNorm, nnHolderNorm, TauCeti.eHolderNorm_smul, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_coe]

/-- Postcomposition with an isometry does not change the Hölder seminorm. -/
theorem Isometry.eHolderNorm_comp {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {g : Y → Z} (hg : Isometry g) (r : ℝ≥0) (f : X → Y) :
    eHolderNorm r (g ∘ f) = eHolderNorm r f := by
  simp only [eHolderNorm, hg.holderWith_comp_iff]

namespace TauCeti

/-- `eHolderNorm r f ≤ C` for a finite constant `C` if and only if `f` is `(C, r)`-Hölder, provided
that `C ≠ 0` or that all distances in the domain are finite. The condition is needed: a map that
only separates points at infinite distance has seminorm `0` for `r > 0`, but is not Hölder with
constant `0`. -/
theorem eHolderNorm_le_coe_iff_of_ne_zero_or {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {r C : ℝ≥0} {f : X → Y} (hC : C ≠ 0 ∨ ∀ x y : X, edist x y ≠ ∞) :
    eHolderNorm r f ≤ C ↔ HolderWith C r f :=
  ⟨fun h x y ↦ (ENNReal.div_le_iff_le_mul (.inr ENNReal.coe_ne_top)
    (hC.symm.imp (fun h ↦ ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg (h x y))
      ENNReal.coe_ne_zero.2)).1 ((edist_div_rpow_le_eHolderNorm r f x y).trans h),
    HolderWith.eHolderNorm_le⟩

/-- On a pseudometric space, `eHolderNorm r f ≤ C` for a finite constant `C : ℝ≥0` if and only if
`f` is `(C, r)`-Hölder. Compare `eHolderNorm_le_iff`, which allows `C = ∞` on a metric space. -/
@[simp]
theorem eHolderNorm_le_coe_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {r C : ℝ≥0} {f : X → Y} : eHolderNorm r f ≤ C ↔ HolderWith C r f :=
  eHolderNorm_le_coe_iff_of_ne_zero_or (.inr edist_ne_top)

/-- On a pseudometric space, a Hölder map satisfies the Hölder inequality with its Hölder seminorm
as constant. Mathlib's `MemHolder.holderWith` assumes a metric domain and a separated target. -/
theorem _root_.MemHolder.holderWith_nnHolderNorm {X Y : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace Y] {r : ℝ≥0} {f : X → Y} (hf : MemHolder r f) :
    HolderWith (nnHolderNorm r f) r f :=
  eHolderNorm_le_coe_iff.1 (ENNReal.coe_toNNReal hf.eHolderNorm_ne_top).ge

/-- On a pseudometric space, `eHolderNorm 1 f` is the Lipschitz seminorm: it is at most `K` exactly
when `f` is `K`-Lipschitz. So it is the least Lipschitz constant of `f` if `f` is Lipschitz, and
`∞` otherwise. -/
theorem eHolderNorm_one_le_coe_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {K : ℝ≥0} : eHolderNorm 1 f ≤ K ↔ LipschitzWith K f :=
  eHolderNorm_le_coe_iff.trans holderWith_one

/-- On a subsingleton space every pair of points is equal, so every map is Hölder with constant `0`
and its Hölder seminorm is `0`. This extends Mathlib's `eHolderNorm_of_isEmpty` to singletons. -/
@[simp]
theorem eHolderNorm_of_subsingleton {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [Subsingleton X] (r : ℝ≥0) (f : X → Y) : eHolderNorm r f = 0 :=
  nonpos_iff_eq_zero.1 <|
    HolderWith.eHolderNorm_le fun x y ↦ by simp [Subsingleton.elim x y]

/-- On a pseudo-emetric space with at most the two points `x` and `y`, the Hölder seminorm of `f`
is the single difference quotient `edist (f x) (f y) / edist x y ^ r`; for `x = y` both sides are
`0`. For `r = 1` and `X = {0, 1}` this is the Lipschitz seminorm `edist (f 0) (f 1) / edist 0 1`. -/
theorem eHolderNorm_eq_edist_div_of_forall_eq_or_eq {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {r : ℝ≥0} {x y : X} (h : ∀ z, z = x ∨ z = y) (f : X → Y) :
    eHolderNorm r f = edist (f x) (f y) / edist x y ^ (r : ℝ) := by
  refine le_antisymm ?_ (edist_div_rpow_le_eHolderNorm r f x y)
  rw [eHolderNorm_eq_iSup]
  refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
  · exact (hab rfl).elim
  · exact le_rfl
  · rw [edist_comm (f a), edist_comm a b]
  · exact (hab rfl).elim

/-- The Hölder seminorm is lower semicontinuous for the topology of pointwise convergence: its
sublevel sets are closed. Composing with the continuous coercion, it is also lower semicontinuous
on spaces of continuous or bounded continuous maps. -/
theorem lowerSemicontinuous_eHolderNorm {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (r : ℝ≥0) : LowerSemicontinuous (eHolderNorm r : (X → Y) → ℝ≥0∞) := by
  simp_rw [funext fun f : X → Y ↦ eHolderNorm_eq_iSup (r := r) (f := f)]
  exact lowerSemicontinuous_iSup fun x ↦ lowerSemicontinuous_iSup fun y ↦
    lowerSemicontinuous_iSup fun _ ↦ (ENNReal.lowerSemicontinuous_div_const _).comp
      ((continuous_apply x).edist (continuous_apply y))

/-- The Hölder seminorm is invariant under an isometric star operation, such as complex
conjugation of scalar functions. -/
@[simp]
theorem eHolderNorm_star {X E : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup E]
    [StarAddMonoid E] [NormedStarGroup E] (r : ℝ≥0) (f : X → E) :
    eHolderNorm r (star f) = eHolderNorm r f := by
  simpa only [Function.comp_def, Pi.star_def] using star_isometry.eHolderNorm_comp r f

/-- **The Leibniz estimate.** For maps `f` and `g` into a seminormed ring with `‖f‖ ≤ A` and
`‖g‖ ≤ B` pointwise, the Hölder seminorm of the product satisfies
`eHolderNorm r (f * g) ≤ A * eHolderNorm r g + B * eHolderNorm r f`. -/
theorem eHolderNorm_mul_le {X R : Type*} [PseudoEMetricSpace X] [NonUnitalSeminormedRing R]
    {r A B : ℝ≥0} {f g : X → R} (hf : ∀ x, ‖f x‖₊ ≤ A) (hg : ∀ x, ‖g x‖₊ ≤ B) :
    eHolderNorm r (f * g) ≤ A * eHolderNorm r g + B * eHolderNorm r f := by
  rw [eHolderNorm_eq_iSup]
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun _ ↦ ?_
  have hleft : edist (f x * g x) (f x * g y) ≤ A * edist (g x) (g y) := by
    simpa only [smul_eq_mul] using (lipschitzWith_smul (f x)).weaken (hf x) (g x) (g y)
  -- Right multiplication by `g y` is the action of the opposite ring, which is bounded too.
  have hright : edist (f x * g y) (f y * g y) ≤ B * edist (f x) (f y) := by
    have h : LipschitzWith ‖g y‖₊ (MulOpposite.op (g y) • · : R → R) := by
      simpa only [MulOpposite.nnNorm_op] using lipschitzWith_smul (β := R) (MulOpposite.op (g y))
    simpa only [op_smul_eq_mul] using h.weaken (hg y) (f x) (f y)
  have hfg : edist ((f * g) x) ((f * g) y) ≤ A * edist (g x) (g y) + B * edist (f x) (f y) :=
    (edist_triangle _ (f x * g y) _).trans (add_le_add hleft hright)
  calc edist ((f * g) x) ((f * g) y) / edist x y ^ (r : ℝ)
      ≤ (A * edist (g x) (g y) + B * edist (f x) (f y)) / edist x y ^ (r : ℝ) := by gcongr
    _ = A * (edist (g x) (g y) / edist x y ^ (r : ℝ)) +
          B * (edist (f x) (f y) / edist x y ^ (r : ℝ)) := by
        rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]
    _ ≤ A * eHolderNorm r g + B * eHolderNorm r f := by
        gcongr <;> exact edist_div_rpow_le_eHolderNorm r _ x y

end TauCeti

/-- A Hölder bound on a pseudometric domain controls the real value of the extended target
distance. -/
theorem HolderOnWith.edist_toReal_le {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X} {x y : X}
    (hf : HolderOnWith C r f s) (hx : x ∈ s) (hy : y ∈ s) :
    (edist (f x) (f y)).toReal ≤ (C : ℝ) * dist x y ^ (r : ℝ) := by
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg, ← edist_dist]
  exact hf.edist_le hx hy

/-- A curve on a set `S` of times with `d(u s, u t)² ≤ ENNReal.ofReal (c * |s - t|)` is `1/2`-Hölder
continuous on `S` with constant `√(max c 0)`. For `c ≤ 0` the right-hand side is `0`, and so is the
constant. -/
theorem HolderOnWith.of_edist_sq_le {X : Type*} [PseudoEMetricSpace X] {u : ℝ → X} {S : Set ℝ}
    {c : ℝ}
    (hsq : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → edist (u s) (u t) ^ 2 ≤ ENNReal.ofReal (c * |s - t|)) :
    HolderOnWith (c.toNNReal ^ (2⁻¹ : ℝ)) (1 / 2) u S := by
  refine fun s hs t ht ↦
    ((ENNReal.le_rpow_inv_iff (y := ENNReal.ofReal (c * |s - t|)) two_pos).2 ?_).trans_eq ?_
  · rw [ENNReal.rpow_two]
    rcases le_total s t with hst | hst
    · exact hsq s hs t ht hst
    · rw [edist_comm, abs_sub_comm]
      exact hsq t ht s hs hst
  · -- the exponent `1 / 2 : ℝ≥0` is coerced to `ℝ` here and must become `2⁻¹`
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 2⁻¹ := by norm_num
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.ofNNReal_toNNReal, edist_dist,
      Real.dist_eq, hhalf, ENNReal.ofReal_mul' (abs_nonneg _),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

namespace TauCeti

/-- **Local Hölder bounds give continuity.** A map between pseudo-emetric spaces that is Hölder of
a positive exponent `r` on every compact subset of `U` is continuous on `U`. -/
theorem continuousOn_of_forall_isCompact_holderOnWith {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {U : Set X} {f : X → Y} {r : ℝ≥0} (hr : 0 < r)
    (hf : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C r f K) :
    ContinuousOn f U := by
  rw [continuousOn_iff_continuous_domRestrict,
    CompactlyCoherentSpace.isCoherentWith.continuous_iff]
  intro K hK
  obtain ⟨C, hC⟩ := hf _ (Subtype.coe_image_subset U K) (hK.image continuous_subtypeVal)
  exact (hC.continuousOn hr).comp continuous_subtypeVal.continuousOn (mapsTo_image _ K)

/-- A map with a Hölder bound `dist (f x) (f y) ≤ C * dist x y ^ α`, `α > 0`, between all points
of a set `s` is continuous on `s`. This is Mathlib's `HolderOnWith.continuousOn` for a real
constant `C` and a real exponent `α`. -/
theorem continuousOn_of_dist_le_mul_rpow {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {s : Set X} {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ α) : ContinuousOn f s := by
  refine (HolderOnWith.of_dist_le (C := C.toNNReal) (r := α.toNNReal)
    fun x hx y hy ↦ ?_).continuousOn (Real.toNNReal_pos.2 hα)
  rw [Real.coe_toNNReal _ hα.le]
  exact (hf x hx y hy).trans (by gcongr; exact Real.le_coe_toNNReal C)

/-- A function `f : ℝ → E` with a Hölder bound `‖f t - f s‖ ≤ C * |t - s| ^ α`, `α > 0`, between
all points of a set `S` is continuous on `S`: the norm form of
`TauCeti.continuousOn_of_dist_le_mul_rpow`. -/
theorem continuousOn_of_norm_sub_le_mul_rpow {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E}
    {S : Set ℝ} {α C : ℝ} (hα : 0 < α)
    (hf : ∀ s ∈ S, ∀ t ∈ S, ‖f t - f s‖ ≤ C * |t - s| ^ α) : ContinuousOn f S :=
  continuousOn_of_dist_le_mul_rpow hα fun x hx y hy ↦ by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hf y hy x hx

end TauCeti
