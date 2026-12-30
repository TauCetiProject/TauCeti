/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.ExtendFrom

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecificLimits.DyadicSum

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

For a positive exponent, the extension at a point of the closure of `s` is the limit of the
function along `s` (Mathlib's `extendFrom`), and the Hölder inequality passes from `s × s` to its
closure because both of its sides are continuous; the closure of a dense set is the whole space.
For exponent zero the Hölder condition only bounds the distances by the
constant, and the extension is the function itself on `s` and a constant off `s`, which need not
be continuous.

This is how an almost-everywhere Hölder estimate becomes a Hölder continuous representative: a set
of full measure for a measure that is positive on open sets is dense.

Sums, differences and finite sums of Hölder functions, also with natural multiplicities, are
Hölder, with the sum of the constants, so a sum over a finite type with a common constant `C` is
Hölder with constant `card ι * C`; a scalar multiple `a • f` is Hölder with the constant
multiplied by `‖a‖₊`, so dividing by `λ > 0` turns a bound `X s ≤ M λ` on the constant into
the bound `M`; the reciprocal of a Hölder function bounded away from zero is Hölder; the
second differences `f (x + h) + f (x - h) - 2 f x` of a Hölder function on a normed group are
bounded by twice its constant times `‖h‖ ^ r`; and a pointwise limit of Hölder functions with a
common constant is Hölder with that constant.
For `0 < α < 1`, a series of pieces bounded by `a 2^{-jα}` and Lipschitz with constants
`b 2^{j(1-α)}` is `α`-Hölder; this is the dyadic summation behind the Hölder regularity of
Littlewood–Paley series.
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
`eHolderNorm r f ≤ C` (for `C : ℝ≥0`) is equivalent to `HolderWith C r f`, so for `r = 1` it is
the Lipschitz seminorm, the least Lipschitz constant; on a metric space `eHolderNorm r f ≤ C` is
equivalent to the Hölder inequality for every extended constant `C : ℝ≥0∞`, so the infimum is
attained. Its truncation `nnHolderNorm r f` is homogeneous in scalar multiples of `f`, whether or
not `f` is Hölder. On any pseudo-emetric space, the seminorm is lower semicontinuous for pointwise
convergence, unchanged by postcomposition with an isometry (in particular by an isometric star),
and satisfies the Leibniz estimate `[f g]_r ≤ ‖f‖_∞ [g]_r + ‖g‖_∞ [f]_r` for products of bounded
maps into a seminormed ring.

By subadditivity of `t ↦ t ^ α`, the cusp `x ↦ ‖x‖ ^ α` is `α`-Hölder with constant `1` for
`α ≤ 1`, and so is its truncation `x ↦ min (‖x‖ ^ α) 1`.

For an `α`-Hölder `f` and a `β`-Hölder `g` between pseudo-extended metric spaces, the
`α β`-Hölder seminorm of `f ∘ g` is at most the seminorm of `f` times the `α`-th power of the
seminorm of `g`.

A family of maps between pseudo-emetric spaces that are Hölder on a relative neighbourhood of each
point of a set, with a common constant and a common positive exponent, is equicontinuous on that
set (`TauCeti.equicontinuousOn_of_forall_holderOnWith`). A map between pseudo-emetric spaces that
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
* `HolderOnWith.isBounded_image`: a function Hölder on a bounded set has bounded image.
* `HolderOnWith.of_le_of_dist_le`: a function satisfying a `β`-Hölder bound between points at
  distance less than `δ > 0`, with values within distance `D` of each other, is `γ`-Hölder for
  `γ ≤ β`, with constant `K δ^(β - γ) + D δ^(-γ)`.
* `TendstoUniformlyOn.eventually_holderOnWith`: functions `β`-Hölder with a common constant that
  tend to zero uniformly are eventually `γ`-Hölder with any given positive constant, for `γ < β`.
* `LipschitzOnWith.holderOnWith_of_norm_le`: a bounded `L`-Lipschitz function with norm bound
  `M` is Hölder of any exponent at most one with constant `L + 2 M`;
  `TauCeti.holderWith_of_norm_le_of_norm_sub_le` is the same bound for a function on a subset of
  a seminormed group, with real constants and the Lipschitz bound stated with norms.
* `TauCeti.exists_holderOnWith_of_lipschitzOnWith`: for `α < 1`, an `L`-Lipschitz function with a
  small enough bound has an arbitrarily small `α`-Hölder constant.
* `LocallyLipschitzOn.exists_holderOnWith_of_isCompact`: a function locally Lipschitz on `s` is
  Hölder of any exponent at most one on each compact subset of `s`.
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
* `HolderOnWith.tendsto_extendFrom`, `HolderOnWith.extendFrom_closure`,
  `HolderOnWith.exists_eqOn_holderOnWith_closure`: a function Hölder on `s` with a positive
  exponent and complete values converges along `s` at each point of the closure, and its limit
  extension `extendFrom s f` is Hölder on the closure of `s`.
* `holderWith_zero_of_nnnorm_le`: a function bounded by `M` is Hölder of exponent zero with
  constant `2 M`.
* `TauCeti.exists_holderWith_tsum_of_rpow_mul_le`: for `0 < α < 1`, a series `∑ⱼ fⱼ` whose terms
  satisfy `‖fⱼ‖_∞ ≤ a 2^{-jα}` and are `b 2^{j(1-α)}`-Lipschitz is `α`-Hölder with constant
  `C (a + b)`.
* `IsCompact.exists_holderOnWith_thickening_and_norm_le`: a function which is Hölder on a ball
  around each point of a compact set `K` is Hölder with one constant, and bounded, on a thickening
  of `K`.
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
* `nnHolderNorm_smul`: scalar homogeneity of Mathlib's `nnHolderNorm`, without assuming that the
  map is Hölder.
* `TauCeti.eHolderNorm_le_coe_iff`: on a pseudometric space, `eHolderNorm r f ≤ C` if and only if
  `HolderWith C r f`.
* `TauCeti.eHolderNorm_one_le_coe_iff`: on a pseudometric space, `eHolderNorm 1 f ≤ K` if and only
  if `f` is `K`-Lipschitz.
* `TauCeti.lowerSemicontinuous_eHolderNorm`: the Hölder seminorm is lower semicontinuous for
  pointwise convergence.
* `Isometry.eHolderNorm_comp`, `TauCeti.eHolderNorm_star`: postcomposition with an isometry, such
  as an isometric star, does not change the Hölder seminorm.
* `TauCeti.eHolderNorm_mul_le`: the Leibniz estimate for the Hölder seminorm of a product.
* `TauCeti.holderWith_norm_rpow`: the cusp `x ↦ ‖x‖ ^ α` is `α`-Hölder with constant `1` for
  `α ≤ 1`.
* `TauCeti.holderWith_min_norm_rpow_one`: so is the truncated cusp `x ↦ min (‖x‖ ^ α) 1`.
* `TauCeti.holderWith_min_norm_rpow_smul`: so is the truncated cusp taken along a vector of norm
  at most `1`.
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

/-- For functions `X` and `Y` into a commutative seminormed ring that are Hölder on `S` with
constants `Cx`, `Cy` and exponents `α`, `β`, the sum of the two left-point increments approximates
the product increment between `u, v ∈ S` with error at most `Cx * Cy * dist v u ^ (α + β)`. -/
theorem HolderOnWith.norm_mul_increment_sub_le {D R : Type*} [PseudoMetricSpace D]
    [NonUnitalSeminormedCommRing R] {X Y : D → R} {S : Set D} {Cx Cy α β : ℝ≥0}
    (hX : HolderOnWith Cx α X S) (hY : HolderOnWith Cy β Y S) {u v : D}
    (hu : u ∈ S) (hv : v ∈ S) :
    ‖X v * Y v - X u * Y u - (Y u * (X v - X u) + X u * (Y v - Y u))‖ ≤
      Cx * Cy * dist v u ^ ((α : ℝ) + β) := by
  have hXuv := hX.dist_le hv hu
  have hYuv := hY.dist_le hv hu
  rw [dist_eq_norm] at hXuv hYuv
  have hcross : X v * Y v - X u * Y u - (Y u * (X v - X u) + X u * (Y v - Y u)) =
      (X v - X u) * (Y v - Y u) := by
    rw [mul_comm (Y u)]
    noncomm_ring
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

/-- A function Hölder on a bounded set has bounded image. Compare
`LipschitzWith.isBounded_image`. -/
theorem HolderOnWith.isBounded_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X} (hf : HolderOnWith C r f s)
    (hs : Bornology.IsBounded s) : Bornology.IsBounded (f '' s) := by
  rw [Metric.isBounded_iff_ediam_ne_top] at hs ⊢
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg hs)) hf.ediam_image_le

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

/-- A function that satisfies the Hölder bound with constant `K` and exponent `r` between points of
`s` at distance less than `δ > 0`, and whose values on `s` lie within distance `D` of each other,
is Hölder on `s` with constant `K + D δ^(-r)`. This passes from Hölder bounds on the pieces of a
cover of `s` to a Hölder bound on `s`, with `δ` a Lebesgue number of the cover
(`lebesgue_number_lemma_of_metric`). -/
theorem HolderOnWith.of_dist_lt_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K D δ r : ℝ≥0} {f : X → Y} {s : Set X} (hδ : 0 < δ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (r : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ D) :
    HolderOnWith (K + D * δ ^ (-(r : ℝ))) r f s := by
  have hδ' : (0 : ℝ) < δ := hδ
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hK : 0 ≤ (K : ℝ) * dist x y ^ (r : ℝ) := by positivity
  have hD' : 0 ≤ (D : ℝ) * (δ : ℝ) ^ (-(r : ℝ)) * dist x y ^ (r : ℝ) := by positivity
  push_cast
  rw [add_mul]
  rcases lt_or_ge (dist x y) δ with h | h
  · exact (hf x hx y hy h).trans (le_add_of_nonneg_right hD')
  · calc dist (f x) (f y) ≤ D := hD x hx y hy
      _ = D * (δ : ℝ) ^ (-(r : ℝ)) * (δ : ℝ) ^ (r : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hδ', neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ D * (δ : ℝ) ^ (-(r : ℝ)) * dist x y ^ (r : ℝ) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left hK

/-- A function that satisfies the `β`-Hölder bound with constant `K` between points of `s` at
distance less than `δ > 0`, and whose values on `s` lie within distance `D` of each other, is
`γ`-Hölder on `s` for every `γ ≤ β`, with constant `K δ^(β - γ) + D δ^(-γ)`: the `β`-Hölder bound
is used at distances less than `δ` and the bound `D` at larger distances. A small scale makes the
coefficient of `K` small at the price of a large coefficient of `D`. For `β = 1` the hypothesis is
a Lipschitz bound between nearby points, as given by a derivative bound on balls of radius `δ`.
Compare Mathlib's `HolderOnWith.of_le`, which bounds the domain instead of the values. -/
theorem HolderOnWith.of_le_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K D δ β γ : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ D) (hγβ : γ ≤ β) (hδ : 0 < δ) :
    HolderOnWith (K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) γ f s := by
  have hγβ' : (γ : ℝ) ≤ β := hγβ
  refine HolderOnWith.of_dist_lt_of_dist_le hδ (fun x hx y hy h => ?_) hD
  push_cast
  calc dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ) := hf x hx y hy h
    _ = K * dist x y ^ ((β : ℝ) - γ) * dist x y ^ (γ : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add_of_nonneg dist_nonneg (sub_nonneg.2 hγβ') γ.coe_nonneg,
        sub_add_cancel]
    _ ≤ K * (δ : ℝ) ^ ((β : ℝ) - γ) * dist x y ^ (γ : ℝ) := by gcongr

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
`δ > 0`. Compare `HolderOnWith.of_le_of_dist_le`, which uses `dist` on a pseudometric domain. -/
theorem HolderOnWith.of_le_of_norm_le {X Y : Type*} [PseudoEMetricSpace X]
    [SeminormedAddGroup Y] {K D δ β γ : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith K β f s) (hD : ∀ x ∈ s, ‖f x‖ ≤ D) (hγβ : γ ≤ β) (hδ : 0 < δ) :
    HolderOnWith (K * δ ^ ((β : ℝ) - γ) + 2 * D * δ ^ (-(γ : ℝ))) γ f s := by
  have hγβ' : (γ : ℝ) ≤ β := hγβ
  intro x hx y hy
  rw [ENNReal.coe_add, add_mul]
  rcases lt_or_ge (edist x y) δ with h | h
  · refine le_trans ?_ le_self_add
    calc edist (f x) (f y)
        ≤ K * edist x y ^ (β : ℝ) := hf x hx y hy
      _ = K * edist x y ^ ((β : ℝ) - γ) * edist x y ^ (γ : ℝ) := by
          rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hγβ') γ.coe_nonneg,
            sub_add_cancel]
      _ ≤ ↑(K * δ ^ ((β : ℝ) - γ)) * edist x y ^ (γ : ℝ) := by
          rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hγβ')]
          gcongr
  · refine le_trans ?_ le_add_self
    have hfg : edist (f x) (f y) ≤ ((2 * D : ℝ≥0) : ℝ≥0∞) := by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal <| (dist_le_norm_add_norm _ _).trans (by
        push_cast; linarith [hD x hx, hD y hy])
    calc edist (f x) (f y)
        ≤ ((2 * D : ℝ≥0) : ℝ≥0∞) := hfg
      _ = ↑(2 * D * δ ^ (-(γ : ℝ))) * (δ : ℝ≥0∞) ^ (γ : ℝ) := by
          rw [← ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg, ← ENNReal.coe_mul, mul_assoc,
            ← NNReal.rpow_add hδ.ne', neg_add_cancel, NNReal.rpow_zero, mul_one]
      _ ≤ ↑(2 * D * δ ^ (-(γ : ℝ))) * edist x y ^ (γ : ℝ) := by gcongr

/-- A `β`-Hölder function with constant `K` bounded in norm by `D` is `γ`-Hölder for every
`γ ≤ β`, with constant `K δ^(β - γ) + 2 D δ^(-γ)` for every scale `δ > 0`. -/
theorem HolderWith.of_le_of_norm_le {X Y : Type*} [PseudoEMetricSpace X]
    [SeminormedAddGroup Y] {K D δ β γ : ℝ≥0} {f : X → Y} (hf : HolderWith K β f)
    (hD : ∀ x, ‖f x‖ ≤ D) (hγβ : γ ≤ β) (hδ : 0 < δ) :
    HolderWith (K * δ ^ ((β : ℝ) - γ) + 2 * D * δ ^ (-(γ : ℝ))) γ f :=
  holderOnWith_univ.1 ((hf.holderOnWith univ).of_le_of_norm_le (fun x _ => hD x) hγβ hδ)

/-- **Convergence in every lower Hölder exponent.** If the functions `u i` are eventually
`β`-Hölder on `s` with a common constant `K` and tend to zero uniformly on `s`, then for `γ < β`
their `γ`-Hölder constants on `s` tend to zero: for every `ε > 0`, eventually `u i` is `γ`-Hölder
on `s` with constant `ε`. For `γ = β` this fails: on `ℝ`, with `0 < β ≤ 1` and
`v x = min (|x| ^ β) 1`, the differences `x ↦ v (x + t) - v x` tend to zero uniformly as `t → 0`
and are `β`-Hölder with a common constant, but comparing the points `-t` and `0` shows that their
`β`-Hölder constants are at least `2` for small `t > 0`. -/
theorem TendstoUniformlyOn.eventually_holderOnWith {ι X Y : Type*} [PseudoEMetricSpace X]
    [SeminormedAddGroup Y] {l : Filter ι} {u : ι → X → Y} {s : Set X} {K β γ ε : ℝ≥0}
    (hu : TendstoUniformlyOn u 0 l s) (hK : ∀ᶠ i in l, HolderOnWith K β (u i) s) (hγβ : γ < β)
    (hε : 0 < ε) : ∀ᶠ i in l, HolderOnWith ε γ (u i) s := by
  have hβγ : (0 : ℝ) < (β : ℝ) - γ := sub_pos.2 hγβ
  -- A scale `δ > 0` at which the `β`-Hölder bound contributes less than `ε / 2`.
  have hδ : Tendsto (fun δ : ℝ≥0 ↦ K * δ ^ ((β : ℝ) - γ)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((NNReal.continuous_rpow_const hβγ.le).const_mul K).tendsto 0
    rw [NNReal.zero_rpow hβγ.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδε, hδ0⟩ := ((hδ.eventually (gt_mem_nhds (half_pos hε))).and
    self_mem_nhdsWithin).exists
  -- A bound `D` on the values at which the supremum contributes exactly `ε / 2`.
  set D : ℝ≥0 := ε / 4 * δ ^ (γ : ℝ)
  have hD : 0 < D := mul_pos (by positivity) (NNReal.rpow_pos hδ0)
  have hDε : 2 * D * δ ^ (-(γ : ℝ)) = ε / 2 := by
    rw [NNReal.rpow_neg, mul_assoc, mul_assoc, mul_inv_cancel₀ (NNReal.rpow_pos hδ0).ne', mul_one]
    ring
  filter_upwards [hK, Metric.tendstoUniformlyOn_iff.1 hu D hD] with i hKi hDi
  refine (hKi.of_le_of_norm_le (D := D) (fun x hx ↦ ?_) hγβ.le hδ0).mono_const ?_
  · simpa using (hDi x hx).le
  · rw [hDε]
    exact (add_le_add hδε.le le_rfl).trans (add_halves ε).le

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
    [SeminormedAddGroup Y] {C r : ℝ≥0} {f : X → Y} {s : Set X} {K : ℝ}
    (hf : HolderOnWith C r f (closure s)) (hs : Bornology.IsBounded s)
    (hne : (frontier s).Nonempty) (hK : ∀ z ∈ frontier s, ‖f z‖ ≤ K) {x : X}
    (hx : x ∈ closure s) : ‖f x‖ ≤ K + C * Metric.diam s ^ (r : ℝ) := by
  obtain ⟨z, hz⟩ := hne
  have hzc := frontier_subset_closure hz
  have hxz : dist x z ^ (r : ℝ) ≤ Metric.diam s ^ (r : ℝ) :=
    Real.rpow_le_rpow dist_nonneg ((Metric.dist_le_diam_of_mem hs.closure hx hzc).trans_eq
      (Metric.diam_closure s)) r.coe_nonneg
  have hfxz := hf.dist_le hx hzc
  have htri : ‖f x‖ ≤ dist (f x) (f z) + ‖f z‖ := by
    simpa only [dist_zero_right] using dist_triangle (f x) (f z) 0
  nlinarith [htri, hK z hz, C.coe_nonneg]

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
    [PseudoEMetricSpace X] [SeminormedAddGroup F]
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
    [SeminormedAddGroup Y] {α : ℝ≥0} (hα1 : α < 1) (L : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃g : X → Y⦄ ⦃s : Set X⦄, LipschitzOnWith L g s →
      (∀ x ∈ s, ‖g x‖ ≤ δ) → HolderOnWith ε α g s := by
  obtain ⟨r, hr, hr0⟩ := ((eventually_mul_rpow_lt_nhdsGT_zero (sub_pos.2 (by exact_mod_cast hα1)) L
    (half_pos (NNReal.coe_pos.2 hε))).and self_mem_nhdsWithin).exists
  lift r to ℝ≥0 using (mem_Ioi.1 hr0).le
  replace hr : L * r ^ (1 - α : ℝ) < ε / 2 := by exact_mod_cast hr
  have hr0 : 0 < r := by exact_mod_cast mem_Ioi.1 hr0
  refine ⟨ε / 4 * r ^ (α : ℝ), by positivity, fun g s hg hb ↦ ?_⟩
  refine (hg.holderOnWith.of_le_of_norm_le hb hα1.le hr0).mono_const ?_
  have h2 : 2 * (ε / 4 * r ^ (α : ℝ)) * r ^ (-(α : ℝ)) = ε / 2 := by
    rw [mul_assoc, mul_assoc, ← NNReal.rpow_add hr0.ne', add_neg_cancel, NNReal.rpow_zero]
    ring
  rw [h2]
  calc _ ≤ ε / 2 + ε / 2 := by gcongr; exact_mod_cast hr.le
    _ = ε := add_halves ε

end TauCeti

/-- A function locally Lipschitz on `s` is `α`-Hölder on each compact subset of `s`, for every
`α ≤ 1`. -/
theorem LocallyLipschitzOn.exists_holderOnWith_of_isCompact {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {s K : Set X} {f : X → Y} {α : ℝ≥0}
    (hf : LocallyLipschitzOn s f) (hα : α ≤ 1) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ C, HolderOnWith C α f K := by
  obtain ⟨L, hL⟩ := (hf.mono hKs).exists_lipschitzOnWith_of_compact hK
  exact HolderOnWith.exists_holderOnWith_of_le ⟨L, hL.holderOnWith⟩ hα hK.isBounded

/-- If `g` is `r`-Hölder with constant `C` on `t` and rescaling by `a` maps `s` into `t`, then
`z ↦ g (a • z)` is `r`-Hölder on `s` with constant `C ‖a‖ ^ r`. -/
theorem HolderOnWith.comp_const_smul {𝕜 E X : Type*} [SeminormedAddGroup 𝕜] [SeminormedAddGroup E]
    [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] [PseudoEMetricSpace X] {g : E → X} {C r : ℝ≥0}
    {s t : Set E} (hg : HolderOnWith C r g t) (a : 𝕜) (hst : MapsTo (a • ·) s t) :
    HolderOnWith (C * ‖a‖₊ ^ (r : ℝ)) r (fun z ↦ g (a • z)) s := by
  have h := hg.comp ((lipschitzWith_smul a).holderWith.holderOnWith s) hst
  rw [mul_one] at h
  exact h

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
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_smul]
    exact HolderWith.const
  | succ n ih =>
    simp only [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact holderOnWith_univ.1 ((ih.holderOnWith univ).add (hf.holderOnWith univ))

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
theorem HolderOnWith.smul {X Y 𝕜 : Type*} [PseudoEMetricSpace X] [SeminormedAddGroup Y]
    [SeminormedAddGroup 𝕜] [SMulZeroClass 𝕜 Y] [IsBoundedSMul 𝕜 Y] {C r : ℝ≥0} {f : X → Y}
    {s : Set X} (a : 𝕜) (hf : HolderOnWith C r f s) : HolderOnWith (C * ‖a‖₊) r (a • f) s :=
  fun x hx y hy => (edist_smul_le a (f x) (f y)).trans <| by
    rw [ENNReal.coe_mul, ENNReal.smul_def, smul_eq_mul, mul_comm (C : ℝ≥0∞), mul_assoc]
    gcongr
    exact hf x hx y hy

/-- Dividing a function by `λ > 0` multiplies its constant `X` by `‖λ⁻¹‖₊` (`HolderOnWith.smul`),
so a bound `X s ≤ M λ` on a quantity `X s` becomes the bound `M` for the new constant. -/
theorem TauCeti.coe_mul_nnnorm_inv_mul_le_of_le_mul {X : ℝ≥0} {s M lam : ℝ} (hlam : 0 < lam)
    (h : X * s ≤ M * lam) : ((X * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) * s ≤ M := by
  simpa [abs_of_pos hlam, mul_right_comm _ lam⁻¹, mul_inv_le_iff₀ hlam] using h

/-- The `ℝ≥0` form of `TauCeti.coe_mul_nnnorm_inv_mul_le_of_le_mul`: a bound `X ≤ M λ` gives
`X ‖λ⁻¹‖₊ ≤ M`, with no sign assumption on `λ`. -/
theorem TauCeti.mul_nnnorm_inv_le_of_le_mul {X M : ℝ≥0} {lam : ℝ}
    (h : (X : ℝ) ≤ M * lam) : X * ‖lam⁻¹‖₊ ≤ M := by
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hX : X = 0 := NNReal.coe_eq_zero.1 <|
      le_antisymm (h.trans (mul_nonpos_of_nonneg_of_nonpos M.coe_nonneg hneg.le)) X.coe_nonneg
    simp [hX]
  · simp
  · rw [← NNReal.coe_le_coe]
    simpa using coe_mul_nnnorm_inv_mul_le_of_le_mul (s := 1) hpos (by simpa using h)

/-- For `λ ≥ 0`, the constant `X ‖λ⁻¹‖₊` produced by dividing by `λ` (`HolderOnWith.smul`) is
`X / λ` as a real number. -/
theorem TauCeti.coe_mul_nnnorm_inv_eq_div {lam : ℝ} (hlam : 0 ≤ lam) (X : ℝ≥0) :
    ((X * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) = X / lam := by
  simp [abs_of_nonneg hlam, div_eq_mul_inv]

/-- The product `fun x ↦ f x • v` of a scalar function that is Hölder on `s` with a fixed vector `v`
is Hölder on `s`, with the constant multiplied by `‖v‖₊`. -/
theorem HolderOnWith.smul_const {X 𝕜 Y : Type*} [PseudoEMetricSpace X] [PseudoMetricSpace 𝕜]
    [Zero 𝕜] [SeminormedAddGroup Y] [SMul 𝕜 Y] [IsBoundedSMul 𝕜 Y] {C r : ℝ≥0} {f : X → 𝕜}
    {s : Set X} (hf : HolderOnWith C r f s) (v : Y) :
    HolderOnWith (C * ‖v‖₊) r (fun x ↦ f x • v) s := fun x hx y hy => by
  have h : edist (f x • v) (f y • v) ≤ edist (f x) (f y) * ‖v‖₊ := by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul dist_nonneg]
    exact ENNReal.ofReal_le_ofReal <| (dist_pair_smul (f x) (f y) v).trans_eq (by
      rw [dist_zero_right, coe_nnNorm])
  calc edist (f x • v) (f y • v)
      ≤ edist (f x) (f y) * ‖v‖₊ := h
    _ ≤ (C * edist x y ^ (r : ℝ)) * ‖v‖₊ := by gcongr; exact hf x hx y hy
    _ = ↑(C * ‖v‖₊) * edist x y ^ (r : ℝ) := by rw [ENNReal.coe_mul]; ring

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
`‖f x‖ ≥ m > 0`, is Hölder on `s` with the same exponent and constant `C / m ^ 2`. -/
theorem HolderOnWith.inv₀ {X 𝕜 : Type*} [PseudoEMetricSpace X] [NormedDivisionRing 𝕜]
    {C r m : ℝ≥0} {f : X → 𝕜} {s : Set X} (hf : HolderOnWith C r f s) (hm : 0 < m)
    (hfm : ∀ x ∈ s, m ≤ ‖f x‖₊) : HolderOnWith (C / m ^ 2) r (fun x ↦ (f x)⁻¹) s := by
  intro x hx y hy
  have hx0 : f x ≠ 0 := nnNorm_pos.1 (hm.trans_le (hfm x hx))
  have hy0 : f y ≠ 0 := nnNorm_pos.1 (hm.trans_le (hfm y hy))
  have hed : edist (f x)⁻¹ (f y)⁻¹ ≤ ((m ^ 2 : ℝ≥0) : ℝ≥0∞)⁻¹ * edist (f x) (f y) := by
    rw [eDist_nnDist, eDist_nnDist, nnDist_eq_nnNorm, nnDist_eq_nnNorm,
      ← ENNReal.coe_inv (pow_ne_zero 2 hm.ne'), ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      inv_sub_inv' hx0 hy0, nnNorm_mul, nnNorm_mul, nnNorm_inv, nnNorm_inv, sq, mul_inv,
      mul_right_comm ‖f x‖₊⁻¹]
    gcongr
    · exact hfm x hx
    · exact hfm y hy
    · rw [← nnNorm_neg, neg_sub]
  calc edist (f x)⁻¹ (f y)⁻¹
      ≤ ((m ^ 2 : ℝ≥0) : ℝ≥0∞)⁻¹ * (C * edist x y ^ (r : ℝ)) :=
        hed.trans (by gcongr; exact hf x hx y hy)
    _ = ((C / m ^ 2 : ℝ≥0) : ℝ≥0∞) * edist x y ^ (r : ℝ) := by
        rw [ENNReal.coe_div (pow_ne_zero 2 hm.ne'), div_eq_mul_inv]
        ring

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
space, converges along `s` at each point `x` of the closure of `s`, to the value at `x` of its
extension `extendFrom s f`. -/
theorem HolderOnWith.tendsto_extendFrom {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hr : 0 < r) {x : X} (hx : x ∈ closure s) :
    Tendsto f (𝓝[s] x) (𝓝 (extendFrom s f x)) := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact _root_.tendsto_extendFrom (CompleteSpace.complete
    ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le (hf.uniformContinuousOn hr) inf_le_right))

/-- **Hölder functions extend to the closure.** A function which is Hölder continuous on `s`, with
a positive exponent and values in a complete space, has an extension `extendFrom s f`, the limit
of `f` along `s`, which agrees with `f` on `s` and is Hölder continuous on the closure of `s`, with
the same constant and exponent. -/
theorem HolderOnWith.extendFrom_closure {X Y : Type*} [PseudoEMetricSpace X]
    [EMetricSpace Y] [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hr : 0 < r) :
    EqOn (extendFrom s f) f s ∧ HolderOnWith C r (extendFrom s f) (closure s) := by
  have heq : EqOn (extendFrom s f) f s := extendFrom_extends (hf.continuousOn hr)
  exact ⟨heq, (hf.congr heq.symm).of_subset_closure subset_rfl fun x hx ↦
    (hf.tendsto_extendFrom hr hx).congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ (heq hy).symm)⟩

/-- **Hölder functions extend to the closure.** A function which is Hölder continuous on `s`, with
a positive exponent and values in a complete pseudo-emetric space, agrees on `s` with a function
which is Hölder continuous on the closure of `s`, with the same constant and exponent. Compare
`HolderOnWith.extendFrom_closure`, which identifies the extension with `extendFrom s f` when `Y` is
separated, and `HolderOnWith.extend_of_dense`, which extends from a dense set to the whole
space. -/
theorem HolderOnWith.exists_eqOn_holderOnWith_closure {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hr : 0 < r) :
    ∃ g : X → Y, EqOn g f s ∧ HolderOnWith C r g (closure s) := by
  classical
  refine ⟨fun x ↦ if x ∈ s then f x else extendFrom s f x, fun x hx ↦ ite_eq_left hx, ?_⟩
  have heq : EqOn f (fun x ↦ if x ∈ s then f x else extendFrom s f x) s := fun x hx ↦
    (ite_eq_left hx).symm
  refine (hf.congr heq).of_subset_closure subset_rfl fun x hx ↦ ?_
  have ht : Tendsto f (𝓝[s] x) (𝓝 (if x ∈ s then f x else extendFrom s f x)) := by
    by_cases hxs : x ∈ s
    · simpa [hxs] using (hf.continuousOn hr x hxs).tendsto
    · simpa [hxs] using hf.tendsto_extendFrom hr hx
  exact ht.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ heq hy)

/-- **Hölder functions extend from dense sets.** If `f` is Hölder continuous with constant `C` and
exponent `r` on a dense set `s`, and the target is complete, then some function which is Hölder
continuous with constant `C` and exponent `r` on the whole space agrees with `f` on `s`. For
`r = 0` the Hölder condition only bounds the distances by `C`, so the extension need not be
continuous.
Compare `LipschitzOnWith.extend_real`, which needs no density but only applies to real values. -/
theorem HolderOnWith.extend_of_dense {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X} (hf : HolderOnWith C r f s)
    (hs : Dense s) : ∃ g : X → Y, HolderWith C r g ∧ EqOn f g s := by
  classical
  rcases eq_or_ne r 0 with rfl | hr
  · -- Exponent zero: the condition says `edist ≤ C`; extend by a constant off `s`.
    have key : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ C := fun x hx y hy => by
      simpa using hf x hx y hy
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · have hX : IsEmpty X := ⟨fun x => by simpa using hs.nonempty_iff.2 ⟨x⟩⟩
      exact ⟨f, fun x => (hX.false x).elim, by simp⟩
    · refine ⟨fun x => if x ∈ s then f x else f x₀, fun x y => ?_, fun x hx => by simp [hx]⟩
      have h0 : edist x y ^ (((0 : ℝ≥0) : ℝ)) = 1 := by simp
      rw [h0, mul_one]
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp only [hx, hy, ite_true, ite_false]
      · exact key _ hx _ hy
      · exact key _ hx _ hx₀
      · exact key _ hx₀ _ hy
      · simp
  obtain ⟨g, hgf, hg⟩ := hf.exists_eqOn_holderOnWith_closure (pos_iff_ne_zero.2 hr)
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
    [SeminormedAddGroup Y] {f : X → Y} {M : ℝ≥0} (hf : ∀ x, ‖f x‖₊ ≤ M) :
    HolderWith (2 * M) 0 f := fun x y ↦ by
  rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, eDist_nnDist, ENNReal.coe_le_coe, two_mul]
  have htri : nnDist (f x) (f y) ≤ ‖f x‖₊ + ‖f y‖₊ := by
    simpa only [nnDist_zero_right, nnDist_zero_left] using nnDist_triangle (f x) 0 (f y)
  exact htri.trans (add_le_add (hf x) (hf y))

/-- **Local Hölder bounds near a compact set are uniform on a thickening.** If `f` is `α`-Hölder on
a ball around each point of a compact set `K`, with radii and constants depending on the point, then
on some open thickening of `K` the function `f` is `α`-Hölder with one constant and is bounded. -/
theorem IsCompact.exists_holderOnWith_thickening_and_norm_le {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddGroup Y] {K : Set X} (hK : IsCompact K) {α : ℝ≥0} {f : X → Y}
    (hf : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L α f (Metric.ball x r)) :
    ∃ δ > 0, ∃ L M : ℝ≥0, HolderOnWith L α f (Metric.thickening δ K) ∧
      ∀ y ∈ Metric.thickening δ K, ‖f y‖ ≤ M := by
  choose! r hr L hL using hf
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (r x)) fun x hx =>
    Metric.ball_mem_nhds x (hr x hx)
  -- A Lebesgue number `δ₀` of the finite cover by the balls `B(z, r z)`, `z ∈ t`.
  obtain ⟨δ₀, hδ₀, hδ₀K⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun z : t => Metric.ball (z : X) (r z)) (fun _ => Metric.isOpen_ball) fun y hy => by
      obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcover hy)
      exact mem_iUnion.2 ⟨⟨z, hzt⟩, hyz⟩
  -- Two points of the `δ₀ / 2`-thickening at distance less than `δ₀ / 2` lie in one ball `B(x, δ₀)`
  -- about a point `x ∈ K`, hence in one ball `B(z, r z)` of the cover.
  have hball : ∀ y ∈ Metric.thickening (δ₀ / 2) K, ∀ y', dist y y' < δ₀ / 2 →
      ∃ z ∈ t, y ∈ Metric.ball z (r z) ∧ y' ∈ Metric.ball z (r z) := by
    intro y hy y' hyy'
    obtain ⟨x, hxK, hyx⟩ := Metric.mem_thickening_iff.1 hy
    obtain ⟨⟨z, hzt⟩, hz⟩ := hδ₀K x hxK
    refine ⟨z, hzt, hz (Metric.mem_ball.2 (by linarith)), hz (Metric.mem_ball.2 ?_)⟩
    linarith [dist_triangle y' y x, dist_comm y y']
  set M : ℝ≥0 := ∑ z ∈ t, (‖f z‖₊ + L z * (r z).toNNReal ^ (α : ℝ))
  have hM : ∀ y ∈ Metric.thickening (δ₀ / 2) K, ‖f y‖ ≤ M := by
    intro y hy
    obtain ⟨z, hzt, hyz, -⟩ := hball y hy y (by rw [dist_self]; positivity)
    calc ‖f y‖ ≤ ‖f z‖ + dist (f y) (f z) := by
          have htri : ‖f y‖ ≤ dist (f y) (f z) + ‖f z‖ := by
            simpa only [dist_zero_right] using dist_triangle (f y) (f z) 0
          linarith
      _ ≤ ‖f z‖ + L z * (r z) ^ (α : ℝ) := by
          gcongr
          exact (hL z (htK z hzt)).dist_le_mul_rpow_of_mem_ball hyz
      _ = ((‖f z‖₊ + L z * (r z).toNNReal ^ (α : ℝ) : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow,
            Real.coe_toNNReal _ (hr z (htK z hzt)).le, coe_nnNorm]
      _ ≤ M := by
          exact_mod_cast Finset.single_le_sum
            (f := fun z => ‖f z‖₊ + L z * (r z).toNNReal ^ (α : ℝ)) (fun _ _ => zero_le) hzt
  set δ : ℝ≥0 := ⟨δ₀ / 2, by positivity⟩
  have hδ : 0 < δ := by rw [← NNReal.coe_pos]; exact half_pos hδ₀
  refine ⟨δ₀ / 2, half_pos hδ₀, ∑ z ∈ t, L z + 2 * M * δ ^ (-(α : ℝ)), M, ?_, hM⟩
  refine HolderOnWith.of_dist_lt_of_dist_le hδ (fun y hy y' _ hyy' => ?_) fun y hy y' hy' => ?_
  · obtain ⟨z, hzt, hyz, hy'z⟩ := hball y hy y' hyy'
    refine ((hL z (htK z hzt)).dist_le hyz hy'z).trans ?_
    gcongr
    exact_mod_cast Finset.single_le_sum (fun _ _ => zero_le) hzt
  · push_cast
    linarith [dist_le_norm_add_norm (f y) (f y'), hM y hy, hM y' hy']

/-- **Hölder bounds on the pieces of a cover of a compact set, uniformly.** Let `s` be compact and
assign to each `x ∈ s` a radius `ρ x > 0` and a weight `c x`. Then there is a constant `A` such
that every function `f` which is bounded by `B` on `s` and `α`-Hölder with constant `c x * B` on
`ball x (ρ x) ∩ s` for each `x ∈ s` is `α`-Hölder on `s` with constant `A * B`. The constant
`A` depends only on `s`, `ρ`, `c` and `α`, not on `f` or `B`, so the bound is uniform over a family
of functions with proportional local bounds, as in a priori estimates. -/
theorem IsCompact.exists_holderOnWith_of_forall_holderOnWith_ball_inter {X Y : Type*}
    [PseudoMetricSpace X] [SeminormedAddGroup Y] {s : Set X} (hs : IsCompact s) {α : ℝ≥0}
    {ρ : X → ℝ} (hρ : ∀ x ∈ s, 0 < ρ x) (c : X → ℝ≥0) :
    ∃ A : ℝ≥0, ∀ {f : X → Y} {B : ℝ≥0}, (∀ x ∈ s, ‖f x‖ ≤ B) →
      (∀ x ∈ s, HolderOnWith (c x * B) α f (Metric.ball x (ρ x) ∩ s)) →
      HolderOnWith (A * B) α f s := by
  obtain ⟨t, hts, hcover⟩ := hs.elim_nhds_subcover (fun x => Metric.ball x (ρ x)) fun x hx =>
    Metric.ball_mem_nhds x (hρ x hx)
  -- A Lebesgue number `δ` of the finite cover by the balls `B(z, ρ z)`, `z ∈ t`.
  obtain ⟨δ, hδ, hδs⟩ := lebesgue_number_lemma_of_metric hs
    (c := fun z : t => Metric.ball (z : X) (ρ z)) (fun _ => Metric.isOpen_ball) fun y hy => by
      obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcover hy)
      exact mem_iUnion.2 ⟨⟨z, hzt⟩, hyz⟩
  set δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  refine ⟨∑ z ∈ t, c z + 2 * δ' ^ (-(α : ℝ)), fun {f B} hB hf => ?_⟩
  -- Points of `s` at distance less than `δ` lie in one ball of the cover, and points at larger
  -- distance are handled by the bound `‖f‖ ≤ B`.
  refine (HolderOnWith.of_dist_lt_of_dist_le (K := (∑ z ∈ t, c z) * B) (D := 2 * B) (δ := δ')
    (by exact_mod_cast hδ) (fun x hx y hy hxy => ?_) fun x hx y hy => ?_).mono_const
    (le_of_eq (by ring))
  · obtain ⟨⟨z, hzt⟩, hz⟩ := hδs x hx
    have hyz := hz (Metric.mem_ball.2 (by rw [dist_comm]; exact hxy))
    refine ((hf z (hts z hzt)).dist_le ⟨hz (Metric.mem_ball_self hδ), hx⟩ ⟨hyz, hy⟩).trans ?_
    gcongr
    exact_mod_cast Finset.single_le_sum (fun _ _ => zero_le) hzt
  · push_cast
    linarith [dist_le_norm_add_norm (f x) (f y), hB x hx, hB y hy]

open Metric in
/-- **Local Hölder bounds relative to a subset of a compact set are global.** Let `s` be a subset of
a compact set `k`, and suppose that every point of `k` has a neighbourhood `T` such that `f` is
`α`-Hölder on `T ∩ s`. Then `f` is `α`-Hölder on `s`. The points of `k` need not lie in `s`: for an
open set `s` with compact closure `k`, Hölder bounds near the frontier of `s`, holding only on the
part of a neighbourhood inside `s`, give a Hölder bound on all of `s`. -/
theorem IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {k s : Set X} (hk : IsCompact k) (hsk : s ⊆ k)
    {α : ℝ≥0} {f : X → Y} (hf : ∀ x ∈ k, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f (T ∩ s)) :
    ∃ K : ℝ≥0, HolderOnWith K α f s := by
  choose! T hT K hK using hf
  have hr (x : X) (hx : x ∈ k) : ∃ r > 0, ball x r ⊆ T x := Metric.mem_nhds_iff.1 (hT x hx)
  choose! r hr hrT using hr
  have hball (z : X) (hz : z ∈ k) : HolderOnWith (K z) α f (ball z (r z) ∩ s) :=
    (hK z hz).mono (inter_subset_inter_left _ (hrT z hz))
  obtain ⟨t, htk, hcover⟩ := hk.elim_nhds_subcover (fun x => ball x (r x)) fun x hx =>
    ball_mem_nhds x (hr x hx)
  -- A Lebesgue number `δ` of the finite cover by the balls `B(z, r z)`, `z ∈ t`.
  obtain ⟨δ, hδ, hδk⟩ := lebesgue_number_lemma_of_metric hk
    (c := fun z : t => ball (z : X) (r z)) (fun _ => isOpen_ball) fun y hy => by
      obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcover hy)
      exact mem_iUnion.2 ⟨⟨z, hzt⟩, hyz⟩
  -- The values on `s` are bounded, since each ball of the cover has a bounded image.
  have hb : Bornology.IsBounded (f '' s) := by
    refine (Bornology.isBounded_biUnion_finset t (f := fun z => f '' (ball z (r z) ∩ s))
      |>.2 fun z hz => (hball z (htk z hz)).isBounded_image
        (isBounded_ball.subset inter_subset_left)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcover (hsk hy))
    exact mem_iUnion₂.2 ⟨z, hzt, y, ⟨hyz, hy⟩, rfl⟩
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hb
  set δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  refine ⟨∑ z ∈ t, K z + D.toNNReal * δ' ^ (-(α : ℝ)), HolderOnWith.of_dist_lt_of_dist_le
    (by exact_mod_cast hδ) (fun x hx y hy hxy => ?_) fun x hx y hy =>
      (hD (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans (Real.le_coe_toNNReal D)⟩
  -- Points of `s` at distance less than `δ` lie in one ball of the cover.
  obtain ⟨⟨z, hzt⟩, hz⟩ := hδk x (hsk hx)
  have hyz := hz (mem_ball.2 (by rw [dist_comm]; exact hxy))
  refine ((hball z (htk z hzt)).dist_le ⟨hz (mem_ball_self hδ), hx⟩ ⟨hyz, hy⟩).trans ?_
  gcongr
  exact_mod_cast Finset.single_le_sum (fun _ _ => zero_le) hzt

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
theorem IsCompact.exists_holderOnWith_of_eventuallyEq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} {f : X → Y} (hK : IsCompact K)
    (hf : ∀ x ∈ K, f =ᶠ[𝓝 x] fun _ ↦ f x) (α : ℝ≥0) : ∃ C, HolderOnWith C α f K :=
  -- Near each point `x`, `f` is `0`-Hölder on the level set of `f x`.
  hK.exists_holderOnWith_of_forall_mem_nhds_inter subset_rfl fun x hx ↦
    ⟨_, hf x hx, 0, fun y hy z hz ↦ by simp [hy.1.out, hz.1.out]⟩

namespace TauCeti

/-- **Dyadic sums of smooth pieces are Hölder.** For `0 < α < 1` there is `C` such that, if the
functions `fⱼ`, `j ∈ ℕ`, satisfy `‖fⱼ‖_∞ ≤ a 2^{-jα}` and are Lipschitz with constants
`b 2^{j(1-α)}`, then `∑ⱼ fⱼ` is `α`-Hölder with constant `C (a + b)`. This is how the
Littlewood–Paley pieces of a Hölder–Zygmund distribution reassemble into a Hölder function. -/
theorem exists_holderWith_tsum_of_rpow_mul_le {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] [CompleteSpace Y] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ (f : ℕ → X → Y) (a b : ℝ≥0),
      (∀ (j : ℕ) x, 2 ^ ((α : ℝ) * j) * ‖f j x‖ ≤ a) →
      (∀ (j : ℕ) x y, 2 ^ ((α : ℝ) * j) * dist (f j x) (f j y) ≤ b * 2 ^ j * dist x y) →
      HolderWith (C * (a + b)) α fun x ↦ ∑' j, f j x := by
  obtain ⟨C, hC0, hC⟩ := exists_tsum_le_mul_rpow_of_rpow_mul_le (α := α) hα0 hα1
  refine ⟨(2 * C).toNNReal, fun f a b ha hb ↦ ?_⟩
  -- Each `f · x` is summable: its terms satisfy both bounds with `b = a` and `d = 1`.
  have hsum : ∀ x, Summable fun j ↦ f j x := fun x ↦
    (hC (fun j ↦ ‖f j x‖) a.coe_nonneg a.coe_nonneg zero_le_one (fun _ ↦ norm_nonneg _)
      (ha · x) fun j ↦ (ha j x).trans (by
        rw [mul_one]
        exact le_mul_of_one_le_right a.coe_nonneg (one_le_pow₀ one_le_two))).1.of_norm
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  -- The increments `dist (f j x) (f j y)` satisfy both bounds with `2 a`, `b` and `d = dist x y`.
  obtain ⟨hgs, hg⟩ := hC (fun j ↦ dist (f j x) (f j y)) (a := 2 * a) (by positivity)
    b.coe_nonneg dist_nonneg (fun _ ↦ dist_nonneg) (fun j ↦ by
      have := dist_le_norm_add_norm (f j x) (f j y)
      nlinarith [ha j x, ha j y, Real.rpow_nonneg zero_le_two ((α : ℝ) * j)])
    (hb · x y)
  calc dist (∑' j, f j x) (∑' j, f j y) ≤ ∑' j, dist (f j x) (f j y) := by
        rw [dist_eq_norm]
        have hsub : HasSum (fun j ↦ f j x - f j y) ((∑' j, f j x) - ∑' j, f j y) :=
          (hsum x).hasSum.sub (hsum y).hasSum
        refine le_of_tendsto hsub.tendsto_sum_nat.norm (Eventually.of_forall fun n ↦ ?_)
        refine (norm_sum_le _ _).trans ?_
        simpa only [dist_eq_norm] using hgs.sum_le_tsum (Finset.range n) (fun _ _ ↦ dist_nonneg)
    _ ≤ C * (2 * a + b) * dist x y ^ (α : ℝ) := hg
    _ ≤ ((2 * C).toNNReal * (a + b) : ℝ≥0) * dist x y ^ (α : ℝ) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
        exact mul_le_mul_of_nonneg_right (by nlinarith [a.coe_nonneg, b.coe_nonneg])
          (by positivity)

end TauCeti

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

/-- The Hölder seminorm is the supremum of the difference quotients
`edist (f x) (f y) / edist x y ^ r` over pairs of distinct points. -/
theorem eHolderNorm_eq_iSup {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {r : ℝ≥0}
    {f : X → Y} :
    eHolderNorm r f = ⨆ (x) (y) (_ : x ≠ y), edist (f x) (f y) / edist x y ^ (r : ℝ) := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun C hC => ?_)
    (iSup_le fun x => iSup_le fun y => iSup_le fun _ =>
      le_iInf₂ fun C hC => ENNReal.div_le_of_le_mul (hC x y))
  rcases eq_or_ne C ∞ with rfl | hCtop
  · exact le_top
  lift C to ℝ≥0 using hCtop
  refine HolderWith.eHolderNorm_le fun x y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hxy' : edist (f x) (f y) / edist x y ^ (r : ℝ) < C :=
    (le_iSup₂_of_le x y (le_iSup (fun _ : x ≠ y ↦ _) hxy)).trans_lt hC
  rcases eq_or_ne (edist x y ^ (r : ℝ)) 0 with hd0 | hd0
  · rw [hd0] at hxy' ⊢
    have hf0 : edist (f x) (f y) = 0 := by
      by_contra hne
      rw [ENNReal.div_zero hne] at hxy'
      exact not_top_lt hxy'
    simp [hf0]
  rcases eq_or_ne (edist x y ^ (r : ℝ)) ∞ with hdtop | hdtop
  · rw [hdtop, ENNReal.mul_top (zero_le.trans_lt hC).ne']
    exact le_top
  · exact (ENNReal.div_le_iff hd0 hdtop).1 hxy'.le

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

/-- Scalar homogeneity of the Hölder seminorm, for every map, whether or not it is `r`-Hölder.
Mathlib's `MemHolder.nnHolderNorm_smul` assumes `MemHolder`; without it, both sides take the junk
value `0` when `‖c‖₊ ≠ 0`. -/
theorem nnHolderNorm_smul {X Y 𝕜 : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    [SeminormedRing 𝕜] [Module 𝕜 Y] [NormSMulClass 𝕜 Y] {r : ℝ≥0} (c : 𝕜) (f : X → Y) :
    nnHolderNorm r (c • f) = ‖c‖₊ * nnHolderNorm r f := by
  have he : eHolderNorm r (c • f) = ‖c‖₊ * eHolderNorm r f := by
    simp only [eHolderNorm_eq_iSup, Pi.smul_apply, edist_smul₀, ENNReal.smul_def, smul_eq_mul,
      mul_div_assoc, ENNReal.mul_iSup]
  rw [nnHolderNorm, nnHolderNorm, he, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]

/-- Postcomposition with an isometry does not change the Hölder seminorm. -/
theorem Isometry.eHolderNorm_comp {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {g : Y → Z} (hg : Isometry g) (r : ℝ≥0) (f : X → Y) :
    eHolderNorm r (g ∘ f) = eHolderNorm r f := by
  simp only [eHolderNorm, hg.holderWith_comp_iff]

namespace TauCeti

/-- On a pseudometric space, `eHolderNorm r f ≤ C` for a finite constant `C : ℝ≥0` if and only if
`f` is `(C, r)`-Hölder. Compare `eHolderNorm_le_iff`, which allows `C = ∞` on a metric space. -/
theorem eHolderNorm_le_coe_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {r C : ℝ≥0} {f : X → Y} : eHolderNorm r f ≤ C ↔ HolderWith C r f := by
  refine ⟨fun h x y ↦ ?_, HolderWith.eHolderNorm_le⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hq : edist (f x) (f y) / edist x y ^ (r : ℝ) ≤ C := by
    rw [eHolderNorm_eq_iSup] at h
    exact (le_iSup₂_of_le x y (le_iSup (fun _ : x ≠ y ↦ _) hxy)).trans h
  rcases eq_or_ne (edist x y ^ (r : ℝ)) 0 with hd0 | hd0
  · rw [hd0] at hq ⊢
    have hf0 : edist (f x) (f y) = 0 := by
      by_contra hne
      rw [ENNReal.div_zero hne] at hq
      exact ENNReal.coe_ne_top (top_unique hq)
    simp [hf0]
  · exact (ENNReal.div_le_iff hd0
      (ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg (edist_ne_top x y))).1 hq

/-- On a pseudometric space, `eHolderNorm 1 f` is the Lipschitz seminorm: it is at most `K` exactly
when `f` is `K`-Lipschitz, so it is the least Lipschitz constant of `f`. -/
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
  rw [eHolderNorm_eq_iSup]
  refine le_antisymm (iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_) ?_
  · rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
    · exact (hab rfl).elim
    · exact le_rfl
    · rw [edist_comm (f a), edist_comm a b]
    · exact (hab rfl).elim
  · rcases eq_or_ne x y with rfl | hxy
    · simp
    · exact le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl)

/-- The Hölder seminorm is lower semicontinuous for the topology of pointwise convergence: its
sublevel sets are closed. Composing with the continuous coercion, it is also lower semicontinuous
on spaces of continuous or bounded continuous maps. -/
theorem lowerSemicontinuous_eHolderNorm {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (r : ℝ≥0) : LowerSemicontinuous (eHolderNorm r : (X → Y) → ℝ≥0∞) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun C ↦ ?_
  have hpre : eHolderNorm r ⁻¹' Iic C =
      ⋂ (c : ℝ≥0) (_ : C < c) (x : X) (y : X),
        {f : X → Y | edist (f x) (f y) ≤ c * edist x y ^ (r : ℝ)} := by
    ext f
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
    refine ⟨fun hf c hc x y ↦ ?_, fun hf ↦ le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_⟩
    · have hlt := hf.trans_lt hc
      simp only [eHolderNorm, iInf_lt_iff] at hlt
      obtain ⟨c', hc', hc'c⟩ := hlt
      exact (hc'.mono (ENNReal.coe_le_coe.1 hc'c.le)) x y
    · rcases eq_or_ne c ∞ with rfl | hctop
      · exact le_top
      lift c to ℝ≥0 using hctop
      exact HolderWith.eHolderNorm_le (hf c hc)
  rw [hpre]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun x ↦
    isClosed_iInter fun y ↦
      isClosed_le ((continuous_apply x).edist (continuous_apply y)) continuous_const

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
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
  have hfg : edist ((f * g) x) ((f * g) y) ≤ A * edist (g x) (g y) + B * edist (f x) (f y) := by
    simp only [Pi.mul_apply, eDist_nnDist, nnDist_eq_nnNorm]
    norm_cast
    calc ‖f x * g x - f y * g y‖₊ = ‖f x * (g x - g y) + (f x - f y) * g y‖₊ := by
          congr 1
          noncomm_ring
      _ ≤ ‖f x‖₊ * ‖g x - g y‖₊ + ‖f x - f y‖₊ * ‖g y‖₊ :=
          (nnNorm_add_le _ _).trans (add_le_add (nnNorm_mul_le _ _) (nnNorm_mul_le _ _))
      _ ≤ A * ‖g x - g y‖₊ + B * ‖f x - f y‖₊ := by
          rw [mul_comm _ ‖g y‖₊]
          gcongr
          exacts [hf x, hg y]
  calc edist ((f * g) x) ((f * g) y) / edist x y ^ (r : ℝ)
      ≤ (A * edist (g x) (g y) + B * edist (f x) (f y)) / edist x y ^ (r : ℝ) := by gcongr
    _ = A * (edist (g x) (g y) / edist x y ^ (r : ℝ)) +
          B * (edist (f x) (f y) / edist x y ^ (r : ℝ)) := by
        rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]
    _ ≤ A * eHolderNorm r g + B * eHolderNorm r f := by
        gcongr <;> rw [eHolderNorm_eq_iSup] <;> exact le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl)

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

/-- A curve on a set `S` of times with `d(u s, u t)² ≤ c |s - t|` is `1/2`-Hölder continuous on `S`
with constant `c ^ (1 / 2)`. -/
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

/-- For `α ≤ 1`, the cusp `x ↦ ‖x‖ ^ α` is `α`-Hölder with constant `1`. -/
theorem holderWith_norm_rpow {E : Type*} [SeminormedAddGroup E] {α : ℝ≥0} (hα : α ≤ 1) :
    HolderWith 1 α (fun x : E ↦ ‖x‖ ^ (α : ℝ)) := by
  have hα' : (α : ℝ) ≤ 1 := hα
  -- Subadditivity of `t ↦ t ^ α` gives `b ^ α - a ^ α ≤ (b - a) ^ α` for `0 ≤ a ≤ b`.
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ^ (α : ℝ) - a ^ (α : ℝ) ≤ (b - a) ^ (α : ℝ) := by
    intro a b ha hab
    have h := Real.rpow_add_le_add_rpow ha (sub_nonneg.2 hab) α.coe_nonneg hα'
    rw [add_sub_cancel] at h
    linarith
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  have hxy : |‖x‖ - ‖y‖| ≤ dist x y := by
    simpa only [dist_zero_right] using abs_dist_sub_le x y 0
  rcases le_total ‖y‖ ‖x‖ with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (norm_nonneg y) h α.coe_nonneg))]
    refine (key _ _ (norm_nonneg y) h).trans (Real.rpow_le_rpow (sub_nonneg.2 h) ?_ α.coe_nonneg)
    exact (le_abs_self _).trans hxy
  · rw [abs_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow (norm_nonneg x) h α.coe_nonneg)), neg_sub]
    refine (key _ _ (norm_nonneg x) h).trans (Real.rpow_le_rpow (sub_nonneg.2 h) ?_ α.coe_nonneg)
    rw [abs_sub_comm] at hxy
    exact (le_abs_self _).trans hxy

/-- For `α ≤ 1`, the truncated cusp `x ↦ min (‖x‖ ^ α) 1` is `α`-Hölder with constant `1`. -/
theorem holderWith_min_norm_rpow_one {E : Type*} [SeminormedAddGroup E] {α : ℝ≥0}
    (hα : α ≤ 1) : HolderWith 1 α (fun x : E ↦ min (‖x‖ ^ (α : ℝ)) 1) := by
  simpa [Function.comp_def] using
    (LipschitzWith.id.min_const 1).comp_holderWith (holderWith_norm_rpow (E := E) hα)

/-- Along a vector `v` of norm at most `1`, the cusp `x ↦ ‖x‖ ^ α`, `α ≤ 1`, truncated at height
`1` is `α`-Hölder with constant `1`. -/
theorem holderWith_min_norm_rpow_smul {E Y : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup Y] [SMul ℝ Y] [IsBoundedSMul ℝ Y] {α : ℝ≥0} (hα : α ≤ 1) {v : Y}
    (hv : ‖v‖ ≤ 1) :
    HolderWith 1 α fun x : E ↦ min (‖x‖ ^ (α : ℝ)) 1 • v := by
  have h := holderWith_min_norm_rpow_one (E := E) hα
  have hv' : ‖v‖₊ ≤ 1 := hv
  exact (holderOnWith_univ.1 ((holderOnWith_univ.2 h).smul_const v)).mono (by simpa using hv')

/-- **Common local Hölder bounds give equicontinuity.** If each point `x ∈ s` has a relative
neighbourhood in `s` on which all the maps `f i` are `r`-Hölder with one constant, for a fixed
exponent `r > 0`, then the family `f` is equicontinuous on `s`. -/
theorem equicontinuousOn_of_forall_holderOnWith {ι X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : ι → X → Y} {s : Set X} {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ x ∈ s, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[s] x, ∀ i, HolderOnWith C r (f i) t) :
    EquicontinuousOn f s := by
  intro x hx U hU
  obtain ⟨C, t, ht, hC⟩ := h x hx
  obtain ⟨ε, hε, hεU⟩ := mem_uniformity_edist.1 hU
  have hlim : Tendsto (fun d : ℝ≥0∞ ↦ (C : ℝ≥0∞) * d ^ (r : ℝ)) (𝓝 0) (𝓝 0) :=
    ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos ENNReal.coe_ne_top hr
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.nhds_zero_basis.mem_iff.1 (hlim (gt_mem_nhds hε))
  filter_upwards [ht, nhdsWithin_le_nhds (Metric.eball_mem_nhds x hδ0)] with y hy hxy i
  exact hεU (((hC i).edist_le (mem_of_mem_nhdsWithin hx ht) hy).trans_lt
    (hδ (by simpa [edist_comm] using hxy)))

/-- **Local Hölder bounds give continuity.** A map between pseudo-emetric spaces that is Hölder of
a positive exponent `r` on every compact subset of `U` is continuous on `U`. -/
theorem continuousOn_of_forall_isCompact_holderOnWith {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {U : Set X} {f : X → Y} {r : ℝ≥0} (hr : 0 < r)
    (hf : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C r f K) :
    ContinuousOn f U := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun u x hu ↦ ?_
  have hlim : Tendsto (fun n ↦ (u n : X)) atTop (𝓝 (x : X)) :=
    (continuous_subtypeVal.tendsto x).comp hu
  have hK : IsCompact (insert (x : X) (range fun n ↦ (u n : X))) := hlim.isCompact_insert_range
  have hKU : insert (x : X) (range fun n ↦ (u n : X)) ⊆ U := by
    rintro _ (rfl | ⟨n, rfl⟩)
    exacts [x.property, (u n).property]
  obtain ⟨C, hC⟩ := hf _ hKU hK
  exact ((hC.continuousOn hr) x.val (mem_insert _ _)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun n ↦ mem_insert_of_mem _ ⟨n, rfl⟩))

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
