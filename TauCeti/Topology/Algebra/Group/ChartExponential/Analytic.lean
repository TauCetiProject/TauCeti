/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Algebra.Group.ChartExponential
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Topology.Algebra.Group.ChartExponential.Lattice

/-!
# The exponential of a compact group with one analytic chart is analytic in the chart

Let `G` be a compact commutative topological group and `V` a real normed space, with a chart
`φ : G → V`, `ψ : V → G` at `0` as in `TauCeti.tendsto_nsmul_chartExp`: `φ 0 = 0`, `ψ ∘ φ` is the
identity near `0`, `φ` is continuous near `0`, `ψ` is continuous at `0`, and addition read in the
chart, `m (p, q) = φ (ψ p + ψ q)`, satisfies `‖m (p, q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`. Let
`e = chartExp ψ : V →+ G` be the exponential. This file shows that if `V` is a complex normed
space and `m` is analytic at `0`, then `φ ∘ e` is analytic at `0`.

The exponential is defined as a limit of the sums `n • ψ (v / n)`, which gives the derivative of
`φ ∘ e` at `0`, the identity, and no further regularity. The regularity comes from the group law.
As `e` is additive and `ψ ∘ φ ∘ e = e` near `0`, for every `u` and every `v` near `0`
`φ (e (u + v)) = φ (e u + ψ (φ (e v)))`. So `φ ∘ e` is, near `u`, the composition of `φ ∘ e`
near `0` with the translation by `e u` read in the chart, `q ↦ φ (e u + ψ q)`, and by the chain
rule it has at `u` the derivative that this translation has at `0`
(`TauCeti.hasFDerivAt_φ_chartExp_of_hasFDerivAt`). For `u` near `0` the translation is
`q ↦ m (φ (e u), q)`, which is complex differentiable at `0` when `m` is analytic at `0`. Hence
`φ ∘ e` is complex differentiable near `0`. A map on a finite-dimensional complex normed space
that is complex differentiable near a point is analytic there
(`TauCeti.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional`), and `V` is
finite-dimensional because it carries a chart of a compact group (`finiteDimensional_of_chart`).

`analyticAt_φ_chartExp` assumes no compatibility between the complex and the real structure of
`V`: the derivative step, `TauCeti.hasFDerivAt_φ_chartExp_of_hasFDerivAt`, holds over any normed
field over which `V` is a normed space.

## Main results

* `analyticAt_φ_chartExp`: for a chart `(φ, ψ)` of a compact commutative topological group `G`
  as above, with `V` a complex normed space, if addition in the chart, `(p, q) ↦ φ (ψ p + ψ q)`,
  is analytic at `0`, then `φ ∘ chartExp ψ` is analytic at `0`.

## References

* The analyticity of `φ ∘ e` at `0` is among the conclusions of `New.exists_lie_exponential` in
  the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207. The statement here has no dimension hypothesis on
  `V`.
* `TauCeti.mdifferentiable_mulInvariantExp_complex` is the holomorphy of the exponential of a
  complex Lie group; it assumes a Lie group structure on `G`, which the results here do not
  require.
-/

public section

open Filter Topology

variable {G V : Type*} [AddCommGroup G] [TopologicalSpace G] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

namespace TauCeti

section Chart

/- The hypotheses on the chart, as in `TauCeti.tendsto_nsmul_chartExp`: `G` is compact, `φ 0 = 0`,
`ψ ∘ φ = id` near `0`, `φ` is continuous near `0`, `ψ` is continuous at `0`, and addition in the
chart satisfies `‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`. -/
variable [IsTopologicalAddGroup G] [CompactSpace G] {φ : G → V} {ψ : V → G}
  (hφ0 : φ 0 = 0) (hψφ : ∀ᶠ x in 𝓝 (0 : G), ψ (φ x) = x)
  (hφ : ∀ᶠ x in 𝓝 (0 : G), ContinuousAt φ x) (hψ : ContinuousAt ψ 0)
  (hm : ∃ C : ℝ, ∀ᶠ x : V × V in 𝓝 0, ‖φ (ψ x.1 + ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖)
include hφ0 hψφ hφ hψ hm

/-- **The exponential of a compact commutative group with one analytic chart is analytic in the
chart.** For a chart as in `tendsto_nsmul_chartExp` with `V` a complex normed space, suppose that
addition in the chart, `(p, q) ↦ φ (ψ p + ψ q)`, is analytic at `0`. Then `φ ∘ chartExp ψ` is
analytic at `0`. Its derivative there is the identity (`hasFDerivAt_φ_chartExp`). The bound on
addition in the chart is assumed as well; when `φ ∘ ψ` is the identity near `0` and addition in
the chart is `C²` at `0` over `ℝ`, it holds by
`ContDiffAt.exists_norm_comp_add_sub_sub_le_mul_norm_mul_norm`. -/
theorem analyticAt_φ_chartExp [NormedSpace ℂ V]
    (hma : AnalyticAt ℂ (fun x : V × V ↦ φ (ψ x.1 + ψ x.2)) 0) :
    AnalyticAt ℂ (fun v ↦ φ (chartExp ψ v)) 0 := by
  -- `V` is finite-dimensional over `ℝ`, hence proper, complete and locally compact, and therefore
  -- finite-dimensional over `ℂ`
  have := finiteDimensional_of_chart hφ0 hψφ hφ hψ hm
  have := FiniteDimensional.of_locallyCompactSpace (𝕜 := ℂ) (E := V)
  -- it is enough that `φ ∘ e` is complex differentiable near `0`
  refine analyticAt_iff_eventually_differentiableAt_of_finiteDimensional.2 ?_
  have hc : Tendsto (fun u ↦ (φ (chartExp ψ u), (0 : V))) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt, hφ0, Prod.mk_zero_zero] using
      (hasFDerivAt_φ_chartExp hφ0 hψφ hφ hψ hm).continuousAt.prodMk
        (continuousAt_const (y := (0 : V)))
  filter_upwards [hc.eventually hma.eventually_analyticAt,
    eventually_ψ_φ_chartExp hφ0 hψφ hφ hψ hm] with u hu hψu
  -- the translation `q ↦ φ (e u + ψ q)` is `q ↦ m (φ (e u), q)`, as `e u = ψ (φ (e u))`
  have hg : DifferentiableAt ℂ (fun q ↦ φ (chartExp ψ u + ψ q)) 0 := by
    rw [← hψu]
    exact hu.differentiableAt.comp (0 : V) ((differentiableAt_const _).prodMk differentiableAt_id)
  exact (hasFDerivAt_φ_chartExp_of_hasFDerivAt hφ0 hψφ hφ hψ hm hg.hasFDerivAt).differentiableAt

end Chart

end TauCeti

end
