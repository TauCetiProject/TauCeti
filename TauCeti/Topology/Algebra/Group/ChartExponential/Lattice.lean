/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Topology.Algebra.Group.ChartExponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Module.CompactQuotient
import TauCeti.Topology.Algebra.Module.FiniteDimension.LocallyCompact

/-!
# The kernel and the image of the exponential of a compact group with one chart

Let `G` be a compact commutative topological group and `V` a real normed space, with a chart
`φ : G → V`, `ψ : V → G` at `0` as in `TauCeti.tendsto_nsmul_chartExp`: `φ 0 = 0`, `ψ ∘ φ` is the
identity near `0`, `φ` is continuous near `0`, `ψ` is continuous at `0`, and addition read in the
chart satisfies `‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`. This file shows that `V` is
finite-dimensional and that the exponential `e = chartExp ψ : V →+ G` is an open map onto the
identity component of `G`, which has finite index, with kernel a full lattice `Λ` in `V`: a
discrete subgroup that spans `V` over `ℝ`. So the identity component of `G` is the image of `V`
under a continuous open homomorphism with kernel `Λ`; when `G` is connected this describes all of
`G`, and `AddMonoidHom.surjective_of_isOpenMap` applied to `isOpenMap_chartExp` gives the
surjectivity of `e`. No Lie group structure on `G` is assumed.

The space `V` is finite-dimensional by `finiteDimensional_of_eventually_leftInverse`. The map
`φ ∘ e` has strict derivative the identity at `0` (`hasStrictFDerivAt_φ_chartExp`), so by the
inverse function theorem it maps the neighbourhood filter of `0` onto itself; as `ψ ∘ φ ∘ e = e`
near `0` and `ψ ∘ φ` is the identity near `0` in `G`, so does `e`, which is therefore an open map.

## Main results

For a chart `(φ, ψ)` of a compact commutative topological group `G` as above:

* `finiteDimensional_of_chart`: `V` is finite-dimensional; here `G` need only be locally compact.
* `isOpenMap_chartExp`: `chartExp ψ` is an open map.
* `range_chartExp`: the image of `chartExp ψ` is the identity component of `G`;
  `finiteIndex_range_chartExp`: it has finite index in `G`.
* `discreteTopology_ker_chartExp`, `compactSpace_quotient_ker_chartExp`,
  `span_ker_chartExp_eq_top`: the kernel of `chartExp ψ` is discrete, the quotient of `V` by it
  is compact, and it spans `V` over `ℝ`.
* `chartExpLattice ψ`: the kernel of `chartExp ψ` as a `ℤ`-submodule of `V`;
  `isZLattice_chartExpLattice`: it is a full lattice in `V`.

## References

* The kernel being a full lattice and the image having finite index are among the conclusions of
  `New.exists_lie_exponential` in the folder `grh` of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207. The statements here assume the bound on
  `φ (ψ p + ψ q) - p - q` in place of analyticity of addition in the chart, and no dimension
  hypothesis on `V`.
* `TauCeti.isOpenMap_lieExpAddMonoidHom`, `TauCeti.range_lieExp`,
  `TauCeti.span_ker_lieExpAddMonoidHom_eq_top` and `TauCeti.isZLattice_lieExpLattice` are the
  same facts for the exponential of a commutative Lie group; they assume a Lie group structure
  on `G`, which the results here do not require.
-/

public section

open Filter Topology Asymptotics

variable {G V : Type*} [AddCommGroup G] [TopologicalSpace G] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

namespace TauCeti

/-- The kernel of the exponential `chartExp ψ`, as a `ℤ`-submodule of `V`. -/
noncomputable abbrev chartExpLattice (ψ : V → G) : Submodule ℤ V :=
  (chartExp ψ).ker.toIntSubmodule

/-- Membership in the kernel `chartExpLattice ψ` of the exponential. -/
theorem mem_chartExpLattice {ψ : V → G} {v : V} : v ∈ chartExpLattice ψ ↔ chartExp ψ v = 0 :=
  AddMonoidHom.mem_ker

section Chart

/- The hypotheses on the chart, as in `TauCeti.tendsto_nsmul_chartExp`: `φ 0 = 0`, `ψ ∘ φ = id`
near `0`, `φ` is continuous near `0`, `ψ` is continuous at `0`, and addition in the chart satisfies
`‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`. -/
variable {φ : G → V} {ψ : V → G}
  (hφ0 : φ 0 = 0) (hψφ : ∀ᶠ x in 𝓝 (0 : G), ψ (φ x) = x)
  (hφ : ∀ᶠ x in 𝓝 (0 : G), ContinuousAt φ x) (hψ : ContinuousAt ψ 0)
  (hm : ∃ C : ℝ, ∀ᶠ x : V × V in 𝓝 0, ‖φ (ψ x.1 + ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖)
include hφ0 hψφ hφ hψ hm

/-- **A real normed space carrying a chart of a locally compact commutative group is
finite-dimensional**, for a chart `(φ, ψ)` as in `tendsto_nsmul_chartExp`. The addition of `G` need
not be continuous. -/
theorem finiteDimensional_of_chart [LocallyCompactSpace G] : FiniteDimensional ℝ V := by
  have hψ0 : ψ 0 = 0 := by simpa only [hφ0] using hψφ.self_of_nhds
  exact finiteDimensional_of_eventually_leftInverse ℝ hψ (by rwa [hψ0])
    (ChartExponential.eventually_φ_ψ hψ0 hm)

variable [IsTopologicalAddGroup G] [CompactSpace G]

/-- **The exponential of a compact commutative group with one chart is an open map**, for a chart
as in `tendsto_nsmul_chartExp`. -/
theorem isOpenMap_chartExp : IsOpenMap (chartExp ψ) := by
  have := finiteDimensional_of_chart hφ0 hψφ hφ hψ hm
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hs : HasStrictFDerivAt (fun v ↦ φ (chartExp ψ v))
      ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) 0 := by
    rw [ContinuousLinearEquiv.coe_refl]
    exact hasStrictFDerivAt_φ_chartExp hφ0 hψφ hφ hψ hm
  have hφt : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt, hφ0] using hφ.self_of_nhds
  -- by the inverse function theorem, `φ ∘ e` maps the neighbourhood filter of `0` onto itself
  have hmap : map (fun v ↦ φ (chartExp ψ v)) (𝓝 0) = 𝓝 0 := by
    rw [hs.map_nhds_eq_of_equiv, map_zero, hφ0]
  rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero]
  calc 𝓝 (0 : G) ≤ map ψ (𝓝 0) := le_map_of_right_inverse hψφ hφt
    _ = map (ψ ∘ fun v ↦ φ (chartExp ψ v)) (𝓝 0) := by rw [← map_map, hmap]
    _ = map (chartExp ψ) (𝓝 0) := map_congr (eventually_ψ_φ_chartExp hφ0 hψφ hφ hψ hm)

/-- **The image of the exponential of a compact commutative group with one chart is the identity
component** of `G`, the connected component of `0`, for a chart as in `tendsto_nsmul_chartExp`. -/
theorem range_chartExp : (chartExp ψ).range = AddSubgroup.connectedComponentOfZero G :=
  -- a continuous homomorphism with open range from the connected group `V`
  AddMonoidHom.range_eq_connectedComponentOfZero (continuous_chartExp hφ0 hψφ hφ hψ hm)
    (isOpenMap_chartExp hφ0 hψφ hφ hψ hm).isOpen_range
    (by rw [AddSubgroup.connectedComponentOfZero_eq_top, top_sup_eq])

/-- **The image of the exponential of a compact commutative group with one chart has finite
index**, for a chart as in `tendsto_nsmul_chartExp`. -/
theorem finiteIndex_range_chartExp : (chartExp ψ).range.FiniteIndex := by
  -- the image is an open subgroup of a compact group
  have := AddSubgroup.quotient_finite_of_isOpen (chartExp ψ).range
    (isOpenMap_chartExp hφ0 hψφ hφ hψ hm).isOpen_range
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- **The kernel of the exponential of a compact commutative group with one chart is discrete**,
for a chart as in `tendsto_nsmul_chartExp`. -/
theorem discreteTopology_ker_chartExp : DiscreteTopology (chartExp ψ).ker := by
  obtain ⟨C, -, hC⟩ := isBigO_iff'.1 (isBigO_φ_chartExp_sub hφ0 hψφ hφ hψ hm)
  obtain ⟨U, hU, hUopen, h0⟩ := eventually_nhds_iff.1 hC
  apply discreteTopology_of_isOpen_singleton_zero
  have hsingleton : ({0} : Set (chartExp ψ).ker) =
      Subtype.val ⁻¹' (U ∩ {v : V | C * ‖v‖ < 1}) := by
    ext ⟨v, hv⟩
    rw [AddMonoidHom.mem_ker] at hv
    simp only [Set.mem_singleton_iff, Set.mem_preimage, AddSubgroup.mk_eq_zero,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by simp [h, h0], fun ⟨h₁, h₂⟩ ↦ ?_⟩
    -- `φ (e v) = φ 0 = 0`, so the bound on `φ (e v) - v` reads `‖v‖ ≤ C ‖v‖²`
    have h : ‖v‖ ≤ C * ‖v‖ ^ 2 := by
      simpa only [hv, hφ0, zero_sub, norm_neg, norm_pow, norm_norm] using hU v h₁
    -- otherwise `‖v‖ > 0` and `C ‖v‖ < 1` give `C ‖v‖² < ‖v‖`
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v, h₂])
  rw [hsingleton]
  exact (hUopen.inter (isOpen_lt (continuous_const.mul continuous_norm)
    continuous_const)).preimage continuous_subtypeVal

/-- **The quotient by the kernel of the exponential of a compact commutative group with one chart
is compact**, for a chart as in `tendsto_nsmul_chartExp`. -/
theorem compactSpace_quotient_ker_chartExp : CompactSpace (V ⧸ (chartExp ψ).ker) :=
  AddMonoidHom.compactSpace_quotient_ker_of_isOpenMap _ (continuous_chartExp hφ0 hψφ hφ hψ hm)
    (isOpenMap_chartExp hφ0 hψφ hφ hψ hm)

/-- **The kernel of the exponential of a compact commutative group with one chart spans the
space** `V` over `ℝ`, for a chart as in `tendsto_nsmul_chartExp`. -/
theorem span_ker_chartExp_eq_top : Submodule.span ℝ ((chartExp ψ).ker : Set V) = ⊤ := by
  have := finiteDimensional_of_chart hφ0 hψφ hφ hψ hm
  have := compactSpace_quotient_ker_chartExp hφ0 hψφ hφ hψ hm
  exact AddSubgroup.span_eq_top_of_compactSpace_quotient _

/-- For a chart as in `tendsto_nsmul_chartExp`, the `ℤ`-submodule `chartExpLattice ψ` of `V` is
discrete. -/
theorem discreteTopology_chartExpLattice : DiscreteTopology (chartExpLattice ψ) :=
  discreteTopology_ker_chartExp hφ0 hψφ hφ hψ hm

/-- **The kernel of the exponential of a compact commutative group with one chart is a full
lattice** in `V`, for a chart as in `tendsto_nsmul_chartExp`. -/
theorem isZLattice_chartExpLattice :
    haveI := discreteTopology_chartExpLattice hφ0 hψφ hφ hψ hm
    IsZLattice ℝ (chartExpLattice ψ) :=
  haveI := discreteTopology_chartExpLattice hφ0 hψφ hφ hψ hm
  ⟨by
    rw [AddSubgroup.coe_toIntSubmodule]
    exact span_ker_chartExp_eq_top hφ0 hψφ hφ hψ hm⟩

end Chart

end TauCeti

end
