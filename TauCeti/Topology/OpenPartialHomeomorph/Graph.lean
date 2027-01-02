/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.ContinuousOn.ClosedGraph

/-!
# Graphs of continuous functions in charts

Let `g : X → G` be a function continuous on an open set `U`, with values in a topological additive
group. The shear `(x, y) ↦ (x, y - g x)` is an open partial homeomorphism of `X × G` defined over
`U`, which moves the graph of `g` to the zero section. So a set that is the graph of `g` in a chart
becomes the zero section in another one.

If a closed set is locally, in a chart defined on a product, the graph of a function, then it is
enough to know that the function is continuous at one point: it is then continuous near that point.

## Main declarations

* `ContinuousOn.graphShear`: the shear `(x, y) ↦ (x, y - g x)` along `g`.
* `OpenPartialHomeomorph.eventually_continuousAt_of_eventually_mem_iff`: continuity at one point of
  a function whose graph is a closed set in a chart spreads to a neighbourhood.
-/

public section

open Filter Set Topology

namespace ContinuousOn

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [AddGroup G]
  [IsTopologicalAddGroup G] {g : X → G} {U : Set X}

/-- **The graph shear** `(x, y) ↦ (x, y - g x)` of `X × G`, for a function `g : X → G` continuous on
an open set `U`, as an open partial homeomorphism defined over `U`. It moves the graph of `g` over
`U` to the zero section. Its inverse is `(x, y) ↦ (x, y + g x)`. -/
def graphShear (hg : ContinuousOn g U) (hU : IsOpen U) : OpenPartialHomeomorph (X × G) (X × G) where
  toFun p := (p.1, p.2 - g p.1)
  invFun p := (p.1, p.2 + g p.1)
  source := Prod.fst ⁻¹' U
  target := Prod.fst ⁻¹' U
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' p _ := by simp
  right_inv' p _ := by simp
  open_source := hU.preimage continuous_fst
  open_target := hU.preimage continuous_fst
  continuousOn_toFun := continuousOn_fst.prodMk
    (continuousOn_snd.sub (hg.comp continuousOn_fst fun _ hp ↦ hp))
  continuousOn_invFun := continuousOn_fst.prodMk
    (continuousOn_snd.add (hg.comp continuousOn_fst fun _ hp ↦ hp))

variable (hg : ContinuousOn g U) (hU : IsOpen U)

/-- The graph shear subtracts the value of `g`. -/
@[simp]
theorem graphShear_apply (p : X × G) : hg.graphShear hU p = (p.1, p.2 - g p.1) := (rfl)

/-- The inverse of the graph shear adds the value of `g`. -/
@[simp]
theorem graphShear_symm_apply (p : X × G) :
    (hg.graphShear hU).symm p = (p.1, p.2 + g p.1) := (rfl)

/-- The source of the graph shear is the set of points over `U`. -/
@[simp]
theorem graphShear_source : (hg.graphShear hU).source = Prod.fst ⁻¹' U := (rfl)

/-- The target of the graph shear is the set of points over `U`. -/
@[simp]
theorem graphShear_target : (hg.graphShear hU).target = Prod.fst ⁻¹' U := (rfl)

end ContinuousOn

namespace OpenPartialHomeomorph

/-- **Continuity of a closed graph at one point spreads.** If, in a chart `e` defined on a product
`P × F` with `F` locally compact, a closed set `Z` is near `e (p₀, f p₀)` the graph `{y = f p}` of a
function `f` that is continuous at `p₀`, then `f` is continuous at all points near `p₀`. -/
theorem eventually_continuousAt_of_eventually_mem_iff {X P F : Type*}
    [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace F] [LocallyCompactSpace F]
    (e : OpenPartialHomeomorph (P × F) X) {Z : Set X} (hZc : IsClosed Z)
    {f : P → F} {p₀ : P} (hp : (p₀, f p₀) ∈ e.source) (hf : ContinuousAt f p₀)
    (hZ : ∀ᶠ q in 𝓝 (p₀, f p₀), e q ∈ Z ↔ q.2 = f q.1) : ∀ᶠ p in 𝓝 p₀, ContinuousAt f p := by
  refine hf.eventually_continuousAt_of_eventually_eventually_ne ?_
  filter_upwards [hZ.eventually_nhds, e.open_source.mem_nhds hp] with q hqZ hqs hqf
  filter_upwards [hqZ, (e.continuousAt hqs).eventually_mem (hZc.isOpen_compl.mem_nhds
    (hqZ.self_of_nhds.not.2 hqf))] with r hr hrZ using hr.not.1 hrZ

end OpenPartialHomeomorph
