/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.HeineCantor
public import TauCeti.Topology.ContinuousMap.Bounded.Normed

/-!
# Bounded functions uniformly continuous under small left multiplication

For a topological group `G`, `TauCeti.ucb G` is the subalgebra of real bounded continuous
functions `f` such that `f (u * x)` is uniformly close to `f x` for all `u` near `1`:

```text
∀ ε > 0,  ∀ᶠ u in 𝓝 1,  ∀ x,  |f (u * x) - f x| < ε.
```

`TauCeti.UCB G` is the corresponding type. It inherits the supremum norm, the unital algebra
structure and the pointwise order of `G →ᵇ ℝ`, and it is a lattice for the pointwise maximum and
minimum. This is the function space on which invariant means of a topological group are defined.

No separation, local compactness or countability hypothesis on `G` is used. Bekka, de la Harpe and
Valette call this condition *left* uniform continuity, while it is uniform continuity for Mathlib's
*right* uniformity `IsTopologicalGroup.rightUniformSpace`, whose entourages compare `(x, y)` through
`y * x⁻¹`; the formula, not the label, is authoritative. The left and right uniformities of a
general group can differ, so no `IsUniformGroup` structure is used.

## Main definitions

* `TauCeti.ucbSubalgebra 𝕜 G`, `TauCeti.addUcbSubalgebra 𝕜 G`: the subalgebra of `G →ᵇ 𝕜` defined
  by the same condition with `‖·‖` in place of `|·|`, for a normed field `𝕜`.
* `TauCeti.ucb G`, `TauCeti.addUcb G`: the subalgebra of `G →ᵇ ℝ` defined by the condition above,
  the case `𝕜 = ℝ`.
* `TauCeti.UCB G`, `TauCeti.AddUCB G`: its carrier type, a real Banach algebra and lattice.

## Main results

* `TauCeti.compLeftContinuousBounded_mem_ucbSubalgebra`,
  `TauCeti.compLeftContinuousBounded_mem_addUcbSubalgebra`: postcomposition with a continuous linear
  map `𝕜 → 𝕜'` sends `ucbSubalgebra 𝕜 G` to `ucbSubalgebra 𝕜' G`.
* `TauCeti.mem_ucb_iff_tendsto`, `TauCeti.mem_addUcb_iff_tendsto`: the condition says that the
  left-translation orbit tends to `f` in supremum norm as `u → 1` (or `u → 0`).
* `TauCeti.mem_ucb_iff_uniformContinuous`, `TauCeti.mem_addUcb_iff_uniformContinuous`: the condition
  is uniform continuity for the right uniformity of `G`.
* `TauCeti.mem_ucbSubalgebra_of_tendsto_cocompact`, `TauCeti.mem_ucb_of_tendsto_cocompact` (and
  additive counterparts): bounded continuous functions with a limit at infinity satisfy the
  condition.
* `TauCeti.mem_ucbSubalgebra_of_hasCompactSupport`, `TauCeti.mem_ucb_of_hasCompactSupport` (and
  additive counterparts): bounded continuous functions with compact support satisfy the condition.
* `TauCeti.isClosed_ucb`, `TauCeti.isClosed_addUcb`: `ucb G` and `addUcb G` are closed under uniform
  limits, so `UCB G` and `AddUCB G` are complete.
* `TauCeti.sup_mem_ucb`, `TauCeti.inf_mem_ucb`, `TauCeti.abs_mem_ucb` (and additive counterparts):
  closure under the lattice operations.

## References

* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Appendix A.3 and
  Definition G.1.4.
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

-- Algebraic operations on `α →ᵇ β` come from the codomain `β`, not the domain `α`.
attribute [to_additive self (relevant_arg := 2)] BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {M β : Type*} [MulOneClass M] [TopologicalSpace M] [SeparatelyContinuousMul M]
  [PseudoMetricSpace β]

/-- The left-multiplication orbit `u ↦ f (u * ·)` of a bounded continuous function tends to `f`
in supremum distance as `u → 1` exactly when `f (u * x)` is uniformly close to `f x` for all `u`
near `1`. -/
@[to_additive /-- The left-addition orbit `u ↦ f (u + ·)` of a bounded continuous function tends
to `f` in supremum distance as `u → 0` exactly when `f (u + x)` is uniformly close to `f x` for all
`u` near `0`. -/]
theorem tendsto_compContinuous_mulLeft_iff (f : M →ᵇ β) :
    Tendsto (fun u => f.compContinuous (ContinuousMap.mulLeft u)) (𝓝 1) (𝓝 f) ↔
      ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : M), ∀ x, dist (f (u * x)) (f x) < ε := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · filter_upwards [h ε hε] with u hu x
    exact (dist_coe_le_dist x).trans_lt hu
  · filter_upwards [h (ε / 2) (half_pos hε)] with u hu
    exact ((dist_le (half_pos hε).le).2 fun x => (hu x).le).trans_lt (half_lt_self hε)

end BoundedContinuousFunction

namespace TauCeti

variable {𝕜 G : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section UniformContinuous

variable {β : Type*} [PseudoMetricSpace β]

/-- A function on a topological group is uniformly continuous for the right uniformity exactly
when `f (u * x)` is uniformly close to `f x` for all `u` near `1`. -/
@[to_additive uniformContinuous_rightUniformSpace_add_iff
  /-- A function on a topological additive group is uniformly continuous for the right uniformity
  exactly when `f (u + x)` is uniformly close to `f x` for all `u` near `0`. -/]
theorem uniformContinuous_rightUniformSpace_iff (f : G → β) :
    (letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
     UniformContinuous f) ↔
      ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ x, dist (f (u * x)) (f x) < ε := by
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  rw [UniformContinuous, uniformity_eq_comap_nhds_one',
    ((𝓝 (1 : G)).basis_sets.comap _).tendsto_iff Metric.uniformity_basis_dist]
  refine forall₂_congr fun ε _ => ⟨fun ⟨U, hU, h⟩ => ?_, fun h => ?_⟩
  · filter_upwards [hU] with u hu x
    rw [dist_comm]
    exact h (x, u * x) (by simpa using hu)
  · refine ⟨_, h, fun p hp => ?_⟩
    simpa [dist_comm] using hp p.1

/-- A function on a topological group whose values `f (u * x)` are uniformly close to `f x` for
all `u` near `1` is continuous. -/
@[to_additive /-- A function on a topological additive group whose values `f (u + x)` are uniformly
close to `f x` for all `u` near `0` is continuous. -/]
theorem continuous_of_forall_eventually_dist_mul_lt {f : G → β}
    (h : ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ x, dist (f (u * x)) (f x) < ε) : Continuous f :=
  letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  ((uniformContinuous_rightUniformSpace_iff f).2 h).continuous

end UniformContinuous

section UCB

private theorem tendsto_mul_bounded {α ι 𝕜 : Type*} [TopologicalSpace α] [NormedField 𝕜]
    {l : Filter ι} {f g : ι → α →ᵇ 𝕜} {a b : α →ᵇ 𝕜}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => f i * g i) l (𝓝 (a * b)) :=
  hf.mul hg

variable (𝕜 G) in
/-- The bounded continuous functions `f : G →ᵇ 𝕜` such that `f (u * x)` is uniformly close to
`f x` for all `u` near `1`, as a subalgebra of `G →ᵇ 𝕜`. The real space `ucb G` is the case
`𝕜 = ℝ`. -/
@[to_additive (dont_translate := 𝕜) addUcbSubalgebra
  /-- The bounded continuous functions `f : G →ᵇ 𝕜` such that `f (u + x)` is uniformly close to
  `f x` for all `u` near `0`, as a subalgebra of `G →ᵇ 𝕜`. The real space `addUcb G` is the case
  `𝕜 = ℝ`. -/, to_additive_dont_translate]
def ucbSubalgebra : Subalgebra 𝕜 (G →ᵇ 𝕜) where
  carrier := {f | ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ x, ‖f (u * x) - f x‖ < ε}
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, ← dist_eq_norm,
      ← BoundedContinuousFunction.tendsto_compContinuous_mulLeft_iff] at hf hg ⊢
    exact tendsto_mul_bounded hf hg
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, ← dist_eq_norm,
      ← BoundedContinuousFunction.tendsto_compContinuous_mulLeft_iff] at hf hg ⊢
    exact hf.add hg
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq, ← dist_eq_norm,
      ← BoundedContinuousFunction.tendsto_compContinuous_mulLeft_iff]
    exact tendsto_const_nhds

/-- The defining condition of `ucbSubalgebra 𝕜 G`. -/
@[to_additive (dont_translate := 𝕜) mem_addUcbSubalgebra_iff
  /-- The defining condition of `addUcbSubalgebra 𝕜 G`. -/]
theorem mem_ucbSubalgebra_iff {f : G →ᵇ 𝕜} :
    f ∈ ucbSubalgebra 𝕜 G ↔ ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ x, ‖f (u * x) - f x‖ < ε :=
  Iff.rfl

/-- Membership in `ucbSubalgebra 𝕜 G` says that `u ↦ f (u * ·)` tends to `f` in supremum norm as
`u → 1`. -/
@[to_additive (dont_translate := 𝕜) mem_addUcbSubalgebra_iff_tendsto
  /-- Membership in `addUcbSubalgebra 𝕜 G` says that `u ↦ f (u + ·)` tends to `f` in supremum norm
  as `u → 0`. -/]
theorem mem_ucbSubalgebra_iff_tendsto {f : G →ᵇ 𝕜} :
    f ∈ ucbSubalgebra 𝕜 G ↔
      Tendsto (fun u => f.compContinuous (ContinuousMap.mulLeft u)) (𝓝 1) (𝓝 f) := by
  simp only [mem_ucbSubalgebra_iff, ← dist_eq_norm,
    BoundedContinuousFunction.tendsto_compContinuous_mulLeft_iff]

/-- Postcomposing a function in `ucbSubalgebra 𝕜 G` with a continuous linear map `L : 𝕜 → 𝕜'`,
such as the real or imaginary part `ℂ → ℝ` or the inclusion `ℝ → ℂ`, gives a function in
`ucbSubalgebra 𝕜' G`. -/
@[to_additive (dont_translate := 𝕜 𝕜' 𝕜'') compLeftContinuousBounded_mem_addUcbSubalgebra
  /-- Postcomposing a function in `addUcbSubalgebra 𝕜 G` with a continuous linear map `L : 𝕜 → 𝕜'`,
  such as the real or imaginary part `ℂ → ℝ` or the inclusion `ℝ → ℂ`, gives a function in
  `addUcbSubalgebra 𝕜' G`. -/]
theorem compLeftContinuousBounded_mem_ucbSubalgebra {𝕜' 𝕜'' : Type*} [NormedField 𝕜']
    [NontriviallyNormedField 𝕜''] [NormedSpace 𝕜'' 𝕜] [NormedSpace 𝕜'' 𝕜'] (L : 𝕜 →L[𝕜''] 𝕜')
    {f : G →ᵇ 𝕜} (hf : f ∈ ucbSubalgebra 𝕜 G) :
    L.compLeftContinuousBounded G f ∈ ucbSubalgebra 𝕜' G :=
  mem_ucbSubalgebra_iff_tendsto.2 <|
    (((L.compLeftContinuousBounded G).continuous.tendsto f).comp
      (mem_ucbSubalgebra_iff_tendsto.1 hf)).congr fun _ =>
        L.compLeftContinuousBounded_compContinuous ..

/-- A bounded continuous function with a limit at infinity belongs to `ucbSubalgebra 𝕜 G`: by the
Heine–Cantor theorem it is uniformly continuous for the right uniformity of `G`. -/
@[to_additive (dont_translate := 𝕜) mem_addUcbSubalgebra_of_tendsto_cocompact
  /-- A bounded continuous function with a limit at infinity belongs to `addUcbSubalgebra 𝕜 G`: by
  the Heine–Cantor theorem it is uniformly continuous for the right uniformity of `G`. -/]
theorem mem_ucbSubalgebra_of_tendsto_cocompact {f : G →ᵇ 𝕜} {c : 𝕜}
    (hf : Tendsto f (cocompact G) (𝓝 c)) : f ∈ ucbSubalgebra 𝕜 G := by
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  simpa only [mem_ucbSubalgebra_iff, dist_eq_norm] using
    (uniformContinuous_rightUniformSpace_iff f).1
      (f.continuous.uniformContinuous_of_tendsto_cocompact hf)

/-- A bounded continuous function with compact support belongs to `ucbSubalgebra 𝕜 G`. -/
@[to_additive (dont_translate := 𝕜) mem_addUcbSubalgebra_of_hasCompactSupport
  /-- A bounded continuous function with compact support belongs to `addUcbSubalgebra 𝕜 G`. -/]
theorem mem_ucbSubalgebra_of_hasCompactSupport {f : G →ᵇ 𝕜} (hf : HasCompactSupport f) :
    f ∈ ucbSubalgebra 𝕜 G :=
  mem_ucbSubalgebra_of_tendsto_cocompact hf.is_zero_at_infty

variable (G) in
/-- The real bounded continuous functions `f` on `G` such that `f (u * x)` is uniformly close to
`f x` for all `u` near `1`, as a subalgebra of `G →ᵇ ℝ`. -/
@[expose, to_additive addUcb
  /-- The real bounded continuous functions `f` on `G` such that `f (u + x)` is uniformly close to
  `f x` for all `u` near `0`, as a subalgebra of `G →ᵇ ℝ`. -/, to_additive_dont_translate]
def ucb : Subalgebra ℝ (G →ᵇ ℝ) :=
  ucbSubalgebra ℝ G

variable (G) in
/-- The real Banach algebra of bounded functions on `G` that are uniformly continuous under small
left multiplication, with the supremum norm, algebra operations and order of `G →ᵇ ℝ`. -/
@[to_additive AddUCB
  /-- The real Banach algebra of bounded functions on `G` that are uniformly continuous under small
  left addition, with the supremum norm, algebra operations and order of `G →ᵇ ℝ`. -/,
  to_additive_dont_translate]
abbrev UCB : Type _ := ucb G

variable (G) in
/-- `ucb G` is the case `𝕜 = ℝ` of `ucbSubalgebra 𝕜 G`. -/
@[to_additive addUcb_eq_addUcbSubalgebra
  /-- `addUcb G` is the case `𝕜 = ℝ` of `addUcbSubalgebra 𝕜 G`. -/]
theorem ucb_eq_ucbSubalgebra : ucb G = ucbSubalgebra ℝ G :=
  rfl

/-- The defining condition of `ucb G`. -/
@[to_additive mem_addUcb_iff /-- The defining condition of `addUcb G`. -/]
theorem mem_ucb_iff {f : G →ᵇ ℝ} :
    f ∈ ucb G ↔ ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ x, |f (u * x) - f x| < ε := by
  simp only [ucb_eq_ucbSubalgebra, mem_ucbSubalgebra_iff, Real.norm_eq_abs]

/-- Membership in `ucb G` says that `u ↦ f (u * ·)` tends to `f` in supremum norm as `u → 1`. -/
@[to_additive mem_addUcb_iff_tendsto
  /-- Membership in `addUcb G` says that `u ↦ f (u + ·)` tends to `f` in supremum norm as
  `u → 0`. -/]
theorem mem_ucb_iff_tendsto {f : G →ᵇ ℝ} :
    f ∈ ucb G ↔ Tendsto (fun u => f.compContinuous (ContinuousMap.mulLeft u)) (𝓝 1) (𝓝 f) := by
  rw [ucb_eq_ucbSubalgebra, mem_ucbSubalgebra_iff_tendsto]

/-- Membership in `ucb G` is uniform continuity for the right uniformity of `G`. -/
@[to_additive mem_addUcb_iff_uniformContinuous
  /-- Membership in `addUcb G` is uniform continuity for the right uniformity of `G`. -/]
theorem mem_ucb_iff_uniformContinuous {f : G →ᵇ ℝ} :
    f ∈ ucb G ↔
      (letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
       UniformContinuous f) := by
  simp only [mem_ucb_iff, ← Real.dist_eq, uniformContinuous_rightUniformSpace_iff]

/-- A bounded continuous function with a limit at infinity belongs to `ucb G`. -/
@[to_additive mem_addUcb_of_tendsto_cocompact
  /-- A bounded continuous function with a limit at infinity belongs to `addUcb G`. -/]
theorem mem_ucb_of_tendsto_cocompact {f : G →ᵇ ℝ} {c : ℝ} (hf : Tendsto f (cocompact G) (𝓝 c)) :
    f ∈ ucb G := by
  rw [ucb_eq_ucbSubalgebra]
  exact mem_ucbSubalgebra_of_tendsto_cocompact hf

/-- A bounded continuous function with compact support belongs to `ucb G`. -/
@[to_additive mem_addUcb_of_hasCompactSupport
  /-- A bounded continuous function with compact support belongs to `addUcb G`. -/]
theorem mem_ucb_of_hasCompactSupport {f : G →ᵇ ℝ} (hf : HasCompactSupport f) : f ∈ ucb G :=
  mem_ucb_of_tendsto_cocompact hf.is_zero_at_infty

/-- `ucb G` is closed in `G →ᵇ ℝ`: a uniform limit of functions in `ucb G` lies in `ucb G`. -/
@[to_additive isClosed_addUcb
  /-- `addUcb G` is closed in `G →ᵇ ℝ`: a uniform limit of functions in `addUcb G` lies in
  `addUcb G`. -/]
theorem isClosed_ucb : IsClosed (ucb G : Set (G →ᵇ ℝ)) := by
  refine isClosed_of_closure_subset fun f hf ε hε => ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
  filter_upwards [hg (ε / 3) (by positivity)] with u hu x
  simp only [← dist_eq_norm] at hu ⊢
  calc dist (f (u * x)) (f x)
      ≤ dist (f (u * x)) (g (u * x)) + dist (g (u * x)) (g x) + dist (g x) (f x) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hfg
        · exact hu x
        · exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (by rwa [dist_comm])
    _ = ε := by ring

/-- `UCB G` is a real normed group for the supremum norm of `G →ᵇ ℝ`. This inherited instance is
restated so that typeclass search finds it directly when `UCB G` occurs inside another type, such
as the continuous dual `UCB G →L[ℝ] ℝ`; the search through `Subalgebra` and `G →ᵇ ℝ` fails
there. -/
@[to_additive instNormedAddCommGroupAddUCB
  /-- `AddUCB G` is a real normed group for the supremum norm of `G →ᵇ ℝ`. This inherited instance
  is restated so that typeclass search finds it directly when `AddUCB G` occurs inside another type,
  such as the continuous dual `AddUCB G →L[ℝ] ℝ`. -/]
instance : NormedAddCommGroup (UCB G) :=
  inferInstance

/-- `UCB G` is a real Banach space. -/
@[to_additive instCompleteSpaceAddUCB /-- `AddUCB G` is a real Banach space. -/]
instance : CompleteSpace (UCB G) :=
  isClosed_ucb.completeSpace_coe

/-- Scalar multiplication on `UCB G` scales the supremum norm: `‖c • f‖ = ‖c‖ * ‖f‖`. Typeclass
search does not derive this from the inherited normed space structure, because the norm on
`UCB G` is found through the normed ring structure of the subalgebra. -/
@[to_additive instNormSMulClassRealAddUCB
  /-- Scalar multiplication on `AddUCB G` scales the supremum norm: `‖c • f‖ = ‖c‖ * ‖f‖`. -/]
instance : NormSMulClass ℝ (UCB G) :=
  ⟨fun c f => norm_smul c (f : G →ᵇ ℝ)⟩

/-- Constant functions belong to `ucb G`. -/
@[to_additive (attr := simp) const_mem_addUcb /-- Constant functions belong to `addUcb G`. -/]
theorem const_mem_ucb (c : ℝ) : BoundedContinuousFunction.const G c ∈ ucb G :=
  fun ε hε => .of_forall fun _ _ => by simpa using hε

/-- The constant function `1` in `UCB G`. Restated explicitly (definitionally equal to the
inherited `Subalgebra` instance) so that `@[to_additive]` on statements mentioning `1 : UCB G`
keeps the multiplicative unit on `ℝ` fixed. -/
@[to_additive instOneAddUCB /-- The constant function `1` in `AddUCB G`. -/]
instance instOneUCB : One (UCB G) :=
  ⟨⟨BoundedContinuousFunction.const G 1, const_mem_ucb 1⟩⟩

/-- `ucb G` is closed under the pointwise maximum. -/
@[to_additive sup_mem_addUcb /-- `addUcb G` is closed under the pointwise maximum. -/]
theorem sup_mem_ucb {f g : G →ᵇ ℝ} (hf : f ∈ ucb G) (hg : g ∈ ucb G) : f ⊔ g ∈ ucb G := by
  rw [mem_ucb_iff_tendsto] at hf hg ⊢
  exact hf.sup_nhds hg

/-- `ucb G` is closed under the pointwise minimum. -/
@[to_additive inf_mem_addUcb /-- `addUcb G` is closed under the pointwise minimum. -/]
theorem inf_mem_ucb {f g : G →ᵇ ℝ} (hf : f ∈ ucb G) (hg : g ∈ ucb G) : f ⊓ g ∈ ucb G := by
  rw [mem_ucb_iff_tendsto] at hf hg ⊢
  exact hf.inf_nhds hg

/-- `ucb G` is closed under the pointwise absolute value. -/
@[to_additive abs_mem_addUcb /-- `addUcb G` is closed under the pointwise absolute value. -/]
theorem abs_mem_ucb {f : G →ᵇ ℝ} (hf : f ∈ ucb G) : |f| ∈ ucb G :=
  sup_mem_ucb hf (neg_mem hf)

/-- `UCB G` is a lattice for the pointwise maximum and minimum. -/
@[to_additive instLatticeAddUCB /-- `AddUCB G` is a lattice for the pointwise maximum and
minimum. -/]
instance : Lattice (UCB G) :=
  Subtype.lattice (fun _ _ => sup_mem_ucb) (fun _ _ => inf_mem_ucb)

/-- The supremum norm of `UCB G` is solid for its pointwise order, as in `G →ᵇ ℝ`. -/
@[to_additive instHasSolidNormAddUCB /-- The supremum norm of `AddUCB G` is solid for its pointwise
order, as in `G →ᵇ ℝ`. -/]
instance : HasSolidNorm (UCB G) where
  solid _ _ h := HasSolidNorm.solid (E := G →ᵇ ℝ) h

namespace UCB

@[to_additive (attr := simp, norm_cast)]
theorem coe_sup (f g : UCB G) : ((f ⊔ g : UCB G) : G →ᵇ ℝ) = (f : G →ᵇ ℝ) ⊔ (g : G →ᵇ ℝ) :=
  rfl

@[to_additive (attr := simp, norm_cast)]
theorem coe_inf (f g : UCB G) : ((f ⊓ g : UCB G) : G →ᵇ ℝ) = (f : G →ᵇ ℝ) ⊓ (g : G →ᵇ ℝ) :=
  rfl

@[to_additive (attr := simp, norm_cast)]
theorem coe_abs (f : UCB G) : ((|f| : UCB G) : G →ᵇ ℝ) = |(f : G →ᵇ ℝ)| :=
  rfl

/-- Evaluating the constant function `1` in `UCB G` at a point gives `1`. -/
-- `simp↓`: fire before `OneMemClass.coe_one` rewrites `↑1` to `1 : G →ᵇ ℝ`, which would introduce
-- `BoundedContinuousFunction.instOne` and break `@[to_additive]`.
@[to_additive (attr := simp↓) _root_.TauCeti.AddUCB.coe_one_apply
  /-- Evaluating the constant function `1` in `AddUCB G` at a point gives `1`. -/]
theorem coe_one_apply (x : G) : ((1 : UCB G) : G →ᵇ ℝ) x = 1 :=
  rfl

/-- Two elements of `UCB G` are equal when they agree at every point. -/
@[to_additive (attr := ext)
  /-- Two elements of `AddUCB G` are equal when they agree at every point. -/]
theorem ext {f g : UCB G} (h : ∀ x, (f : G →ᵇ ℝ) x = (g : G →ᵇ ℝ) x) : f = g :=
  Subtype.ext (BoundedContinuousFunction.ext h)

/-- The order on `UCB G` is the pointwise order. -/
@[to_additive /-- The order on `AddUCB G` is the pointwise order. -/]
theorem le_def {f g : UCB G} : f ≤ g ↔ ∀ x, (f : G →ᵇ ℝ) x ≤ (g : G →ᵇ ℝ) x :=
  Iff.rfl

/-- Each value of an element of `UCB G` is bounded by its supremum norm. -/
@[to_additive /-- Each value of an element of `AddUCB G` is bounded by its supremum norm. -/]
theorem abs_apply_le_norm (f : UCB G) (x : G) : |(f : G →ᵇ ℝ) x| ≤ ‖f‖ :=
  (f : G →ᵇ ℝ).norm_coe_le_norm x

/-- Every element of `UCB G` lies below the constant function with value its supremum norm. -/
@[to_additive le_norm_smul_one
  /-- Every element of `AddUCB G` lies below the constant function with value its supremum
  norm. -/]
theorem le_norm_smul_one (f : UCB G) : f ≤ ‖f‖ • 1 :=
  le_def.2 fun x => by
    have h1 : ((1 : UCB G) : G →ᵇ ℝ) x = 1 := rfl
    simpa only [SetLike.val_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h1, mul_one,
      ← AddSubgroupClass.coe_norm] using (f : G →ᵇ ℝ).apply_le_norm x

end UCB

end UCB

end TauCeti
