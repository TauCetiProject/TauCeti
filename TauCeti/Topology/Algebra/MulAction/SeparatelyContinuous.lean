/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Topology.Algebra.Group.Compact
import TauCeti.Topology.Baire.Namioka

/-!
# Ellis's theorem on separately continuous actions and multiplications

Let a group `G` with a locally compact topology act on a compact space `Y` so that `g • y` is
continuous in `g` and in `y` separately. Ellis's theorem says that the action is then jointly
continuous. In particular, separately continuous multiplication on a compact Hausdorff group is
jointly continuous, and the group is a topological group. This is how compact groups are recognised
inside compact semigroups, such as compactifications of a group, whose multiplication is only
separately continuous.

The proof tests joint continuity on the functions `(g, y) ↦ φ (g • y)` with `φ` continuous and
real-valued. By Namioka's theorem there is a point `a` of `G` such that each of them is continuous
at `(a, y)` for all `y`, and `g • y = (g * (g₀⁻¹ * a)) • (a⁻¹ * g₀) • y` moves this point to an
arbitrary `g₀`.

## Main results

* `ContinuousSMul.of_continuous_smul_const`: a separately continuous action of a locally compact
  group with continuous right translations on a compact `R₁` space is jointly continuous.
* `ContinuousMul.of_separatelyContinuousMul`: separately continuous multiplication on a compact
  `R₁` group is jointly continuous.
* `IsTopologicalGroup.of_separatelyContinuousMul`: a compact Hausdorff group with separately
  continuous multiplication is a topological group.

## References

* R. Ellis, *Locally compact transformation groups*, Duke Math. J. 24 (1957) 119–125.
* I. Namioka, *Separate continuity and joint continuity*, Pacific J. Math. 51 (1974) 515–531.
-/

public section

open Filter Set Topology

/-- **Ellis's theorem** for actions. Let `G` be a group with a locally compact `R₁` topology whose
right translations are continuous, acting on a compact `R₁` space `Y`. If `g • y` is continuous in
`g` and in `y` separately, then it is jointly continuous. -/
@[to_additive /-- **Ellis's theorem** for additive actions. Let `G` be an additive group with a
locally compact `R₁` topology whose right translations are continuous, acting on a compact `R₁`
space `Y`. If `g +ᵥ y` is continuous in `g` and in `y` separately, then it is jointly
continuous. -/]
theorem ContinuousSMul.of_continuous_smul_const {G Y : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul Gᵐᵒᵖ G] [R1Space G] [LocallyCompactSpace G] [TopologicalSpace Y]
    [CompactSpace Y] [R1Space Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (h : ∀ y : Y, Continuous fun g : G ↦ g • y) : ContinuousSMul G Y := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨g₀, y₀⟩ ↦ ?_⟩
  -- It suffices to test continuity against continuous real functions `φ`.
  suffices H : ∀ φ : Y → ℝ, Continuous φ →
      ContinuousAt (fun p : G × Y ↦ φ (p.1 • p.2)) (g₀, y₀) by
    refine tendsto_nhds.2 fun O hO hmem ↦ ?_
    obtain ⟨φ, hφ, h₀, h₁⟩ := CompletelyRegularSpace.completely_regular (g₀ • y₀) Oᶜ
      hO.isClosed_compl (notMem_compl_iff.2 hmem)
    filter_upwards [(H (fun y ↦ φ y) (continuous_subtypeVal.comp hφ)).eventually_lt_const
      (u := 1) (by simp [h₀])] with p hp
    by_contra hpO
    simp [h₁ hpO] at hp
  intro φ hφ
  obtain ⟨A, -, hA, hAc⟩ := exists_isGδ_dense_forall_continuousAt
    (f := fun p : G × Y ↦ φ (p.1 • p.2)) (fun y ↦ hφ.comp (h y))
    (fun g ↦ hφ.comp (continuous_const_smul g))
  obtain ⟨a, ha⟩ := hA.nonempty
  -- Translate the point `a` of joint continuity to `g₀`.
  let T (p : G × Y) : G × Y := (MulOpposite.op (g₀⁻¹ * a) • p.1, (a⁻¹ * g₀) • p.2)
  have hT : ContinuousAt T (g₀, y₀) := by fun_prop
  have hT₀ : T (g₀, y₀) = (a, (a⁻¹ * g₀) • y₀) := by simp [T]
  have hcomp : (fun p : G × Y ↦ φ (p.1 • p.2)) = (fun p : G × Y ↦ φ (p.1 • p.2)) ∘ T := by
    funext p
    simp [T, smul_smul, mul_assoc]
  rw [hcomp]
  exact ContinuousAt.comp (hT₀ ▸ hAc a ha _) hT

/-- **Ellis's theorem**: on a group with a compact `R₁` topology, in particular a compact Hausdorff
one, separately continuous multiplication is jointly continuous. -/
@[to_additive /-- **Ellis's theorem**: on an additive group with a compact `R₁` topology, in
particular a compact Hausdorff one, separately continuous addition is jointly continuous. -/]
theorem ContinuousMul.of_separatelyContinuousMul (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [R1Space G] : ContinuousMul G := by
  have : ContinuousSMul G G := .of_continuous_smul_const fun y ↦ continuous_id.mul_const y
  exact ⟨by simpa only [smul_eq_mul] using continuous_smul (M := G) (X := G)⟩

/-- **Ellis's theorem**: a compact Hausdorff group with separately continuous multiplication is a
topological group. -/
@[to_additive /-- **Ellis's theorem**: a compact Hausdorff additive group with separately
continuous addition is a topological additive group. -/]
theorem IsTopologicalGroup.of_separatelyContinuousMul (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [T2Space G] : IsTopologicalGroup G :=
  have := ContinuousMul.of_separatelyContinuousMul G
  .of_compactSpace G
