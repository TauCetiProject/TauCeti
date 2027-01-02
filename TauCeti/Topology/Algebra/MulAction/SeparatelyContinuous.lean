/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.Algebra.Group.Compact
import TauCeti.Topology.Baire.Namioka

/-!
# Ellis's theorem on separately continuous actions and multiplications

Let a group `G` with a locally compact `R₁` topology and continuous right translations act on a
locally compact `R₁` space `Y` so that `g • y` is continuous in `g` and in `y` separately. Ellis's
theorem says that the action is then jointly continuous. In particular, separately continuous
multiplication on a locally compact Hausdorff group is jointly continuous, and a compact Hausdorff
group with separately continuous multiplication is a topological group. This is how compact groups
are recognised inside compact semigroups, such as compactifications of a group, whose
multiplication is only separately continuous.

The proof tests joint continuity on the functions `(g, y) ↦ φ (g • y)` with `φ` continuous,
real-valued and of compact support. Such a function extends by zero to a separately continuous
function on the product of `G` and the one-point compactification of `Y`. For each such `φ`,
Namioka's theorem gives a point `a` of `G`, depending on `φ`, such that this function is continuous
at `(a, y)` for all `y`, and `g • y = (g * (g₀⁻¹ * a)) • (a⁻¹ * g₀) • y` moves this point to an
arbitrary `g₀`.

## Main results

* `ContinuousSMul.of_continuous_smul_const`: a separately continuous action of a locally compact
  `R₁` group with continuous right translations on a locally compact `R₁` space is jointly
  continuous.
* `ContinuousMul.of_separatelyContinuousMul`: separately continuous multiplication on a
  locally compact `R₁` group is jointly continuous.
* `IsTopologicalGroup.of_separatelyContinuousMul`: a compact Hausdorff group with separately
  continuous multiplication is a topological group.

## References

* R. Ellis, *Locally compact transformation groups*, Duke Math. J. 24 (1957) 119–125.
* I. Namioka, *Separate continuity and joint continuity*, Pacific J. Math. 51 (1974) 515–531.
-/

public section

open Filter Set Topology

/-- **Ellis's theorem** for actions. Let `G` be a group with a locally compact `R₁` topology whose
right translations are continuous, acting on a locally compact `R₁` space `Y`. If `g • y` is
continuous in `g` and in `y` separately, then it is jointly continuous. -/
@[to_additive /-- **Ellis's theorem** for additive actions. Let `G` be an additive group with a
locally compact `R₁` topology whose right translations are continuous, acting on a locally
compact `R₁` space `Y`. If `g +ᵥ y` is continuous in `g` and in `y` separately, then it is jointly
continuous. -/]
theorem ContinuousSMul.of_continuous_smul_const {G Y : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul Gᵐᵒᵖ G] [R1Space G] [LocallyCompactSpace G] [TopologicalSpace Y]
    [LocallyCompactSpace Y] [R1Space Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (h : ∀ y : Y, Continuous fun g : G ↦ g • y) : ContinuousSMul G Y := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨g₀, y₀⟩ ↦ ?_⟩
  -- It suffices to test continuity against continuous real functions `φ` of compact support.
  suffices H : ∀ φ : Y → ℝ, Continuous φ → HasCompactSupport φ →
      ContinuousAt (fun p : G × Y ↦ φ (p.1 • p.2)) (g₀, y₀) by
    refine tendsto_nhds.2 fun O hO hmem ↦ ?_
    obtain ⟨φ, h₁, h₀, hφ, -⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_singleton (x := g₀ • y₀)) hO.isClosed_compl
      (disjoint_compl_right_iff_subset.2 (singleton_subset_iff.2 hmem))
    filter_upwards [(H φ φ.continuous hφ).eventually_const_lt
      (u := 0) (by simp [h₁ (mem_singleton _)])] with p hp
    by_contra hpO
    exact hp.ne' (h₀ hpO)
  intro φ hφ hφc
  have hzero (g : G) : Tendsto (fun y ↦ φ (g • y)) (coclosedCompact Y) (𝓝 0) :=
    tendsto_const_nhds.congr' <| EventuallyEq.symm <|
      hasCompactSupport_iff_eventuallyEq.1 (hφc.comp_homeomorph (Homeomorph.smul g))
  -- Extend by zero to the one-point compactification of `Y` and apply Namioka's theorem there.
  obtain ⟨A, -, hA, hAc⟩ := TauCeti.exists_isGδ_dense_forall_continuousAt
    (f := fun p : G × OnePoint Y ↦ p.2.elim 0 fun y ↦ φ (p.1 • y))
    (fun y ↦ by
      induction y using OnePoint.rec with
      | infty => simpa using continuous_const
      | coe y => simpa [Function.comp_def] using hφ.comp (h y))
    (fun g ↦ (OnePoint.continuous_iff _).2 ⟨hzero g, hφ.comp (continuous_const_smul g)⟩)
  obtain ⟨a, ha⟩ := hA.nonempty
  have hφa (y : Y) : ContinuousAt (fun p : G × Y ↦ φ (p.1 • p.2)) (a, y) := by
    simpa [Function.comp_def] using (hAc a ha y).comp (x := (a, y))
      (f := Prod.map id ((↑) : Y → OnePoint Y))
      (continuous_id.prodMap OnePoint.continuous_coe).continuousAt
  -- Translate the point `a` of joint continuity to `g₀`.
  let T (p : G × Y) : G × Y := (MulOpposite.op (g₀⁻¹ * a) • p.1, (a⁻¹ * g₀) • p.2)
  have hT : ContinuousAt T (g₀, y₀) := by fun_prop
  have hT₀ : T (g₀, y₀) = (a, (a⁻¹ * g₀) • y₀) := by simp [T]
  have hcomp : (fun p : G × Y ↦ φ (p.1 • p.2)) = (fun p : G × Y ↦ φ (p.1 • p.2)) ∘ T := by
    funext p
    simp [T, smul_smul, mul_assoc]
  rw [hcomp]
  exact ContinuousAt.comp (hT₀ ▸ hφa _) hT

/-- **Ellis's theorem**: on a group with a locally compact `R₁` topology, in particular a locally
compact Hausdorff one, separately continuous multiplication is jointly continuous. -/
@[to_additive /-- **Ellis's theorem**: on an additive group with a locally compact `R₁`
topology, in particular a locally compact Hausdorff one, separately continuous addition is jointly
continuous. -/]
theorem ContinuousMul.of_separatelyContinuousMul (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] [R1Space G] : ContinuousMul G := by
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
