/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Polynomial.Eval.OnSet
import TauCeti.Topology.ContinuousMap.CompactConvergence.StoneWeierstrass

/-!
# Polynomial functions under compact convergence

The real polynomial functions approximate every continuous restriction to a compact subset
of the real line (`TauCeti.denseOnCompacts_polynomial_eval`). The coordinate polynomial separates
points of `ℝ`, so density follows from `TauCeti.denseOnCompacts_of_separatesPoints`.

Over `ℝ` or `ℂ`, the polynomial functions of bounded degree form a closed subspace for uniform
convergence on compact sets (`TauCeti.closureOnCompacts_eval_degreeLT`), because on every closed
ball they form a finite-dimensional subspace and a polynomial is uniquely determined by its values
on the unit ball.

## Main results

* `TauCeti.denseOnCompacts_polynomial_eval`: real polynomial functions are dense on compact sets of
  `ℝ`.
* `TauCeti.closureOnCompacts_eval_degreeLT`: polynomial functions of degree `< k` over `ℝ` or `ℂ`
  are closed under uniform convergence on compact sets.
-/

public section

open Filter
open scoped Polynomial

namespace TauCeti

/-- Real polynomial functions are dense on compact sets of the real line. -/
theorem denseOnCompacts_polynomial_eval :
    DenseOnCompacts (Set.range (fun p : ℝ[X] => fun x => p.eval x)) := by
  let A : Subalgebra ℝ C(ℝ, ℝ) := (Polynomial.toContinuousMapAlgHom (R := ℝ)).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨_, ⟨_, AlgHom.mem_range_self _ (Polynomial.X : ℝ[X]), rfl⟩, ?_⟩
    simpa using hxy
  have himg : ((fun g : C(ℝ, ℝ) => (g : ℝ → ℝ)) '' (A : Set C(ℝ, ℝ))) =
      Set.range (fun p : ℝ[X] => fun x => p.eval x) := by
    dsimp only [A]
    rw [AlgHom.coe_range, ← Set.range_comp]
    exact congrArg Set.range (funext fun p => funext fun x => by simp)
  simpa only [himg] using denseOnCompacts_of_separatesPoints hsep

/-- A function in the compact-convergence closure of polynomials of degree `< k` agrees with a
polynomial of degree `< k` on each closed ball about `0`. -/
private theorem exists_mem_degreeLT_eqOn_closedBall {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {f : 𝕜 → 𝕜}
    (hf : f ∈ closureOnCompacts
      {g : 𝕜 → 𝕜 | ∃ p ∈ Polynomial.degreeLT 𝕜 k, g = fun t => p.eval t})
    (R : ℝ) :
    ∃ p ∈ Polynomial.degreeLT 𝕜 k, ∀ t ∈ Metric.closedBall (0 : 𝕜) R, f t = p.eval t := by
  let K : Set 𝕜 := Metric.closedBall 0 R
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hex (n : ℕ) : ∃ p ∈ Polynomial.degreeLT 𝕜 k,
      ∀ t ∈ K, dist (f t) (p.eval t) < 1 / (n + 1 : ℝ) := by
    obtain ⟨g, ⟨p, hp, rfl⟩, hgf⟩ :=
      mem_closureOnCompacts_iff.mp hf hK (Nat.one_div_pos_of_nat (n := n))
    exact ⟨p, hp, hgf⟩
  choose p hp hpf using hex
  have htend : TendstoUniformlyOn (fun n t => (p n).eval t) f atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn t ht
    refine (hpf n t ht).trans_le ?_
    calc (1 / (n + 1 : ℝ)) ≤ 1 / (N + 1 : ℝ) := by gcongr
      _ ≤ ε := hN.le
  have hfK : ContinuousOn f K :=
    htend.continuousOn (Frequently.of_forall fun n => (p n).continuous.continuousOn)
  let fK : C(K, 𝕜) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hfK⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Submodule 𝕜 C(K, 𝕜) :=
    (Polynomial.degreeLT 𝕜 k).map (Polynomial.toContinuousMapOnAlgHom K).toLinearMap
  have hS : IsClosed (S : Set C(K, 𝕜)) := Submodule.isClosed_of_finiteDimensional S
  have hconv : Tendsto (fun n => (p n).toContinuousMapOn K) atTop (nhds fK) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    convert tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp htend
    · simp
    · ext; simp [fK]
  have hfKS : fK ∈ S := hS.mem_of_tendsto hconv (Eventually.of_forall fun n => ⟨p n, hp n, rfl⟩)
  obtain ⟨q, hq, hqf⟩ := hfKS
  refine ⟨q, hq, fun t ht => ?_⟩
  simpa [fK] using (congrFun (congrArg DFunLike.coe hqf) ⟨t, ht⟩).symm

/-- Polynomial functions of degree strictly less than `k` over `ℝ` or `ℂ` are closed under
uniform convergence on compact sets. -/
theorem closureOnCompacts_eval_degreeLT {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    closureOnCompacts {f : 𝕜 → 𝕜 | ∃ p ∈ Polynomial.degreeLT 𝕜 k, f = fun t => p.eval t} =
      {f : 𝕜 → 𝕜 | ∃ p ∈ Polynomial.degreeLT 𝕜 k, f = fun t => p.eval t} := by
  refine Set.Subset.antisymm (fun f hf => ?_) (subset_closureOnCompacts _)
  let K₁ : Set 𝕜 := Metric.closedBall 0 1
  obtain ⟨p₁, hp₁, hf₁⟩ := exists_mem_degreeLT_eqOn_closedBall hf 1
  have hK₁ : K₁.Infinite := by
    refine ((Set.Icc_infinite zero_lt_one).image RCLike.ofReal_injective.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    simp [K₁, Metric.mem_closedBall, abs_of_nonneg ht.1, ht.2]
  refine ⟨p₁, hp₁, funext fun x => ?_⟩
  obtain ⟨p, _, hfp⟩ := exists_mem_degreeLT_eqOn_closedBall hf (max 1 ‖x‖)
  have hsub : K₁ ⊆ Metric.closedBall (0 : 𝕜) (max 1 ‖x‖) :=
    Metric.closedBall_subset_closedBall (le_max_left 1 ‖x‖)
  have heq : p = p₁ := by
    apply Polynomial.evalOn_injective hK₁
    ext ⟨t, ht⟩
    simp only [Polynomial.evalOn_apply]
    rw [← hfp t (hsub ht), ← hf₁ t ht]
  rw [← heq]
  exact hfp x (by simp [Metric.mem_closedBall])

end TauCeti
