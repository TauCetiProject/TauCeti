/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
public import Mathlib.RingTheory.FiniteType
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Coalgebra.Convolution.Points

/-!
# Groups of points with no small subgroups

Let `G = Spec H` be an affine group of finite type over a commutative ring `k`, or more generally
let `H` be a finitely generated Hopf algebra, not necessarily commutative, over a commutative
semiring `k`. Let `E` be a normed commutative `k`-algebra whose norm satisfies `‖n • x‖ = |n| * ‖x‖`
for integers `n`, for example `ℝ`, `ℂ` or a commutative Banach algebra over one of them. This file
proves that the topological group `G(E)` has no small subgroups. For example, it follows that a
continuous homomorphism from a profinite group to `G(ℂ)` has finite image.

No embedding of `G` into a general linear group is used, so `k` need not be a field. Let
`a₁, …, aₙ` generate the `k`-algebra `H`, and let `V(g) ∈ Eⁿ` be the vector of the differences
`aᵢ(g) - aᵢ(1)`. The formula for the comultiplication gives `V(g ^ 2) = 2 V(g) + o(V(g))` as `g`
tends to `1`. So if all powers of `g` are close to `1`, then `V(g ^ 2 ^ n)` grows exponentially
unless `V(g) = 0`, that is, `g = 1`.

Finite type is needed: the product of infinitely many copies of `𝔾ₘ` has small subgroups. The norm
condition excludes nonarchimedean fields: the subgroups `1 + p ^ n ℤ_p` of `ℚ_pˣ` are arbitrarily
small.

## Main results

* `TauCeti.PointTopology.hasNoSmallSubgroups`: `G(E)` has no small subgroups.

## References

* D. Montgomery and L. Zippin, *Topological Transformation Groups*, Interscience (1955), Chapter II.
-/

public section

open Asymptotics Coalgebra Filter Topology WithConv

namespace TauCeti.PointTopology

variable {k H E : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  [NormedCommRing E] [Algebra k E]

/- Every coordinate is bounded near `1` by the coordinates in a finite set of generators, after the
values at `1` are subtracted. -/
private theorem isBigO_apply_sub {s : Set H} (hs : Algebra.adjoin k s = ⊤) [Fintype s] (x : H) :
    (fun g : WithConv (H →ₐ[k] E) ↦ g.ofConv x - algebraMap k E (counit x)) =O[𝓝 1]
      fun g ↦ fun a : s ↦ g.ofConv a - algebraMap k E (counit (a : H)) := by
  have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine isBigO_of_le _ fun g ↦ ?_
    exact norm_le_pi_norm (fun a : s ↦ g.ofConv a - algebraMap k E (counit (a : H))) ⟨x, hx⟩
  | algebraMap r => simpa using isBigO_zero _ _
  | add x y _ _ hx hy => simpa only [map_add, add_sub_add_comm] using hx.add hy
  | mul x y _ _ hx hy =>
    have hb : (fun g : WithConv (H →ₐ[k] E) ↦ g.ofConv y) =O[𝓝 1] fun _ ↦ (1 : ℝ) :=
      ((continuous_eval_ofConv y).tendsto 1).isBigO_one ℝ
    have hxy := hx.norm_right.mul hb
    simp only [mul_one] at hxy
    have h1 := hxy.add (hy.norm_right.const_mul_left (algebraMap k E (counit x)))
    refine (h1.congr_left fun g ↦ ?_).of_norm_right
    rw [map_mul, Bialgebra.counit_mul, map_mul]
    ring

/-- **Points of affine groups of finite type have no small subgroups.** Here the points have values
in a normed commutative algebra `E` with `‖n • x‖ = |n| * ‖x‖` for integers `n`, for example
`ℂ`. -/
theorem hasNoSmallSubgroups [NormSMulClass ℤ E] [Algebra.FiniteType k H] :
    HasNoSmallSubgroups (WithConv (H →ₐ[k] E)) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  let V (g : WithConv (H →ₐ[k] E)) (a : (s : Set H)) : E :=
    g.ofConv a - algebraMap k E (counit (a : H))
  have ht (x : H) : Tendsto (fun g : WithConv (H →ₐ[k] E) ↦
      g.ofConv x - algebraMap k E (counit x)) (𝓝 1) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 <| by
      rw [← AlgHom.convOne_apply (A := E)]
      exact (continuous_eval_ofConv x).tendsto 1
  -- Squaring doubles `V` to first order.
  have hsq : (fun g ↦ V (g * g) - (2 : ℤ) • V g) =o[𝓝 1] V := by
    rw [isLittleO_pi]
    intro a
    -- The error term is the sum of the products of coordinates of `g - 1`.
    refine (IsLittleO.fun_sum fun i _ ↦ ?_).congr_left fun g ↦
      (AlgHom.convMul_apply_sub_eq_sum g g (Coalgebra.Repr.arbitrary k (a : H))).symm.trans ?_
    · simpa [V] using
        (isBigO_apply_sub hs _).norm_right.mul_isLittleO ((isLittleO_one_iff ℝ).2 (ht _))
    · simp only [V, Pi.sub_apply, two_zsmul, Pi.add_apply]
      abel
  have hV : Tendsto V (𝓝 1) (𝓝 0) := tendsto_pi_nhds.2 fun a ↦ ht a
  refine .of_forall_pow_mem ⟨_, (hsq.bound (by norm_num : (0 : ℝ) < 1 / 2)).and
    (hV.eventually (Metric.ball_mem_nhds 0 one_pos)), fun g hg ↦ ?_⟩
  -- So `V` grows exponentially along `g, g ^ 2, g ^ 4, …`.
  have hgrow (n : ℕ) : 3 / 2 * ‖V (g ^ 2 ^ n)‖ ≤ ‖V (g ^ 2 ^ (n + 1))‖ := by
    have h1 := (hg (2 ^ n)).1
    rw [← pow_two, ← pow_mul, ← pow_succ] at h1
    have h2 := norm_sub_norm_le ((2 : ℤ) • V (g ^ 2 ^ n)) (V (g ^ 2 ^ (n + 1)))
    rw [norm_sub_rev, norm_smul, show ‖(2 : ℤ)‖ = 2 by simp [Int.norm_eq_abs]] at h2
    linarith
  have h0 : V g = 0 := by
    by_contra h
    have hlim := tendsto_atTop_of_geom_le (v := fun n ↦ ‖V (g ^ 2 ^ n)‖)
      (by simpa using norm_pos_iff.2 h) (by norm_num) hgrow
    obtain ⟨n, hn⟩ := (hlim.eventually_ge_atTop 1).exists
    exact hn.not_gt (by simpa using (hg (2 ^ n)).2)
  refine WithConv.ofConv_injective (AlgHom.ext_of_adjoin_eq_top hs fun a ha ↦ ?_)
  simpa [V, sub_eq_zero] using congrFun h0 ⟨a, ha⟩

end TauCeti.PointTopology
