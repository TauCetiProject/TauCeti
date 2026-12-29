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

/-!
# Groups of points with no small subgroups

Let `G = Spec H` be an affine group of finite type over a commutative ring `k`, and let `E` be a
normed commutative `k`-algebra whose norm satisfies `‖n • x‖ = |n| * ‖x‖` for integers `n`, for
example `ℝ`, `ℂ` or a commutative Banach algebra over one of them. This file proves that the
topological group `G(E)` has no small subgroups. For example, it follows that a continuous
homomorphism from a profinite group to `G(ℂ)` has finite image.

No embedding of `G` into a general linear group is used, so there is no condition on `k`. Let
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

open Asymptotics Filter Topology WithConv

namespace TauCeti.PointTopology

variable {k H E : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [NormedCommRing E]
  [Algebra k E]

/- The expansion of `x(g ^ 2) - x(1)` to second order at `g = 1`, for a coordinate `x`. It is the
identity `g * g - 1 - 2 (g - 1) = (g - 1) * (g - 1)` in the convolution algebra. -/
private theorem mul_self_apply_sub (g : WithConv (H →ₐ[k] E)) (x : H) :
    ((g * g).ofConv x - (1 : WithConv (H →ₐ[k] E)).ofConv x) -
        (2 : ℤ) • (g.ofConv x - (1 : WithConv (H →ₐ[k] E)).ofConv x) =
      ∑ i ∈ (Coalgebra.Repr.arbitrary k x).index,
        (g.ofConv ((Coalgebra.Repr.arbitrary k x).left i) -
          (1 : WithConv (H →ₐ[k] E)).ofConv ((Coalgebra.Repr.arbitrary k x).left i)) *
        (g.ofConv ((Coalgebra.Repr.arbitrary k x).right i) -
          (1 : WithConv (H →ₐ[k] E)).ofConv ((Coalgebra.Repr.arbitrary k x).right i)) := by
  have hr (a b : WithConv (H →ₐ[k] E)) : (a * b).ofConv x =
      ∑ i ∈ (Coalgebra.Repr.arbitrary k x).index,
        a.ofConv ((Coalgebra.Repr.arbitrary k x).left i) *
          b.ofConv ((Coalgebra.Repr.arbitrary k x).right i) := by
    rw [AlgHom.convMul_apply, ← (Coalgebra.Repr.arbitrary k x).eq]
    simp
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← hr, one_mul, mul_one]
  rw [two_zsmul]
  abel

/- Every coordinate is bounded near `1` by the coordinates in a finite set of generators, after the
values at `1` are subtracted. -/
private theorem isBigO_apply_sub {s : Set H} (hs : Algebra.adjoin k s = ⊤) [Fintype s] (x : H) :
    (fun g : WithConv (H →ₐ[k] E) ↦ g.ofConv x - (1 : WithConv (H →ₐ[k] E)).ofConv x) =O[𝓝 1]
      fun g ↦ fun a : s ↦ g.ofConv a - (1 : WithConv (H →ₐ[k] E)).ofConv a := by
  have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine isBigO_of_le _ fun g ↦ ?_
    exact norm_le_pi_norm (fun a : s ↦ g.ofConv a - (1 : WithConv (H →ₐ[k] E)).ofConv a) ⟨x, hx⟩
  | algebraMap r => simpa only [AlgHom.commutes, sub_self] using isBigO_zero _ _
  | add x y _ _ hx hy => simpa only [map_add, add_sub_add_comm] using hx.add hy
  | mul x y _ _ hx hy =>
    have hb : (fun g : WithConv (H →ₐ[k] E) ↦ g.ofConv y) =O[𝓝 1] fun _ ↦ (1 : ℝ) :=
      ((continuous_eval_ofConv y).tendsto 1).isBigO_one ℝ
    have hxy := hx.norm_right.mul hb
    simp only [mul_one] at hxy
    have h1 := hxy.add (hy.norm_right.const_mul_left ((1 : WithConv (H →ₐ[k] E)).ofConv x))
    refine (h1.congr_left fun g ↦ ?_).of_norm_right
    rw [map_mul, map_mul]
    ring

/-- **Points of affine groups of finite type have no small subgroups.** Here the points have values
in a normed commutative algebra `E` with `‖n • x‖ = |n| * ‖x‖` for integers `n`, for example
`ℂ`. -/
theorem hasNoSmallSubgroups [NormSMulClass ℤ E] [Algebra.FiniteType k H] :
    HasNoSmallSubgroups (WithConv (H →ₐ[k] E)) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  let V (g : WithConv (H →ₐ[k] E)) (a : (s : Set H)) : E :=
    g.ofConv a - (1 : WithConv (H →ₐ[k] E)).ofConv a
  -- Squaring doubles `V` to first order.
  have hsq : (fun g ↦ V (g * g) - (2 : ℤ) • V g) =o[𝓝 1] V := by
    rw [isLittleO_pi]
    intro a
    simp only [V, Pi.sub_apply, Pi.smul_apply, mul_self_apply_sub]
    refine IsLittleO.fun_sum fun i _ ↦ ?_
    have ho : (fun g : WithConv (H →ₐ[k] E) ↦
        g.ofConv ((Coalgebra.Repr.arbitrary k (a : H)).right i) -
          (1 : WithConv (H →ₐ[k] E)).ofConv ((Coalgebra.Repr.arbitrary k (a : H)).right i))
        =o[𝓝 1] fun _ ↦ (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 ((continuous_eval_ofConv _).tendsto 1))
    simpa using ((isBigO_apply_sub hs _).norm_right.mul_isLittleO ho)
  have hV : Tendsto V (𝓝 1) (𝓝 0) := tendsto_pi_nhds.2 fun a ↦
    tendsto_sub_nhds_zero_iff.2 ((continuous_eval_ofConv _).tendsto 1)
  refine .of_forall_pow_mem ⟨_, (hsq.bound (by norm_num : (0 : ℝ) < 1 / 2)).and
    (hV.eventually (Metric.ball_mem_nhds 0 one_pos)), fun g hg ↦ ?_⟩
  -- So `V` grows exponentially along `g, g ^ 2, g ^ 4, …`.
  have hgrow (n : ℕ) : (3 / 2 : ℝ) ^ n * ‖V g‖ ≤ ‖V (g ^ 2 ^ n)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (hg (2 ^ n)).1
      rw [← pow_two, ← pow_mul, ← pow_succ] at h1
      have h2 := norm_sub_norm_le ((2 : ℤ) • V (g ^ 2 ^ n)) (V (g ^ 2 ^ (n + 1)))
      rw [norm_sub_rev, norm_smul, show ‖(2 : ℤ)‖ = 2 by simp [Int.norm_eq_abs]] at h2
      rw [pow_succ (3 / 2 : ℝ)]
      linarith
  have h0 : V g = 0 := by
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖V g‖⁻¹) (by norm_num : (1 : ℝ) < 3 / 2)
    have h1 : ‖V (g ^ 2 ^ n)‖ < 1 := by simpa using (hg (2 ^ n)).2
    have h2 := (inv_lt_iff_one_lt_mul₀ (norm_pos_iff.2 h)).1 hn
    linarith [hgrow n]
  refine WithConv.ofConv_injective (AlgHom.ext_of_adjoin_eq_top hs fun a ha ↦ ?_)
  exact sub_eq_zero.1 (congrFun h0 ⟨a, ha⟩)

end TauCeti.PointTopology
