/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.SetTheory.Cardinal.ENNReal
import TauCeti.Algebra.BigOperators.FiberCard
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Constant terms of Hecke functions and of invariant kernels

Let `K` and `H` be subgroups of a group `G`, and let `f` be a Hecke function of level `K` with
values in a commutative semiring `A`. The *constant term* of `f` along `H` at `g : G` is the finite
sum `∑ f(g n)` over `n ∈ H ⧸ (K ∩ H)`. This file reduces a relation `a S(g) = b S(g')` with natural
coefficients between two constant terms of `f` to the same relation for all `G`-invariant kernels
`κ` on `G ⧸ K` with values in `ℝ≥0∞`, whose constant terms are the sums of `κ(x₀, g x)` over the
`H`-orbit of the base point `x₀`.

The point is that the values of `f` are arbitrary, while sums in `ℝ≥0∞` can be compared by
analytic means. For each value `c` of `f`, the indicator function of `f(x⁻¹ y) = c` is an invariant
kernel, and its constant terms count the cosets `n` with `f(g n) = c`.

Suppose that the left cosets of `K` are indexed by pairs of an index `i` and a coset `n` of `K ∩ H`
in `H`, through `t i * n` for elements `t i` of `G`. The Iwasawa decomposition of a reductive group
gives such an indexing, with `H` the unipotent radical of a Borel subgroup and `t i` in a maximal
torus. Then a sum over `G ⧸ K` is a sum over `i` of constant terms along `H`.

## Main results

* `Subgroup.HeckeFunctionAlgebra.natCast_mul_finsum_apply_mul_out_eq`: a relation `a S(g) = b S(g')`
  with natural coefficients that holds for the constant terms of all invariant kernels holds for the
  constant terms of `f`.
* `Subgroup.HeckeFunctionAlgebra.finsum_mul_eq_finsum_finsum_mul`: the sum over `G ⧸ K` of `f` times
  a function that depends only on `i` on the cosets of `t i * n` is a sum over `i` of constant
  terms.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*,
  Publ. Math. IHÉS 18 (1963).
-/

public section

open MulAction TauCeti
open scoped ENNReal

namespace Subgroup.HeckeFunctionAlgebra

variable {G A : Type*} [Group G] [CommSemiring A] {K : Subgroup G}

local notation "x₀" => (QuotientGroup.mk (1 : G) : G ⧸ K)

/-- The number of cosets `n` of `K ∩ H` in `H` at which `f (g n)` has the value `c` is a constant
term of an invariant kernel. -/
private theorem natCast_card_eq_tsum_kernel (f : K.HeckeFunctionAlgebra A) (H : Subgroup G) (g : G)
    (c : A) [DecidableEq A] :
    (ENat.card {n : H ⧸ K.subgroupOf H // f (g * (n.out : G)) = c} : ℝ≥0∞) =
      ∑' x : orbit H x₀, if f ((x₀).out⁻¹ * (g • (x : G ⧸ K)).out) = c then 1 else 0 := by
  have hstab : K.subgroupOf H = stabilizer H x₀ := by
    rw [← stabilizer_subgroupOf, stabilizer_quotient]
  let e : H ⧸ K.subgroupOf H ≃ orbit H x₀ :=
    (Subgroup.quotientEquivOfEq hstab).trans (orbitEquivQuotientStabilizer _ x₀).symm
  have he (n : H ⧸ K.subgroupOf H) : (e n : G ⧸ K) = ((n.out : G) : G ⧸ K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' n]
    simp only [e, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
      orbitEquivQuotientStabilizer_symm_apply]
    simp [Subgroup.smul_def]
  rw [← e.tsum_eq]
  refine (ENNReal.tsum_indicator_one {n : H ⧸ K.subgroupOf H |
    f (g * (n.out : G)) = c}).symm.trans (tsum_congr fun n ↦ ?_)
  rw [f.isHeckeFunction.apply_out_inv_mul, he, MulAction.Quotient.smul_mk, inv_one, one_mul,
    f.apply_out, smul_eq_mul]
  simp [Set.indicator_apply]

/-- **Relations between constant terms are tested on invariant kernels.** Let `a` and `b` be natural
numbers and `g, g' : G`. If `a ∑ κ(x₀, g x) = b ∑ κ(x₀, g' x)`, the sums over the `H`-orbit of the
base point `x₀`, for every `G`-invariant kernel `κ` on `G ⧸ K` with values in `ℝ≥0∞`, then
`a ∑ f(g n) = b ∑ f(g' n)`, the sums over `n ∈ H ⧸ (K ∩ H)`, for every Hecke function `f` of level
`K` with values in a commutative semiring. -/
theorem natCast_mul_finsum_apply_mul_out_eq (f : K.HeckeFunctionAlgebra A) (H : Subgroup G)
    {g g' : G} {a b : ℕ}
    (h : ∀ κ : G ⧸ K → G ⧸ K → ℝ≥0∞, (∀ (g : G) x y, κ (g • x) (g • y) = κ x y) →
      (a : ℝ≥0∞) * ∑' x : orbit H x₀, κ x₀ (g • (x : G ⧸ K)) =
        b * ∑' x : orbit H x₀, κ x₀ (g' • (x : G ⧸ K))) :
    (a : A) * ∑ᶠ n : H ⧸ K.subgroupOf H, f (g * (n.out : G)) =
      b * ∑ᶠ n : H ⧸ K.subgroupOf H, f (g' * (n.out : G)) := by
  classical
  have hcard (c : A) : a * Nat.card {n : H ⧸ K.subgroupOf H // f (g * (n.out : G)) = c} =
      b * Nat.card {n : H ⧸ K.subgroupOf H // f (g' * (n.out : G)) = c} := by
    have key := h (fun x y ↦ if f (x.out⁻¹ * y.out) = c then 1 else 0) fun g x y ↦ by
      rw [f.isHeckeFunction.apply_smul_out_inv_mul_smul_out]
    rw [← natCast_card_eq_tsum_kernel, ← natCast_card_eq_tsum_kernel] at key
    -- pass from `ENat.card` to `Nat.card`
    replace key := congrArg ENNReal.toReal key
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_enatCard] at key
    exact_mod_cast key
  have h1 := f.finite_support_apply_mul_out H g
  have h2 := f.finite_support_apply_mul_out H g'
  let S : Finset A := h1.toFinset.image (fun n ↦ f (g * (n.out : G))) ∪
    h2.toFinset.image fun n ↦ f (g' * (n.out : G))
  refine (congrArg _ (finsum_comp_eq_sum_natCard_smul _ id h1 S fun n hn ↦ Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (h1.mem_toFinset.2 hn)))).trans (Eq.trans ?_ (congrArg _
      (finsum_comp_eq_sum_natCard_smul _ id h2 S fun n hn ↦ Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (h2.mem_toFinset.2 hn)))).symm)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have := congrArg (Nat.cast (R := A)) (hcard c)
  push_cast at this
  rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, this]

/-- **Summation of a Hecke function through its constant terms.** Let the left cosets of `K` be
indexed by pairs of an index `i` and a coset `n` of `K ∩ H` in `H`, through `t i * n`, and let `w`
be a function on `G` with the value `c i` on `t i H K`. The sum of `f * w` over the left cosets of
`K` is the sum over `i` of `c i` times the constant term of `f` along `H` at `t i`. -/
theorem finsum_mul_eq_finsum_finsum_mul (f : K.HeckeFunctionAlgebra A) {H : Subgroup G} {ι : Type*}
    {t : ι → G} (ht : Function.Bijective fun p : ι × (H ⧸ K.subgroupOf H) ↦
      ((t p.1 * (p.2.out : G) : G) : G ⧸ K)) {w : G → A} {c : ι → A}
    (hw : ∀ i, ∀ n ∈ H, ∀ k ∈ K, w (t i * n * k) = c i) :
    ∑ᶠ q : G ⧸ K, f q.out * w q.out =
      ∑ᶠ i, (∑ᶠ n : H ⧸ K.subgroupOf H, f (t i * (n.out : G))) * c i := by
  have hfin : (Function.support fun q : G ⧸ K ↦ f q.out * w q.out).Finite :=
    f.isHeckeFunction.finite_support.subset fun q hq ↦ left_ne_zero_of_mul hq
  rw [← finsum_comp _ ht, finsum_curry _ (hfin.preimage ht.injective.injOn)]
  refine finsum_congr fun i ↦ ?_
  rw [finsum_mul' _ _ (f.finite_support_apply_mul_out _ _)]
  refine finsum_congr fun n ↦ ?_
  obtain ⟨⟨k, hk⟩, hq⟩ := QuotientGroup.mk_out_eq_mul K (t i * (n.out : G))
  dsimp only
  rw [hq, hw i _ n.out.property k hk, f.isHeckeFunction.mul_right _ hk]

end Subgroup.HeckeFunctionAlgebra
