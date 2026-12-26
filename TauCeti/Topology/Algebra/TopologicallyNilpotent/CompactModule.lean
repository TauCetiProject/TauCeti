/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Algebra.Module.LinearMap.InverseLimit

/-!
# Power series in a topologically nilpotent scalar on a compact module

Let `a` be a topologically nilpotent element of a topological semiring `R`, and let `M` be a
compact topological `R`-module. By compactness `aⁿ • m` tends to `0` *uniformly* in `m ∈ M`.
Hence every series `∑ aⁿ • mₙ` with coefficients in `M` converges, with no growth or integrality
condition on the coefficients, and if the `mₙ` depend continuously on a parameter then so does the
sum. The main example is a compact `ℤ_p`-module with `a = p`.

Compactness cannot be weakened to completeness: `ℚ_p` is a complete `ℤ_p`-module, and
`∑ pⁿ • p⁻ⁿ` diverges.

## Main results

* `IsTopologicallyNilpotent.eventually_forall_pow_smul_mem`: `aⁿ • K` lies in any given
  neighbourhood of `0` for large `n`, for `K` a compact subset of a topological module.
* `IsTopologicallyNilpotent.summableUniformly_pow_smul`,
  `IsTopologicallyNilpotent.summable_pow_smul`: convergence of `∑ aⁿ • mₙ`.
* `IsTopologicallyNilpotent.continuous_tsum_pow_smul`: continuity of the sum in a parameter.
* `IsTopologicallyNilpotent.tsum_pow_smul_eq_add`: splitting off the constant term.
* `IsTopologicallyNilpotent.eq_zero_of_forall_exists_eq_pow_smul`: in a `T1` compact module only
  `0` is divisible by every power of `a`.
* `IsTopologicallyNilpotent.exists_continuous_map_eq`: a system `cₙ - a • cₙ₊₁ = δ bₙ` with
  continuous `bₙ` has `c₀ = δ β` for a continuous `β`.
-/

public section

open Filter Topology

namespace IsTopologicallyNilpotent

/-- **Powers of a topologically nilpotent scalar shrink compact sets uniformly**: if `K` is a
compact subset of a topological module, then `aⁿ • K` lies in a given neighbourhood of `0` for all
large `n`. -/
theorem eventually_forall_pow_smul_mem {R M : Type*} [MonoidWithZero R] [TopologicalSpace R]
    [Zero M] [MulActionWithZero R M] [TopologicalSpace M] [ContinuousSMul R M] {a : R}
    (ha : IsTopologicallyNilpotent a) {K : Set M} (hK : IsCompact K) {U : Set M}
    (hU : U ∈ 𝓝 (0 : M)) : ∀ᶠ n in atTop, ∀ m ∈ K, a ^ n • m ∈ U :=
  Tendsto.eventually (p := fun r : R ↦ ∀ m ∈ K, r • m ∈ U) ha <|
    hK.eventually_forall_of_forall_eventually fun m _ ↦
      (continuous_smul.tendsto ((0 : R), m)).eventually (by rwa [zero_smul])

/-- **Divisibility by all powers.** In a compact `T1` topological module, only `0` is divisible by
every power of a topologically nilpotent scalar. -/
theorem eq_zero_of_forall_exists_eq_pow_smul {R M : Type*} [MonoidWithZero R] [TopologicalSpace R]
    [Zero M] [MulActionWithZero R M] [TopologicalSpace M] [ContinuousSMul R M] [CompactSpace M]
    [T1Space M] {a : R} (ha : IsTopologicallyNilpotent a) {m : M}
    (h : ∀ n, ∃ y : M, m = a ^ n • y) : m = 0 := by
  by_contra hm
  obtain ⟨n, hn⟩ := (ha.eventually_forall_pow_smul_mem isCompact_univ
    (isOpen_compl_singleton.mem_nhds (Ne.symm hm))).exists
  obtain ⟨y, hy⟩ := h n
  exact hn y (Set.mem_univ y) hy.symm

variable {R M X : Type*} [Semiring R] [TopologicalSpace R] [AddCommGroup M] [Module R M] {a : R}

/-- **Uniform convergence of `∑ aⁿ • fₙ`** for a topologically nilpotent scalar `a` and arbitrary
functions `fₙ` with values in a compact module. -/
theorem summableUniformly_pow_smul [UniformSpace M] [IsUniformAddGroup M] [ContinuousSMul R M]
    [CompactSpace M] (ha : IsTopologicallyNilpotent a) (f : ℕ → X → M) :
    SummableUniformly fun n x ↦ a ^ n • f n x := by
  refine summable_iff_vanishing.2 fun e he ↦ ?_
  obtain ⟨U, hU, hUe⟩ := UniformFun.hasBasis_nhds_zero.mem_iff.1 he
  obtain ⟨N, hN⟩ := (ha.eventually_forall_pow_smul_mem isCompact_univ hU).exists
  refine ⟨Finset.range N, fun t ht ↦ hUe fun x ↦ ?_⟩
  -- A finite partial sum over indices `n ≥ N` is `a ^ N` times an element of `M`.
  have : ∑ n ∈ t, a ^ n • f n x = a ^ N • ∑ n ∈ t, a ^ (n - N) • f n x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (by simpa using Finset.disjoint_left.1 ht hn)]
  -- `UniformFun X M` is a type synonym of `X → M`; `toFun` makes the evaluation at `x` explicit.
  change UniformFun.toFun (∑ n ∈ t, UniformFun.ofFun fun x ↦ a ^ n • f n x) x ∈ U
  rw [← UniformFun.ofFun_sum, UniformFun.toFun_ofFun, Finset.sum_apply, this]
  exact hN _ (Set.mem_univ _)

variable [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul R M] [CompactSpace M]

/-- **Every series `∑ aⁿ • mₙ` converges** when `a` is topologically nilpotent and the `mₙ` lie in
a compact module. -/
theorem summable_pow_smul (ha : IsTopologicallyNilpotent a) (m : ℕ → M) :
    Summable fun n ↦ a ^ n • m n := by
  let := IsTopologicalAddGroup.rightUniformSpace M
  have := isUniformAddGroup_of_addCommGroup (G := M)
  exact (ha.summableUniformly_pow_smul fun n (_ : Unit) ↦ m n).summable (x := ())

/-- **The sum `∑ aⁿ • fₙ(x)` is continuous in `x`** when every `fₙ` is. -/
theorem continuous_tsum_pow_smul [TopologicalSpace X] (ha : IsTopologicallyNilpotent a)
    {f : ℕ → X → M} (hf : ∀ n, Continuous (f n)) : Continuous fun x ↦ ∑' n, a ^ n • f n x := by
  let := IsTopologicalAddGroup.rightUniformSpace M
  have := isUniformAddGroup_of_addCommGroup (G := M)
  exact (hasSumUniformly_iff_tendstoUniformly.1
    (ha.summableUniformly_pow_smul f).hasSumUniformly).continuous
    (.of_forall fun s ↦ continuous_finsetSum s fun n _ ↦ (hf n).const_smul (a ^ n))

/-- Splitting off the constant term: `∑ aⁿ • mₙ = m₀ + a • ∑ aⁿ • mₙ₊₁`. -/
theorem tsum_pow_smul_eq_add [T2Space M] (ha : IsTopologicallyNilpotent a) (m : ℕ → M) :
    ∑' n, a ^ n • m n = m 0 + a • ∑' n, a ^ n • m (n + 1) := by
  rw [(ha.summable_pow_smul m).tsum_eq_zero_add, pow_zero, one_smul,
    ← (ha.summable_pow_smul _).tsum_const_smul]
  simp_rw [pow_succ', mul_smul]

/-- **Successive approximation in a compact module.** Let `δ` be an additive map from `M`-valued
functions on `X` to `M`-valued functions on `Y` that commutes with `a`. If `cₙ - a • cₙ₊₁ = δ bₙ`
with every `bₙ` continuous, then `c₀ = δ β` for a continuous `β`, namely `β = ∑ aⁿ • bₙ`. -/
theorem exists_continuous_map_eq [T2Space M] [TopologicalSpace X] {Y : Type*}
    (ha : IsTopologicallyNilpotent a) (δ : (X → M) →+ (Y → M)) (hδ : ∀ f, δ (a • f) = a • δ f)
    {c : ℕ → Y → M} {b : ℕ → X → M} (hb : ∀ n, Continuous (b n))
    (h : ∀ n, δ (b n) = c n - a • c (n + 1)) : ∃ β : X → M, Continuous β ∧ δ β = c 0 := by
  let β (n : ℕ) (x : X) : M := ∑' i, a ^ i • b (n + i) x
  have hβ (n : ℕ) : β n = b n + a • β (n + 1) := funext fun x ↦ by
    simpa only [β, Pi.add_apply, Pi.smul_apply, add_zero, add_assoc, add_comm 1] using
      ha.tsum_pow_smul_eq_add fun i ↦ b (n + i) x
  have hstep (n : ℕ) : a • (c (n + 1) - δ (β (n + 1))) = c n - δ (β n) := by
    rw [hβ n, map_add, hδ, h, smul_sub]
    abel
  refine ⟨β 0, ha.continuous_tsum_pow_smul fun i ↦ hb _, (sub_eq_zero.1 <| funext fun y ↦ ?_).symm⟩
  exact ha.eq_zero_of_forall_exists_eq_pow_smul fun n ↦ ⟨(c n - δ (β n)) y,
    (congrFun (TauCeti.pow_smul_eq_of_forall_smul_succ_eq
      (x := fun n ↦ c n - δ (β n)) hstep n) y).symm⟩

end IsTopologicallyNilpotent

end
