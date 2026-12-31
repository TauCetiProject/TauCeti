/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.GroupTheory.Divisible.MaxDivisible
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopologicalShortExact
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.Topology.Algebra.TopologicallyNilpotent.CompactModule

/-!
# `H²` of a compact `ℤ_p`-module has no nonzero `p`-divisible subgroup

Let `M` be a compact Hausdorff topological `ℤ_p`-module with a continuous additive action of a
topological group (or monoid) `G`. If classes `x₀, x₁, …` in `H²(G, M)` satisfy `xₙ = p xₙ₊₁` for
all `n`, then `x₀ = 0`. The classes have to be compatible: a class that is `pⁿ yₙ` for every `n`,
with unrelated `yₙ`, is not covered. In particular `H²(G, M)` has no nonzero `p`-divisible subgroup.

Choose cocycles `cₙ` representing `xₙ` and continuous `1`-cochains `bₙ` with
`cₙ - p cₙ₊₁ = d bₙ`. Compactness makes `βₙ = ∑ᵢ pⁱ bₙ₊ᵢ` converge uniformly, so `βₙ` is a
continuous cochain, and `βₙ = bₙ + p βₙ₊₁`. The cochains `cₙ - d βₙ` are then exactly divisible,
`cₙ - d βₙ = p (cₙ₊₁ - d βₙ₊₁)`, so the values of `c₀ - d β₀` are divisible by every power of `p` in
`M`, and vanish.

No finiteness of `H²(G, M)` or of the cohomology of finite quotients of `M` is needed, and `G`
need not be compact. Compactness of the coefficients is what matters: for the trivial action of
`G = ℤ_p × ℤ_p` on the discrete group `ℚ_p/ℤ_p`, the group `H²(G, ℚ_p/ℤ_p)` is `ℚ_p/ℤ_p`, which is
`p`-divisible.

Tate uses this to prove identities in the cohomology of `ℤ_p(2)`: a class shown to lie in a
subgroup `D` with `D ⊆ p D` is zero.

## Main results

* `TauCeti.ContCohomology.H2_eq_zero_of_forall_eq_nsmul_succ`: the statement for sequences.
* `TauCeti.ContCohomology.H2_addSubgroup_eq_bot_of_le_map_nsmul`: a subgroup `D` of `H²(G, M)` with
  `D ≤ p D` is zero.
* `TauCeti.ContCohomology.maxDivisible_H2_eq_bot`: the group `H²(G, M)` is reduced.
* `TauCeti.ContCohomology.TopologicalShortExact.range_explicitCoeff1_proj_eq_maxDivisible`: for a
  topological short exact sequence `0 → A → B → C → 0`, in which `A → B` is an embedding and `B → C`
  has a continuous section, with `A` a compact Hausdorff `ℤ_p`-module and `H¹(G, B)` divisible, the
  image of `H¹(G, B)` is the maximal divisible subgroup of `H¹(G, C)`.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2.
-/

public section

namespace TauCeti.ContCohomology

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M]

variable {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [DistribMulAction G M]
  [ContinuousSMul G M]

variable (p) in
/-- **No compatible systems of `p`-divisions.** For a compact Hausdorff topological `ℤ_p`-module
`M`, if classes `xₙ` in `H²(G, M)` satisfy `xₙ = p xₙ₊₁` for every `n`, then `x₀ = 0`. -/
theorem H2_eq_zero_of_forall_eq_nsmul_succ {x : ℕ → H2 G M} (hx : ∀ n, x n = p • x (n + 1)) :
    x 0 = 0 := by
  choose c hc using fun n ↦ QuotientAddGroup.mk_surjective (x n)
  have hd (n : ℕ) : ((c n : G × G → M) - p • (c (n + 1) : G × G → M)) ∈ B2 G M := by
    have h : (c n : H2 G M) = (p • c (n + 1) : Z2 G M) := by
      rw [QuotientAddGroup.mk_nsmul, hc, hc, hx]
    simpa using H2pi_eq_iff.1 h
  choose b hb hbc using fun n ↦ mem_B2_iff.1 (hd n)
  obtain ⟨β, hβ, h⟩ := (Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.2
    (dvd_refl (p : ℤ_[p]))).exists_continuous_map_eq (d1 G M)
      (fun f ↦ by simp only [Nat.cast_smul_eq_nsmul, map_nsmul]) hb
      (by simpa only [Nat.cast_smul_eq_nsmul] using hbc)
  rw [← hc 0, H2pi_eq_zero_iff, mem_B2_iff]
  exact ⟨β, hβ, h⟩

variable (p) in
/-- **No nonzero `p`-divisible subgroups.** For a compact Hausdorff topological `ℤ_p`-module `M`, a
subgroup `D` of `H²(G, M)` contained in `p D` is zero. -/
theorem H2_addSubgroup_eq_bot_of_le_map_nsmul {D : AddSubgroup (H2 G M)}
    (hD : D ≤ D.map (nsmulAddMonoidHom p)) : D = ⊥ := by
  choose! f hf hpf using hD
  refine (AddSubgroup.eq_bot_iff_forall D).2 fun x hx ↦ ?_
  have hmem (n : ℕ) : f^[n] x ∈ D := by
    induction n with
    | zero => exact hx
    | succ n ih => exact Function.iterate_succ_apply' f n x ▸ hf ih
  refine H2_eq_zero_of_forall_eq_nsmul_succ p (x := fun n ↦ f^[n] x) fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  exact (hpf (hmem n)).symm

variable (p) in
include p in
/-- **`H²` is reduced.** For a compact Hausdorff topological `ℤ_p`-module `M`, the maximal divisible
subgroup of `H²(G, M)` is zero. -/
theorem maxDivisible_H2_eq_bot : AddCommGroup.maxDivisible (H2 G M) = ⊥ :=
  AddCommGroup.maxDivisible_eq_bot_of_le_map_nsmul (NeZero.ne p)
    fun _ ↦ H2_addSubgroup_eq_bot_of_le_map_nsmul p

end TauCeti.ContCohomology

namespace TauCeti.ContCohomology.TopologicalShortExact

variable (p : ℕ) [Fact p.Prime] {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
  [T2Space A] [Module ℤ_[p] A] [ContinuousSMul ℤ_[p] A] [DistribMulAction G A]
  [ContinuousSMul G A]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type*} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]
  [DistribMulAction G C] [ContinuousSMul G C]

include p in
/-- **The image of divisible cohomology.** Let `0 → A → B → C → 0` be a topological short exact
sequence of topological `G`-modules: it is exact, `A → B` is a topological embedding, and `B → C`
has a continuous set-theoretic section. Suppose that `A` is a compact Hausdorff `ℤ_p`-module and
that `H¹(G, B)` is divisible. Then the image of `H¹(G, B) → H¹(G, C)` is the maximal divisible
subgroup of `H¹(G, C)`. -/
theorem range_explicitCoeff1_proj_eq_maxDivisible
    (S : TopologicalShortExact G A B C) [IsDivisibleBy (H1 G B) ℕ] :
    (explicitCoeff1 G B S.proj S.continuous_proj).range = AddCommGroup.maxDivisible (H1 G C) := by
  have hdiv : S.explicitDelta1.ker.IsDivisible := by
    rw [← S.range_explicitCoeff1_proj, AddMonoidHom.range_eq_map]
    refine AddSubgroup.IsDivisible.map ?_ _
    exact AddCommGroup.maxDivisible_eq_top (A := H1 G B) ▸ AddCommGroup.isDivisible_maxDivisible _
  rw [S.range_explicitCoeff1_proj,
    S.explicitDelta1.maxDivisible_eq_ker (maxDivisible_H2_eq_bot p) hdiv]

end TauCeti.ContCohomology.TopologicalShortExact

end
