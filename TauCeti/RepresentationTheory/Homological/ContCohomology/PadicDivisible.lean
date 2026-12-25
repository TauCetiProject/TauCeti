/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.Topology.Algebra.TopologicallyNilpotent.CompactModule

/-!
# Continuous cohomology of compact `ℤ_p`-modules has no infinitely `p`-divisible classes

Let `M` be a compact Hausdorff topological `ℤ_p`-module with a continuous additive action of a
topological group (or monoid) `G`. If classes `x₀, x₁, …` in `H²(G, M)` satisfy `xₙ = p xₙ₊₁` for
all `n`, then `x₀ = 0`. In particular `H²(G, M)` has no nonzero `p`-divisible subgroup.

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

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2.
-/

public section

namespace TauCeti.ContCohomology

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M]

/-- **Divisible sequences of cochains are coboundaries.** Let `δ` be an additive map from
`M`-valued functions on `X` to `M`-valued functions on `Y`. If `cₙ - p cₙ₊₁ = δ bₙ` with every `bₙ`
continuous, then `c₀ = δ β` for a continuous `β`. -/
private theorem exists_continuous_map_eq {X Y : Type*} [TopologicalSpace X]
    (δ : (X → M) →+ (Y → M)) {c : ℕ → Y → M} {b : ℕ → X → M} (hb : ∀ n, Continuous (b n))
    (h : ∀ n, δ (b n) = c n - p • c (n + 1)) : ∃ β : X → M, Continuous β ∧ δ β = c 0 := by
  have hp : IsTopologicallyNilpotent (p : ℤ_[p]) :=
    Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.2 dvd_rfl
  let β (n : ℕ) (x : X) : M := ∑' i, (p : ℤ_[p]) ^ i • b (n + i) x
  have hβ (n : ℕ) : β n = b n + p • β (n + 1) := funext fun x ↦ by
    simpa only [β, Pi.add_apply, Pi.smul_apply, Nat.cast_smul_eq_nsmul, add_zero, add_assoc,
      add_comm 1] using hp.tsum_pow_smul_eq_add fun i ↦ b (n + i) x
  have hstep (n : ℕ) : c n - δ (β n) = p • (c (n + 1) - δ (β (n + 1))) := by
    rw [hβ, map_add, map_nsmul, h, nsmul_sub]
    abel
  have hpow (n : ℕ) : c 0 - δ (β 0) = p ^ n • (c n - δ (β n)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hstep, smul_smul, pow_succ]
  refine ⟨β 0, hp.continuous_tsum_pow_smul fun i ↦ hb _, (sub_eq_zero.1 <| funext fun y ↦ ?_).symm⟩
  refine hp.eq_zero_of_forall_exists_eq_pow_smul fun n ↦ ⟨(c n - δ (β n)) y, ?_⟩
  rw [hpow n, Pi.smul_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

variable {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [DistribMulAction G M]
  [ContinuousSMul G M]

variable (p) in
/-- **No infinitely `p`-divisible classes.** For a compact Hausdorff topological `ℤ_p`-module `M`,
if classes `xₙ` in `H²(G, M)` satisfy `xₙ = p xₙ₊₁` for every `n`, then `x₀ = 0`. -/
theorem H2_eq_zero_of_forall_eq_nsmul_succ {x : ℕ → H2 G M} (hx : ∀ n, x n = p • x (n + 1)) :
    x 0 = 0 := by
  choose c hc using fun n ↦ QuotientAddGroup.mk_surjective (x n)
  have hd (n : ℕ) : ((c n : G × G → M) - p • (c (n + 1) : G × G → M)) ∈ B2 G M := by
    have h : (c n : H2 G M) = (p • c (n + 1) : Z2 G M) := by
      rw [QuotientAddGroup.mk_nsmul, hc, hc, hx]
    simpa using H2pi_eq_iff.1 h
  choose b hb hbc using fun n ↦ mem_B2_iff.1 (hd n)
  obtain ⟨β, hβ, h⟩ := exists_continuous_map_eq (d1 G M) hb hbc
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

end TauCeti.ContCohomology

end
