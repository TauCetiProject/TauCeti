/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import TauCeti.Topology.Algebra.InfiniteSum.NeumannSeries
public import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# The geometric series in a complete nonarchimedean ring, and its operator form

**Wedhorn, *Adic Spaces*, Proposition 5.38.** In a complete nonarchimedean topological ring,
`1 - a` is a unit for every topologically nilpotent `a`.

Nonarchimedean is what makes this cheap. In a general topological ring the geometric series need
not converge just because its terms tend to `0`, but in a complete nonarchimedean additive group
summability is *equivalent* to the terms tending to zero along the cofinite filter
(`NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero`, which is where completeness is
consumed) — and for the powers of `a` that is precisely topological nilpotence. Mathlib's
`Summable.one_sub_mul_tsum_pow` and `Summable.tsum_pow_mul_one_sub` then exhibit `∑ aⁿ` as a
two-sided inverse.

For a ring element the inverse itself is exported as a convergent series,
`(1 - a)⁻¹ = ∑ aⁿ`, and more generally `p⁻¹ = ∑ b aⁿ` for a unit `p` with `p b = 1 - a`: an inverse
of `p` up to the error `a` determines the exact one. The file also exports the operator form, the
Neumann series in a complete nonarchimedean group: for a continuous additive endomorphism `N`
whose iterates `Nⁿ x` tend to zero, `y = ∑ Nⁿ x` converges and solves `y - N y = x`. So
`x ↦ ∑ Nⁿ x` is a right inverse of `1 - N` on such `x`, for maps that are not multiplication by an
element. The identity itself, for any convergent Neumann series, is
`Summable.tsum_iterate_sub_apply_tsum_iterate`, in
`TauCeti/Topology/Algebra/InfiniteSum/NeumannSeries.lean`.

Mathlib has the analytic counterpart, `isUnit_one_sub_of_norm_lt_one`, which needs a norm; the
nonarchimedean-topological statement is what the Huber theory uses, since a Huber ring carries no
canonical norm.

## Main results

* `IsTopologicallyNilpotent.summable_pow` : the geometric series `∑ aⁿ` is summable.
* `IsTopologicallyNilpotent.summable_mul_pow` : in a linearly topologized ring, the power series
  `∑ cₙ aⁿ` is summable for every family of coefficients `cₙ`.
* `IsTopologicallyNilpotent.isUnit_one_sub` : the unit-hood half of Proposition 5.38.
* `IsTopologicallyNilpotent.isUnit_one_add` : the `1 + a` form, which is the one consumers want.
* `IsTopologicallyNilpotent.hasSum_ringInverse_one_sub` : the inverse of `1 - a` is `∑ aⁿ`.
* `IsTopologicallyNilpotent.hasSum_ringInverse_of_mul_eq_one_sub` : if `p` is a unit and
  `p b = 1 - a`, then the inverse of `p` is `∑ b aⁿ`.
* `NonarchimedeanAddGroup.tsum_iterate_sub_apply_tsum_iterate` : the Neumann series of a
  continuous additive endomorphism `N` of a complete nonarchimedean group. If the iterates `Nⁿ x`
  tend to zero then `y = ∑ Nⁿ x` solves `y - N y = x`. This is the operator form of the geometric
  series, for maps that are not multiplication by an element of a ring.
* `LinearMap.exists_hasSum_sub_apply_eq` : successive approximation for continuous linear maps `f`
  and `ε` from a complete nonarchimedean module to a Hausdorff module. If `ϖ ^ k • s k` tends to
  zero for every sequence `s` in `S`, and `ε` sends `S` into `ϖ • f '' S`, then for `m ∈ S` the
  equation `(f - ε) x = f m` has a solution `x = ∑ ϖ ^ k • s k` with all `s k` in `S`.
* `LinearMap.surjective_sub_of_forall_exists` : for continuous linear maps `f` and `ε` from a
  complete nonarchimedean module to a Hausdorff module, `f - ε` is surjective when `ε` is smaller
  than `f` on a set `S` whose elements become uniformly small under powers of a unit `ϖ`, and `f`
  maps `S` onto a set that contains a multiple `ϖ ^ k • y` of each `y`.

## Provenance

Ported from AINTLIB's `projects/AdicSpaces/Adic spaces/GeometricSeries.lean`, branch
`dev/adic-spaces`, commit `37bbdaeb`, Apache-2.0, Chris Birkbeck. The proofs of the ring results are
AINTLIB's and rest entirely on Mathlib primitives. Two deliberate differences from the source: the
ring here is only a `Ring`, the unit being built from both one-sided geometric identities instead of
from commutativity; and the negation-stability lemma the `1 + a` form needs lives in
`TauCeti/Topology/Algebra/TopologicallyNilpotent/Basic.lean`, stated at the hypotheses it actually
requires rather than under this file's uniform nonarchimedean block. The `omit` annotations record
which hypotheses each proof uses. The two `hasSum_ringInverse` theorems and the `NeumannSeries`
section (`NonarchimedeanAddGroup.tsum_iterate_sub_apply_tsum_iterate`) are not from AINTLIB: they
were written for Tau Ceti, the latter as the operator form of the ported geometric-series identity.

`LinearMap.exists_hasSum_sub_apply_eq` and `LinearMap.surjective_sub_of_forall_exists` were also
written for Tau Ceti; they are the successive approximation step behind Kiehl's Lemma 1.3 on small
perturbations of surjections.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition 5.38.
* [C. Birkbeck, *AINTLIB*](https://github.com/CBirkbeck/AINTLIB), branch `dev/adic-spaces`,
  commit `37bbdaeb`, `projects/AdicSpaces/Adic spaces/GeometricSeries.lean`.
* R. Kiehl, *Der Endlichkeitssatz für eigentliche Abbildungen in der nichtarchimedischen
  Funktionentheorie*, Invent. Math. 2 (1967), 191–214, §1, Lemma 1.3, p. 198.
-/

open Filter Topology
open scoped Ring

public section

variable {A : Type*} [Ring A] [UniformSpace A] [T2Space A] [CompleteSpace A]
  [IsTopologicalRing A] [IsUniformAddGroup A] [NonarchimedeanAddGroup A]

omit [T2Space A] [IsTopologicalRing A] in
/-- **The geometric series of a topologically nilpotent element is summable.** In a complete
nonarchimedean additive group summability is equivalent to the terms tending to zero cofinitely,
which for powers is topological nilpotence. -/
theorem IsTopologicallyNilpotent.summable_pow {a : A} (ha : IsTopologicallyNilpotent a) :
    Summable (a ^ · : ℕ → A) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact ha

omit [T2Space A] [IsTopologicalRing A] [NonarchimedeanAddGroup A] in
/-- For a topologically nilpotent `a`, the series `∑ cₙ aⁿ` converges for every family of
coefficients `cₙ`, since the topology is linear. -/
theorem IsTopologicallyNilpotent.summable_mul_pow [IsLinearTopology A A] {a : A}
    (ha : IsTopologicallyNilpotent a) (c : ℕ → A) : Summable fun n ↦ c n * a ^ n := by
  have := IsLinearTopology.nonarchimedeanAddGroup A (M := A)
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact IsLinearTopology.tendsto_mul_zero_of_right c _ ha

/-- **Wedhorn Proposition 5.38**: in a complete nonarchimedean ring, `1 - a` is a unit for every
topologically nilpotent `a`. The inverse is `∑ aⁿ`
(`IsTopologicallyNilpotent.hasSum_ringInverse_one_sub`). -/
theorem IsTopologicallyNilpotent.isUnit_one_sub {a : A} (ha : IsTopologicallyNilpotent a) :
    IsUnit (1 - a) :=
  ⟨⟨1 - a, ∑' i : ℕ, a ^ i, ha.summable_pow.one_sub_mul_tsum_pow,
    ha.summable_pow.tsum_pow_mul_one_sub⟩, rfl⟩

/-- **`1 + a` is a unit for topologically nilpotent `a`**, by Proposition 5.38 applied to `-a`.
This is the form consumers use: the units of a complete nonarchimedean ring contain the coset
`1 + A°°`, which is what makes the unit group open. -/
theorem IsTopologicallyNilpotent.isUnit_one_add {a : A} (ha : IsTopologicallyNilpotent a) :
    IsUnit (1 + a) := by
  rw [← sub_neg_eq_add]
  exact ha.neg.isUnit_one_sub

/-- If `p` is a unit and `p b = 1 - a` with `a` topologically nilpotent, then the inverse of `p` is
the convergent series `∑ b aⁿ`. As `p` is assumed to be a unit, the ring need not be complete. -/
theorem IsTopologicallyNilpotent.hasSum_ringInverse_of_mul_eq_one_sub {R : Type*} [Ring R]
    [TopologicalSpace R] [SeparatelyContinuousMul R] [NonarchimedeanAddGroup R] {a b p : R}
    (ha : IsTopologicallyNilpotent a) (hp : IsUnit p) (h : p * b = 1 - a) :
    HasSum (fun n : ℕ ↦ b * a ^ n) p⁻¹ʳ := by
  let : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
  have : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  have hcauchy : CauchySeq fun s : Finset ℕ ↦ ∑ n ∈ s, b * a ^ n :=
    NonarchimedeanAddGroup.cauchySeq_sum_of_tendsto_cofinite_zero <| by
      simpa [Nat.cofinite_eq_atTop] using ha.const_mul b
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, b * a ^ n = p⁻¹ʳ * (1 - a ^ N) := by
    rw [← mul_neg_geom_sum, ← h, mul_assoc, Ring.inverse_mul_cancel_left _ _ hp, Finset.mul_sum]
  refine tendsto_nhds_of_cauchySeq_of_subseq hcauchy tendsto_finset_range ?_
  simpa [Function.comp_def, hsum] using (ha.const_sub 1).const_mul p⁻¹ʳ

/-- **The geometric series**: for a topologically nilpotent `a`, the inverse of `1 - a` is the
convergent series `∑ aⁿ`. This is the nonarchimedean counterpart of Mathlib's
`hasSum_geom_series_inverse`. -/
theorem IsTopologicallyNilpotent.hasSum_ringInverse_one_sub {a : A}
    (ha : IsTopologicallyNilpotent a) : HasSum (a ^ · : ℕ → A) (1 - a)⁻¹ʳ := by
  simpa using ha.hasSum_ringInverse_of_mul_eq_one_sub ha.isUnit_one_sub (mul_one (1 - a))

section NeumannSeries

variable {G F : Type*} [AddCommGroup G] [FunLike F G G] [AddMonoidHomClass F G G]

/-- **The Neumann series in a complete nonarchimedean group.** In a complete Hausdorff
nonarchimedean additive group, if the iterates `Nⁿ x` of a continuous additive endomorphism `N`
tend to zero, then `y = ∑ Nⁿ x` solves `y - N y = x`; the series converges by
`NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero`. -/
theorem NonarchimedeanAddGroup.tsum_iterate_sub_apply_tsum_iterate [UniformSpace G]
    [IsUniformAddGroup G] [NonarchimedeanAddGroup G] [CompleteSpace G] [T2Space G] {N : F}
    (hN : Continuous N) {x : G} (hx : Tendsto (fun n ↦ N^[n] x) atTop (𝓝 0)) :
    ∑' n, N^[n] x - N (∑' n, N^[n] x) = x :=
  (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ hx)).tsum_iterate_sub_apply_tsum_iterate hN

/-- A continuous additive endomorphism of a complete Hausdorff nonarchimedean group whose
iterates tend pointwise to zero is bijective after subtracting the identity. -/
theorem AddMonoidHom.sub_id_bijective_of_tendsto_iterate_zero [UniformSpace G]
    [IsUniformAddGroup G] [NonarchimedeanAddGroup G] [CompleteSpace G] [T2Space G]
    (N : G →+ G) (hN : Continuous N) (h : ∀ x : G, Tendsto (fun n ↦ N^[n] x) atTop (𝓝 0)) :
    Function.Bijective ⇑(N - AddMonoidHom.id G) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hfix : N x = x := sub_eq_zero.mp (by
      simpa only [sub_apply, AddMonoidHom.id_apply] using hx)
    have hpow (n : ℕ) : N^[n] x = x := Function.iterate_fixed hfix n
    exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [hpow] using h x)
  · intro y
    refine ⟨∑' n, N^[n] (-y), ?_⟩
    rw [sub_apply, AddMonoidHom.id_apply, ← neg_sub,
      NonarchimedeanAddGroup.tsum_iterate_sub_apply_tsum_iterate hN (h (-y)), neg_neg]

end NeumannSeries

namespace LinearMap

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M]
  [CompleteSpace M] [NonarchimedeanAddGroup M] [Module R M]
  [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T2Space N] [Module R N]

/-- **Successive approximation.** Let `S` be a set such that `ϖ ^ k • s k` tends to zero for every
sequence `s` in `S`. If `ε` sends `S` into `ϖ • f '' S`, then for each `m ∈ S` the equation
`(f - ε) x = f m` has a solution `x = ∑ ϖ ^ k • s k` with `s k ∈ S` for all `k`. -/
theorem exists_hasSum_sub_apply_eq (f ε : M →ₗ[R] N) (hf : Continuous f) (hε : Continuous ε)
    {ϖ : R} {S : Set M}
    (hS : ∀ s : ℕ → M, (∀ k, s k ∈ S) → Tendsto (fun k ↦ ϖ ^ k • s k) atTop (𝓝 0))
    (hεS : ∀ m ∈ S, ∃ m' ∈ S, ε m = f (ϖ • m')) {m : M} (hm : m ∈ S) :
    ∃ (s : ℕ → M) (x : M), (∀ k, s k ∈ S) ∧ HasSum (fun k ↦ ϖ ^ k • s k) x ∧
      (f - ε) x = f m := by
  choose g hgS hg using hεS
  let next : S → S := fun m ↦ ⟨g m m.property, hgS m m.property⟩
  let s (n : ℕ) : M := next^[n] ⟨m, hm⟩
  have hs (n : ℕ) : s n ∈ S := Subtype.coe_prop _
  have hεs (n : ℕ) : ε (ϖ ^ n • s n) = f (ϖ ^ (n + 1) • s (n + 1)) := by
    simp only [s, Function.iterate_succ_apply', map_smul, pow_succ, mul_smul]
    exact congrArg _ ((hg _ _).trans (map_smul _ _ _))
  have hx : Summable fun n ↦ ϖ ^ n • s n :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop ▸ hS s hs)
  have key := hx.hasSum.map_eq_map_add_map_zero (L := f.toAddMonoidHom)
    (M := ε.toAddMonoidHom) hf hε fun n ↦ (hεs n).symm
  exact ⟨s, _, hs, hx.hasSum, by simpa [LinearMap.sub_apply, s] using sub_eq_iff_eq_add'.2 key⟩

/-- **A small perturbation of a surjection is surjective.** Let `ϖ` be a unit and `S` a set of
elements with `ϖ ^ k • S → 0`, such that each element of `N` has a multiple by a power of `ϖ` in
`f '' S`. If `ε` sends `S` into `ϖ • f '' S`, then `f - ε` is surjective. -/
theorem surjective_sub_of_forall_exists (f ε : M →ₗ[R] N) (hf : Continuous f) (hε : Continuous ε)
    {ϖ : R} (hϖ : IsUnit ϖ) {S : Set M}
    (hS : ∀ U ∈ 𝓝 (0 : M), ∀ᶠ k in atTop, ∀ m ∈ S, ϖ ^ k • m ∈ U)
    (hεS : ∀ m ∈ S, ∃ m' ∈ S, ε m = f (ϖ • m'))
    (hgen : ∀ y : N, ∃ k : ℕ, ∃ m ∈ S, f m = ϖ ^ k • y) : Function.Surjective (f - ε) := by
  intro y
  obtain ⟨k, m, hm, hfm⟩ := hgen y
  obtain ⟨-, x, -, -, hx⟩ := exists_hasSum_sub_apply_eq f ε hf hε
    (fun s hs U hU ↦ (hS U hU).mono fun n hn ↦ hn _ (hs n)) hεS hm
  obtain ⟨u, hu⟩ := hϖ.pow k
  refine ⟨(↑u⁻¹ : R) • x, ?_⟩
  simp only [map_smul, hx, hfm, ← hu, smul_smul, Units.inv_mul, one_smul]

end LinearMap

end
