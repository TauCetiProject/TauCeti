/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Orthogonality
import TauCeti.RepresentationTheory.Smooth.Dual.Annihilator
import TauCeti.RepresentationTheory.Smooth.Projective

/-!
# Lifting out of irreducible compact representations

Let `𝕜` be a star-ordered field, for instance `ℚ`, `ℝ` or `ℂ` (for `ℂ` with the order of the scope
`ComplexOrder`), and let `ρ` be an irreducible smooth representation over `𝕜` of a topological group
`G` with compactly supported matrix coefficients. For an open subgroup `K` and a linear form `l ≠ 0`
fixed by `K`, the subgroup `K` is compact, and the matrix coefficients of `l` give an intertwining
map from `ρ` to the permutation representation on `G ⧸ K`
(`Representation.cosetMatrixCoefficient`).

Suppose moreover that the compact open subgroups of `G` form a neighbourhood basis of `1`. Then
such `K` and `l` exist if `ρ` is irreducible, and the map has a left inverse `[g K] ↦ ρ(g) v` for a
suitable vector `v` fixed by `K`, by Schur orthogonality
(`Representation.exists_forall_finsum_smul_eq_of_star_mul_self`). So `ρ` is a direct summand of the
permutation representation on `G ⧸ K`, and intertwining maps out of `ρ` lift along surjections of
smooth representations. The lifting property holds for every compact representation, irreducible or
not (`TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Semisimple`).

## Main results

* `Representation.exists_cosetLift_comp_cosetMatrixCoefficient_eq_id`: for an irreducible compact
  representation over a star-ordered field, this map has a left inverse.
* `Representation.HasCompactMatrixCoefficients.exists_comp_eq_of_surjective_of_isIrreducible`: the
  lifting property of an irreducible compact representation.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, pp. 22–26.
-/

public section

open Function Module
open scoped MonoidAlgebra

namespace Representation

variable {𝕜 G V : Type*} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 G V}

/-- **An irreducible compact representation splits off a permutation representation.** Over a
star-ordered field, for instance `ℚ`, `ℝ` or `ℂ`, let `ρ` be irreducible with compactly supported
matrix coefficients, and let `l ≠ 0` be a linear form fixed by the open subgroup `K`. Then there is
a vector `v` fixed by `K` such that `[g K] ↦ ρ g v` is a left inverse of the map given by the matrix
coefficients of `l`. The subgroup `K` is then compact
(`Representation.HasCompactMatrixCoefficients.isCompact_of_le_stabilizer_dual`). -/
theorem exists_cosetLift_comp_cosetMatrixCoefficient_eq_id [HasCompactMatrixCoefficients ρ]
    [ρ.IsIrreducible] (K : OpenSubgroup G)
    {l : Dual 𝕜 V} (hl : (K : Subgroup G) ≤ ρ.dual.stabilizer l) (hl0 : l ≠ 0) :
    ∃ (v : V) (hv : (K : Subgroup G) ≤ ρ.stabilizer v),
      (ρ.cosetLift K v hv).comp (ρ.cosetMatrixCoefficient K l hl) = IntertwiningMap.id ρ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (HasCompactMatrixCoefficients.isCompact_of_le_stabilizer_dual hl hl0)
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  have : SeparatelyContinuousMul K := (K : Subgroup G).toSubmonoid.separatelyContinuousMul
  have := HasCompactMatrixCoefficients.finiteDimensional_invariants (ρ := ρ) K
    (TauCeti.hasUnitProOrder_of_algebra 𝕜)
  let i := ρ.cosetMatrixCoefficient K l hl
  have hi (w : V) (x : G ⧸ (K : Subgroup G)) : (i w).coeff x = l (ρ x.out⁻¹ w) := by
    rw [← ρ.coeff_cosetMatrixCoefficient_apply K l hl, QuotientGroup.out_eq']
  have hlK (h : G) (hh : h ∈ (K : Subgroup G)) (w : V) : l (ρ h w) = 1 * l w := by
    rw [mem_stabilizer_dual_iff.1 (hl hh), one_mul]
  -- This is the orthogonality relation for `H = K`, written with the permutation representation.
  obtain ⟨v, hv, hsum⟩ := exists_forall_finsum_smul_eq_of_star_mul_self (ρ := ρ) K K hl0 hl
    (fun h hh ↦ ⟨1, by simp, hlK h hh⟩)
    fun w ↦ (i w).coeff.support.finite_toSet.subset fun x hx ↦ by simpa [hi] using hx
  have hvK : (K : Subgroup G) ≤ ρ.stabilizer v := fun h hh ↦ by
    simpa using hv h hh 1 (hlK h hh)
  refine ⟨v, hvK, IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)⟩
  simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply,
    IntertwiningMap.id_apply, cosetLift_apply, Finsupp.sum]
  refine Eq.trans ?_ (hsum w)
  rw [finsum_eq_sum_of_support_subset (s := (i w).coeff.support) _ fun x hx ↦ by
    simpa [hi] using left_ne_zero_of_smul hx]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hi]

/-- **Lifting out of an irreducible compact representation**: over a star-ordered field, an
intertwining map from an irreducible compact representation to a quotient of a smooth representation
lifts, if the compact open subgroups of `G` form a neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficients.exists_comp_eq_of_surjective_of_isIrreducible
    [HasCompactMatrixCoefficients ρ] [ρ.IsIrreducible] (hG : TauCeti.HasCofinalUnitProOrder 𝕜 G)
    {U U' : Type*} [AddCommGroup U] [Module 𝕜 U] [AddCommGroup U'] [Module 𝕜 U']
    {σ : Representation 𝕜 G U} {τ : Representation 𝕜 G U'} [IsSmooth σ]
    (p : σ.IntertwiningMap τ) (hp : Surjective p) (f : ρ.IntertwiningMap τ) :
    ∃ g : ρ.IntertwiningMap σ, p.comp g = f := by
  obtain ⟨U₀, hU₀, hA, -⟩ := hG.exists_le ⊤
  have := isAdmissible (ρ := ρ) U₀ hU₀ hA
  -- The smooth dual is irreducible, so it contains a nonzero linear form.
  have := (IsIrreducible.smoothDual (ρ := ρ) ‹_› hG).nontrivial
  obtain ⟨⟨l, hls⟩, hl0⟩ := exists_ne (0 : ρ.dual.smoothVectors.toSubmodule)
  obtain ⟨N, hN⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 hls
  obtain ⟨K, hK, hKu, hKN⟩ := hG.exists_le N
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKl : (K : Subgroup G) ≤ ρ.dual.stabilizer l := fun _ hx ↦ hN (hKN hx)
  -- `ρ` is a retract of `𝕜[G ⧸ K]`, and maps out of `𝕜[G ⧸ K]` lift by averaging over `K`.
  obtain ⟨v, hv, h⟩ := exists_cosetLift_comp_cosetMatrixCoefficient_eq_id K hKl
    fun h ↦ hl0 (Subtype.ext h)
  obtain ⟨g, hg⟩ := exists_comp_eq_of_surjective_ofMulAction_quotient K hKu p hp
    (f.comp (ρ.cosetLift K v hv))
  refine ⟨g.comp (ρ.cosetMatrixCoefficient K l hKl),
    IntertwiningMap.ext <| LinearMap.ext fun w ↦ ?_⟩
  simpa using congr($hg (ρ.cosetMatrixCoefficient K l hKl w)).trans (congrArg f congr($h w))

end Representation
