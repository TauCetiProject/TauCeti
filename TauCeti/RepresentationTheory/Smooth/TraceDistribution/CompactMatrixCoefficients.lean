/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CharacterValue

/-!
# Characters of representations with compact matrix coefficients modulo the centre

Let `A` be a commutative ring and `G` a topological group whose compact open subgroups of pro-order
invertible in `A` form a neighbourhood basis of `1` (`TauCeti.HasCofinalUnitProOrder A G`). Let `ρ`
be a smooth representation of `G` over `A` that is compact modulo the centre `Z`, with finite
projective invariants (`Representation.HasFiniteProjectiveInvariants`), so that its character is
defined. Let `H` be an open subgroup that contains `Z`, and let `l` be a smooth linear form and `v`
a vector with `∑_{x ∈ G ⧸ H} l(ρ(x⁻¹) w) ρ(x) v = w` for all `w`. Let `φ(y) = l(ρ(y) v)` be their
matrix coefficient. Here and below, a sum over `x ∈ G ⧸ H` is over the chosen representatives
`x.out` of the cosets. This file proves that the character of `ρ` has the value

`Θ_ρ(g) = ∑_{x ∈ G ⧸ H} φ(x⁻¹ g x)`

at every element `g` for which `x⁻¹ h x` tends to infinity in `G ⧸ Z` when `h` tends to `g` and `x`
tends to infinity in `G ⧸ Z`. This always holds if `G ⧸ Z` is compact. In `GL n` of a local
field it holds if the characteristic polynomial of `g` is irreducible
(`TauCeti.tendsto_mk_conj_cocompact_of_irreducible_charpoly`).

The summands only depend on the cosets if every `h ∈ H` has a scalar `a(h)` with
`l ∘ ρ(h) = a(h) l` and `ρ(h) v = a(h) v` (`Representation.matrixCoefficient_conj_of_eq_smul`), as
for the pairs given by Schur orthogonality. The formula does not need this.

Schur orthogonality gives such a vector `v` for a given `l ≠ 0` if `ρ` is complex, irreducible and
admissible, and if, after a twist of `ρ` by a smooth character of `G`, every `l ∘ ρ(h)` with `h ∈ H`
is the multiple of `l` by a scalar of absolute value one
(`Representation.HasCompactMatrixCoefficientsModCenter.exists_forall_finsum_smul_eq`).

For the proof, let `f` be a test function supported near `g` and fixed by left translation under
`K`. On the vectors fixed by `K`, the operator of `f` is the sum over `x` of the operators of rank
one `w ↦ l(ρ(x⁻¹) w) ρ(f) ρ(x) v`, of trace `∫ f(h) φ(x⁻¹ h x) dμ(h)`. For `h` close to `g` the
value `φ(x⁻¹ h x)` is `φ(x⁻¹ g x)`, for all `x` at once
(`exists_finset_eventually_matrixCoefficient_conj` in the namespace
`Representation.HasCompactMatrixCoefficientsModCenter`).

## Main results

* `hasCharacterValueAt_finsum_matrixCoefficient` in the namespace
  `Representation.HasCompactMatrixCoefficientsModCenter`: the formula for the character.

## References

* Harish-Chandra, *Harmonic analysis on reductive p-adic groups*, notes by G. van Dijk, Lecture
  Notes in Mathematics 162, Springer (1970), for the characters of supercuspidal representations.
* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §7.
-/

public section

open Filter Function Module Topology TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module A V] {ρ : Representation A G V}

/-- **The character of a representation that is compact modulo the centre, in terms of a matrix
coefficient.** Let `ρ` be a representation with finite projective invariants over a commutative ring
`A` such that the compact open subgroups of `G` of pro-order invertible in `A` form a neighbourhood
basis of `1`. Let `H` be an open subgroup that contains the centre, and let the smooth linear form
`l` and the vector `v` satisfy the normalized orthogonality relation
`∑_x l(ρ(x⁻¹) w) ρ(x) v = w`, where `x` runs over the chosen representatives `x.out` of the cosets
in `G ⧸ H`. Suppose that `x⁻¹ h x` tends to infinity modulo the centre when `h` tends to `g` and `x`
tends to infinity modulo the centre. Then the character of `ρ` has the value `∑_x l(ρ(x⁻¹ g x) v)`
at `g`, for the same representatives `x`. -/
theorem HasCompactMatrixCoefficientsModCenter.hasCharacterValueAt_finsum_matrixCoefficient
    [T2Space G] [HasCompactMatrixCoefficientsModCenter ρ] [ρ.HasFiniteProjectiveInvariants]
    (hG : HasCofinalUnitProOrder A G) (H : OpenSubgroup G) (hH : Subgroup.center G ≤ H)
    {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors) {v : V}
    (hv : ∀ w, ∑ᶠ x : G ⧸ (H : Subgroup G), l (ρ x.out⁻¹ w) • ρ x.out v = w) {g : G}
    (hg : Tendsto (fun p : G × G ↦ ((p.2⁻¹ * p.1 * p.2 : G) : G ⧸ Subgroup.center G))
      (𝓝 g ×ˢ comap (↑) (cocompact (G ⧸ Subgroup.center G)))
      (cocompact (G ⧸ Subgroup.center G))) :
    ρ.HasCharacterValueAt hG g
      (∑ᶠ x : G ⧸ (H : Subgroup G), ρ.matrixCoefficient l v (x.out⁻¹ * g * x.out)) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_eventually_matrixCoefficient_conj H hH hl v hg
  refine (hasCharacterValueAt_iff _ hG).2 ⟨_, hS, fun f hf μ ↦ ?_⟩
  obtain ⟨K, hKc, hKu, -, hfK⟩ := (compactlySupportedRep A G G A).exists_le_mem_invariants hG ⊤ f
  obtain ⟨_, _, htr⟩ := ρ.traceDistribution_eq_projectiveTrace_of_isCompact hG hKc hKu hfK μ
  let VK := invariants (ρ.comp (K : Subgroup G).subtype)
  -- Only finitely many terms of the expansion of a vector of `V^K` are nonzero.
  obtain ⟨S₀, hS₀⟩ :=
    HasCompactMatrixCoefficientsModCenter.exists_finset_forall_mem_apply_inv_out_eq_zero H hH hl
      (W := VK) (Module.Finite.iff_fg.1 inferInstance)
  let S' := S ∪ S₀
  -- So on `V^K` the operator of `f` is a sum of operators of rank one.
  have hop : ρ.integratedActionInvariants K ⟨f, hfK⟩ μ = ∑ x ∈ S',
      (l ∘ₗ ρ x.out⁻¹ ∘ₗ VK.subtype).smulRight
        ⟨μ.integratedAction ρ f (ρ x.out v), integratedAction_mem_invariants μ ρ hfK _⟩ := by
    refine LinearMap.ext fun w ↦ Subtype.ext ?_
    have hw := hv w
    rw [finsum_eq_sum_of_support_subset (s := S') _ fun x hx ↦ by
      by_contra hxS
      exact left_ne_zero_of_smul hx
        (hS₀ w w.property x fun h ↦ hxS (Finset.mem_union_right _ h))] at hw
    rw [coe_integratedActionInvariants_apply]
    refine (congrArg (μ.integratedAction ρ f) hw).symm.trans ?_
    simp
  have hterm (x : G ⧸ (H : Subgroup G)) :
      l (ρ x.out⁻¹ (μ.integratedAction ρ f (ρ x.out v))) =
        ρ.matrixCoefficient l v (x.out⁻¹ * g * x.out) * μ.integral f := by
    rw [integratedAction_apply, ← LinearMap.comp_apply, ← LinearMap.mulLeft_apply (R := A),
      ← CompactOpensAddContent.integral_comp_comm, ← CompactOpensAddContent.integral_comp_comm]
    congr 1
    ext h
    by_cases hh : f.val h = 0
    · simp [hh]
    · have := ((hf hh) x).1
      simp only [matrixCoefficient_apply, map_mul, mul_apply_eq_comp] at this
      simp [matrixCoefficient_apply, this, mul_comm]
  rw [htr, hop, map_sum, finsum_eq_sum_of_support_subset (s := S') _ fun x hx ↦ by
    by_contra hxS
    exact hx ((hS.self_of_nhds x).2 fun h ↦ hxS (Finset.mem_union_left _ h)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LinearMap.projectiveTrace_smulRight]
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using hterm x

end Representation
