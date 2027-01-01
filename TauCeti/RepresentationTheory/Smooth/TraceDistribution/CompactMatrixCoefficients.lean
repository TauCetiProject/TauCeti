/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CharacterValue
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Orthogonality
import TauCeti.Topology.Algebra.Group.Quotient.Compact

/-!
# Characters of representations with compact matrix coefficients modulo the centre

Let `ρ` be a smooth representation of `G` that is compact modulo the centre `Z`, let `H` be an open
subgroup that contains `Z`, and let `l` be a smooth linear form and `v` a vector with
`∑_{x ∈ G ⧸ H} l(ρ(x⁻¹) w) ρ(x) v = w` for all `w`. By Schur orthogonality, an irreducible
admissible complex `ρ` with unitary central character has such a pair
(`Representation.HasCompactMatrixCoefficientsModCenter.exists_forall_finsum_smul_eq`). Let
`φ(y) = l(ρ(y) v)` be its matrix coefficient. This file proves that the character of `ρ` has the
value

`Θ_ρ(g) = ∑_{x ∈ G ⧸ H} φ(x⁻¹ g x)`

at every element `g` for which `x⁻¹ h x` tends to infinity in `G ⧸ Z` when `h` tends to `g` and `x`
tends to infinity in `G ⧸ Z`. This always holds if `G ⧸ Z` is compact. In `GL n` of a local
field it holds if the characteristic polynomial of `g` is irreducible
(`TauCeti.tendsto_mk_conj_cocompact_of_irreducible_charpoly`).

For the proof, let `f` be a test function supported near `g` and fixed by left translation under
`K`. On the vectors fixed by `K`, the operator of `f` is the sum over `x` of the operators of rank
one `w ↦ l(ρ(x⁻¹) w) ρ(f) ρ(x) v`, of trace `∫ f(h) φ(x⁻¹ h x) dμ(h)`. For `h` close to `g` the
value `φ(x⁻¹ h x)` is `φ(x⁻¹ g x)`, for all `x` at once.

## Main results

In the namespace `Representation.HasCompactMatrixCoefficientsModCenter`:

* `exists_finset_eventually_matrixCoefficient_conj`:
  for `h` near `g` the function `x ↦ φ(x⁻¹ h x)` on `G ⧸ H` does not depend on `h`, and it vanishes
  outside a finite set.
* `hasCharacterValueAt_finsum_matrixCoefficient`:
  the formula for the character.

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

/-- **Orbital sums are locally constant.** Let `φ` be a matrix coefficient of a representation that
is compact modulo the centre, for a smooth linear form, and let `H` be an open subgroup that
contains the centre. Suppose that `x⁻¹ h x` tends to infinity modulo the centre when `h` tends to
`g` and `x` tends to infinity modulo the centre. Then for all `h` near `g` the function
`x ↦ φ(x⁻¹ h x)` on the chosen representatives of `G ⧸ H` is the one for `g`, and it vanishes
outside a fixed finite set. -/
theorem HasCompactMatrixCoefficientsModCenter.exists_finset_eventually_matrixCoefficient_conj
    [HasCompactMatrixCoefficientsModCenter ρ] (H : OpenSubgroup G) (hH : Subgroup.center G ≤ H)
    {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) {g : G}
    (hg : Tendsto (fun p : G × G ↦ ((p.2⁻¹ * p.1 * p.2 : G) : G ⧸ Subgroup.center G))
      (𝓝 g ×ˢ comap (↑) (cocompact (G ⧸ Subgroup.center G)))
      (cocompact (G ⧸ Subgroup.center G))) :
    ∃ S : Finset (G ⧸ (H : Subgroup G)), ∀ᶠ h in 𝓝 g, ∀ x : G ⧸ (H : Subgroup G),
      ρ.matrixCoefficient l v (x.out⁻¹ * h * x.out) =
          ρ.matrixCoefficient l v (x.out⁻¹ * g * x.out) ∧
        (x ∉ S → ρ.matrixCoefficient l v (x.out⁻¹ * h * x.out) = 0) := by
  obtain ⟨U, hU, T, ⟨T', hT', hTT'⟩, hUT⟩ := mem_prod_iff.1
    (hg (isCompact_closure_image_support_matrixCoefficient hl v).compl_mem_cocompact)
  obtain ⟨C, hC, hCT⟩ := mem_cocompact.1 hT'
  have hfin := QuotientGroup.finite_setOf_mk_out_mem H hH hC
  have hzero (h : G) (hh : h ∈ U) (x : G ⧸ (H : Subgroup G)) (hx : x ∉ hfin.toFinset) :
      ρ.matrixCoefficient l v (x.out⁻¹ * h * x.out) = 0 := by
    by_contra h0
    have hxC : (x.out : G ⧸ Subgroup.center G) ∈ Cᶜ := by simpa using hx
    exact hUT (Set.mk_mem_prod hh (hTT' (hCT hxC))) (subset_closure ⟨_, h0, rfl⟩)
  have hloc (x : G ⧸ (H : Subgroup G)) : ∀ᶠ h in 𝓝 g,
      ρ.matrixCoefficient l v (x.out⁻¹ * h * x.out) =
        ρ.matrixCoefficient l v (x.out⁻¹ * g * x.out) := by
    have h := (((ρ.isLocallyConstant_orbit v).comp l).comp_continuous
      (f := fun h ↦ x.out⁻¹ * h * x.out) (by fun_prop)).eventually_eq g
    simpa [matrixCoefficient_apply] using h
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [hU, (eventually_all_finset hfin.toFinset).2 fun x _ ↦ hloc x] with h hh hS x
  refine ⟨?_, hzero h hh x⟩
  by_cases hx : x ∈ hfin.toFinset
  · exact hS x hx
  · rw [hzero h hh x hx, hzero g (mem_of_mem_nhds hU) x hx]

/-- A finitely generated submodule only sees finitely many cosets: there is a finite set of cosets
outside which the matrix coefficients `l (ρ(x⁻¹) w)` of all its elements `w` vanish. -/
private theorem exists_finset_forall_mem_apply_inv_out_eq_zero
    [HasCompactMatrixCoefficientsModCenter ρ] (H : OpenSubgroup G) (hH : Subgroup.center G ≤ H)
    {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors) {W : Submodule A V} (hW : W.FG) :
    ∃ S : Finset (G ⧸ (H : Subgroup G)), ∀ w ∈ W, ∀ x ∉ S, l (ρ x.out⁻¹ w) = 0 := by
  classical
  obtain ⟨s, rfl⟩ := hW
  have hfin (w : V) :=
    HasCompactMatrixCoefficientsModCenter.finite_support_apply_inv_out H hH hl w
  refine ⟨s.biUnion fun w ↦ (hfin w).toFinset, fun w hw x hx ↦ ?_⟩
  have hle : Submodule.span A (s : Set V) ≤ LinearMap.ker (l ∘ₗ ρ x.out⁻¹) :=
    Submodule.span_le.2 fun w hw ↦ by
      by_contra h0
      exact hx (Finset.mem_biUnion.2 ⟨w, hw, by simpa using h0⟩)
  simpa using hle hw

/-- **The character of a representation that is compact modulo the centre, in terms of a matrix
coefficient.** Let `H` be an open subgroup that contains the centre, and let the smooth linear form
`l` and the vector `v` satisfy the normalized orthogonality relation
`∑_x l(ρ(x⁻¹) w) ρ(x) v = w`, where `x` runs over `G ⧸ H`. Suppose that `x⁻¹ h x` tends to infinity
modulo the centre when `h` tends to `g` and `x` tends to infinity modulo the centre. Then the
character of `ρ` has the value `∑_x l(ρ(x⁻¹ g x) v)` at `g`. -/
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
  obtain ⟨S₀, hS₀⟩ := exists_finset_forall_mem_apply_inv_out_eq_zero H hH hl (W := VK)
    (Module.Finite.iff_fg.1 inferInstance)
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
  exact hterm x

end Representation
