/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pontryagin.ClosedSubgroup
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.VectorBundle.Associated.Circle.Cover

/-!
# Nonzero weights kill the equivariant cohomology of a torus space without fixed points

Let `T = (S¹)^ι` be the torus of a finite type `ι`, and let `ETₙ ×_T M → (CPⁿ)^ι` be the `n`-th
finite Borel construction of a space `M` with a continuous action of `T`
(`TauCeti.ComplexProjectiveSpace.TorusBorel`). Write `pᵢ : (CPⁿ)^ι → CPⁿ` for the projections and
`c ∈ H²(CPⁿ; ℤ)` for the first Chern class of the Hopf line
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`), so that a weight `a ∈ ℤ^ι` has the
class `∑ᵢ aᵢ pᵢ^* c ∈ H²((CPⁿ)^ι; ℤ)`, the first Chern class of the line of the character
`t ↦ ∏ᵢ tᵢ ^ aᵢ` (`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_prod_zpow`).

This file proves that if `M` is compact Hausdorff and `T` has no fixed point in `M`, then there
are finitely many **nonzero** weights `a¹, …, aʳ` whose product kills the equivariant cohomology of
`M` at every finite stage:

`π^* ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c) = 0` in the integral cohomology ring of `ETₙ ×_T M`, for every `n`

(`exists_forall_ne_zero_singularCohomologyAlgHom_projHom_list_prod_eq_zero`, in the namespace
`TauCeti.ComplexProjectiveSpace`).
The weights do not depend on `n`, so their product is one class of the cohomology of the
classifying space, read at every stage. Since the cohomology of `ETₙ ×_T M` is a module over that
of `(CPⁿ)^ι` through `π^*` and cup product, this says that the equivariant cohomology of a compact
torus space without fixed points is torsion for the nonzero weights. This is the vanishing on which
the localization theorem of Atiyah–Bott and Quillen rests: after inverting the nonzero weights, the
equivariant cohomology of a compact torus space is concentrated on its fixed locus.

The proof has three steps.

* **A weight for each stabilizer.** The stabilizer of a point `v` is a closed subgroup of `T`, and
  it is proper since `v` is not fixed. So some nonzero weight `aᵥ` has its character trivial on
  it (`TauCeti.exists_ne_zero_circleProductCharacter_mem_pontryaginAnnihilator`).
* **A finite cover.** By compactness, finitely many continuous functions `Fᵥ : M → ℂ` of weights
  `aᵥ` have no common zero (`IsCompact.exists_finset_smul_eq_mul_ne_zero`).
* **Assembly.** The product of the classes of their weights then pulls back to zero on the Borel
  construction (`singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero`, in
  the namespace `TauCeti.PrincipalBundle`).

The hypothesis on fixed points cannot be dropped: if `T` acts trivially on a nonempty `M`, the
Borel construction is `(CPⁿ)^ι × M` and `π^*` is injective, so no product of nonzero weights
vanishes on it once `n` is large.

## Main results

* `exists_forall_ne_zero_singularCohomologyAlgHom_projHom_list_prod_eq_zero`, in the namespace
  `TauCeti.ComplexProjectiveSpace`: a product of nonzero weights kills the equivariant cohomology
  of a compact Hausdorff torus space without fixed points, at every finite stage.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
-/

public section

noncomputable section

open Metric MulAction

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} [Fintype ι] {M : Type} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-- **Nonzero weights kill the equivariant cohomology of a torus space without fixed points.**
Let the torus `T = (S¹)^ι` act continuously on a compact Hausdorff space `M` without fixed points.
Then there are finitely many nonzero weights `a¹, …, aʳ ∈ ℤ^ι` such that, for every `n`, the
product `∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` of their classes in the integral cohomology ring of `(CPⁿ)^ι` pulls
back to zero along the projection `ETₙ ×_T M → (CPⁿ)^ι` of the `n`-th finite Borel construction.
-/
theorem exists_forall_ne_zero_singularCohomologyAlgHom_projHom_list_prod_eq_zero
    [CompactSpace M] [T2Space M] (hM : ∀ v : M, ∃ t : ι → sphere (0 : ℂ) 1, t • v ≠ v) :
    ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      TopCat.singularCohomologyAlgHom
        (AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M)
        (l.map fun a ↦ DirectSum.of _ 2
          ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
            (∑ i, a i • TopCat.singularCohomologyMap
              (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
              (hopfLineFirstChernClass n)))).prod = 0 := by
  -- The stabilizer of each point is a proper closed subgroup, so a nonzero weight is trivial on it.
  have hw (v : M) : ∃ a : ι → ℤ, a ≠ 0 ∧
      ∀ t ∈ stabilizer (ι → sphere (0 : ℂ) 1) v, ∏ i, torusCoordinate i t ^ a i = 1 := by
    have hclosed : IsClosed (stabilizer (ι → sphere (0 : ℂ) 1) v : Set (ι → sphere (0 : ℂ) 1)) :=
      isClosed_stabilizer (continuous_id.smul continuous_const)
    have htop : stabilizer (ι → sphere (0 : ℂ) 1) v ≠ ⊤ := fun h ↦ by
      obtain ⟨t, ht⟩ := hM v
      exact ht (mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top t))
    obtain ⟨a, ha, haH⟩ :=
      exists_ne_zero_circleProductCharacter_mem_pontryaginAnnihilator hclosed htop
    refine ⟨a, ha, fun t ht ↦ ?_⟩
    -- The character of `a` on `(S¹)^ι`, read through the definitional equality of `Circle` with
    -- `sphere (0 : ℂ) 1`, sends `t` to `∏ᵢ tᵢ ^ aᵢ`.
    simpa using (circleProductCharacter_apply a t).symm.trans
      (Subgroup.mem_pontryaginAnnihilator.1 haH t ht)
  choose a ha haH using hw
  let χ (v : M) : (ι → sphere (0 : ℂ) 1) →ₜ* Circle := ∏ i, torusCoordinate i ^ a v i
  have hχ (v : M) (t : ι → sphere (0 : ℂ) 1) : χ v t = ∏ i, torusCoordinate i t ^ a v i := by
    simp [χ]
  -- Finitely many functions of these weights have no common zero.
  obtain ⟨s, F, -, hFχ, hcover⟩ := isCompact_univ.exists_finset_smul_eq_mul_ne_zero
    (χ := fun v ↦ (χ v : (ι → sphere (0 : ℂ) 1) →* Circle)) (fun v _ ↦ (χ v).continuous)
    fun v _ t ht ↦ (hχ v t).trans (haH v t ht)
  refine ⟨s.toList.map a, ?_, fun n ↦ ?_⟩
  · simpa using fun v _ ↦ ha v
  · -- Each weight class is the first Chern class of the line of the weight's character.
    simp_rw [← characterFirstChernClass_torusModel_prod_zpow, List.map_map]
    refine
      PrincipalBundle.singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero
      (MapFiber (torusModelProj ι n)) χ (F := fun v ↦ F v) (l := s.toList)
      (fun v _ ↦ (F v).continuous) (fun v hv ↦ hFχ v (Finset.mem_toList.1 hv)) fun x ↦ ?_
    obtain ⟨v, hv, hx⟩ := hcover x (Set.mem_univ x)
    exact ⟨v, Finset.mem_toList.2 hv, hx⟩

end TauCeti.ComplexProjectiveSpace
