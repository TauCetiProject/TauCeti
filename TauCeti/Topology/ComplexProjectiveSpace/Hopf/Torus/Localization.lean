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
# Nonzero weights kill the equivariant cohomology of a torus space away from its fixed points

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

When `M` has fixed points, the same argument applies to the compact complement of an invariant
open set `V` containing them. Its result is the comparison of `M` with `V` on which the
localization theorem rests: there are nonzero weights whose product `e` kills the kernel and the
cokernel of the restriction `ρ : H*(ETₙ ×_T M; ℤ) → H*(ETₙ ×_T V; ℤ)` at every finite stage. That
is, `π^* e * y = 0` whenever `ρ y = 0`, and `π_V^* e * z` lies in the image of `ρ` for every class
`z` of `ETₙ ×_T V`
(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_mul`). Here the
functions `Fᵥ` have no common zero outside `V`, and the restriction compares the cohomology of
`ETₙ ×_T M` with that of the open subset `ETₙ ×_T V`, through Mayer–Vietoris for the cover by
`ETₙ ×_T V` and the Borel constructions of the sets `{Fᵥ ≠ 0}`
(`singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_mul_eq_zero` and
`exists_singularCohomologyAlgHom_totalSpaceMap_eq_list_prod_characterFirstChernClass_mul`, in the
namespace `TauCeti.PrincipalBundle`). The fixed-point-free statement is the case `V = ∅`.

## Main results

* `exists_forall_ne_zero_singularCohomologyAlgHom_projHom_list_prod_eq_zero`, in the namespace
  `TauCeti.ComplexProjectiveSpace`: a product of nonzero weights kills the equivariant cohomology
  of a compact Hausdorff torus space without fixed points, at every finite stage.
* `exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_mul`, in the namespace
  `TauCeti.ComplexProjectiveSpace`: for an invariant open set `V` containing the fixed points of a
  compact Hausdorff torus space `M`, a product of nonzero weights kills the kernel and the cokernel
  of the restriction from the equivariant cohomology of `M` to that of `V`, at every finite stage.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
-/

public section

noncomputable section

open Metric MulAction Bundle

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} [Fintype ι] {M : Type} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-- On a compact set `K` of points that the torus moves, finitely many continuous functions
`F_v : M → ℂ`, `v ∈ s`, of nonzero weights `a_v`, `F_v (t • y) = (∏ᵢ tᵢ ^ a_vᵢ) F_v(y)`, have no
common zero. -/
private theorem exists_finset_ne_zero_smul_eq_prod_zpow_mul_ne_zero [CompactSpace M] [T2Space M]
    {K : Set M} (hK : IsCompact K) (hKfix : ∀ v ∈ K, ∃ t : ι → sphere (0 : ℂ) 1, t • v ≠ v) :
    ∃ (s : Finset M) (a : M → ι → ℤ) (F : M → C(M, ℂ)), (∀ v ∈ s, a v ≠ 0) ∧
      (∀ v ∈ s, ∀ (t : ι → sphere (0 : ℂ) 1) (y : M),
        F v (t • y) = ((∏ i, torusCoordinate i ^ a v i : (ι → sphere (0 : ℂ) 1) →ₜ* Circle) t) *
          F v y) ∧
      ∀ y ∈ K, ∃ v ∈ s, F v y ≠ 0 := by
  -- The stabilizer of each point of `K` is a proper closed subgroup, so a nonzero weight is
  -- trivial on it.
  have hw (v : M) : ∃ a : ι → ℤ, v ∈ K → a ≠ 0 ∧
      ∀ t ∈ stabilizer (ι → sphere (0 : ℂ) 1) v, ∏ i, torusCoordinate i t ^ a i = 1 := by
    by_cases hv : v ∈ K
    · have hclosed :
          IsClosed (stabilizer (ι → sphere (0 : ℂ) 1) v : Set (ι → sphere (0 : ℂ) 1)) :=
        isClosed_stabilizer (continuous_id.smul continuous_const)
      have htop : stabilizer (ι → sphere (0 : ℂ) 1) v ≠ ⊤ := fun h ↦ by
        obtain ⟨t, ht⟩ := hKfix v hv
        exact ht (mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top t))
      obtain ⟨a, ha, haH⟩ :=
        exists_ne_zero_circleProductCharacter_mem_pontryaginAnnihilator hclosed htop
      refine ⟨a, fun _ ↦ ⟨ha, fun t ht ↦ ?_⟩⟩
      -- The character of `a` on `(S¹)^ι`, read through the definitional equality of `Circle` with
      -- `sphere (0 : ℂ) 1`, sends `t` to `∏ᵢ tᵢ ^ aᵢ`.
      simpa using (circleProductCharacter_apply a t).symm.trans
        (Subgroup.mem_pontryaginAnnihilator.1 haH t ht)
    · exact ⟨0, fun h ↦ (hv h).elim⟩
  choose a ha using hw
  let χ (v : M) : (ι → sphere (0 : ℂ) 1) →ₜ* Circle := ∏ i, torusCoordinate i ^ a v i
  have hχ (v : M) (t : ι → sphere (0 : ℂ) 1) : χ v t = ∏ i, torusCoordinate i t ^ a v i := by
    simp [χ]
  -- Finitely many functions of these weights have no common zero on `K`.
  obtain ⟨s, F, hsK, hFχ, hcover⟩ := hK.exists_finset_smul_eq_mul_ne_zero
    (χ := fun v ↦ (χ v : (ι → sphere (0 : ℂ) 1) →* Circle)) (fun v _ ↦ (χ v).continuous)
    fun v hv t ht ↦ (hχ v t).trans ((ha v hv).2 t ht)
  exact ⟨s, a, F, fun v hv ↦ (ha v (hsK hv)).1, hFχ, hcover⟩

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
  obtain ⟨s, a, F, ha, hFχ, hcover⟩ :=
    exists_finset_ne_zero_smul_eq_prod_zpow_mul_ne_zero isCompact_univ fun v _ ↦ hM v
  refine ⟨s.toList.map a, ?_, fun n ↦ ?_⟩
  · simpa using ha
  · -- Each weight class is the first Chern class of the line of the weight's character.
    simp_rw [← characterFirstChernClass_torusModel_prod_zpow, List.map_map]
    refine
      PrincipalBundle.singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero
      (MapFiber (torusModelProj ι n)) (fun v ↦ ∏ i, torusCoordinate i ^ a v i)
      (F := fun v ↦ F v) (l := s.toList) (fun v _ ↦ (F v).continuous)
      (fun v hv ↦ hFχ v (Finset.mem_toList.1 hv)) fun x ↦ ?_
    obtain ⟨v, hv, hx⟩ := hcover x (Set.mem_univ x)
    exact ⟨v, Finset.mem_toList.2 hv, hx⟩

open PrincipalBundle in
/-- **Nonzero weights kill the kernel and cokernel of the restriction to a neighbourhood of the
fixed locus.** Let the torus `T = (S¹)^ι` act continuously on a compact Hausdorff space `M`, and
let `V ⊆ M` be an invariant open set containing every fixed point. Then there are finitely many
nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, with product `e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral
cohomology ring of `(CPⁿ)^ι`, such that for every `n` the restriction
`ρ : H*(ETₙ ×_T M; ℤ) → H*(ETₙ ×_T V; ℤ)` of the `n`-th finite Borel constructions has kernel and
cokernel killed by `e`:

* if `ρ y = 0`, then `π^* e * y = 0`;
* for every class `z` of `ETₙ ×_T V`, the product `π_V^* e * z` lies in the image of `ρ`.

The weights do not depend on `n`. -/
theorem exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_mul
    [CompactSpace M] [T2Space M] (V : SubMulAction (ι → sphere (0 : ℂ) 1) M)
    (hV : IsOpen (V : Set M)) (hfix : ∀ v : M, (∀ t : ι → sphere (0 : ℂ) 1, t • v = v) → v ∈ V) :
    ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      (∀ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨AssociatedBundle.totalSpaceMap
            (P := MapFiber (torusModelProj ι n)) V.subtype,
            AssociatedBundle.continuous_totalSpaceMap _ continuous_subtypeVal⟩) y = 0 →
        TopCat.singularCohomologyAlgHom
          (AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M)
          (l.map fun a ↦ DirectSum.of _ 2
            ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
              (∑ i, a i • TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
                (hopfLineFirstChernClass n)))).prod * y = 0) ∧
      ∀ z, ∃ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨AssociatedBundle.totalSpaceMap
            (P := MapFiber (torusModelProj ι n)) V.subtype,
            AssociatedBundle.continuous_totalSpaceMap _ continuous_subtypeVal⟩) y =
          TopCat.singularCohomologyAlgHom
            (AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) V)
            (l.map fun a ↦ DirectSum.of _ 2
              ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
                (∑ i, a i • TopCat.singularCohomologyMap
                  (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))
                  2 (hopfLineFirstChernClass n)))).prod * z := by
  -- The torus moves every point of the compact complement of `V`.
  have hKfix (v : M) (hv : v ∈ (V : Set M)ᶜ) : ∃ t : ι → sphere (0 : ℂ) 1, t • v ≠ v := by
    by_contra h
    exact hv (hfix v fun t ↦ by_contra fun ht ↦ h ⟨t, ht⟩)
  obtain ⟨s, a, F, ha, hFχ, hcover⟩ :=
    exists_finset_ne_zero_smul_eq_prod_zpow_mul_ne_zero hV.isClosed_compl.isCompact hKfix
  have hl (x : M) (hx : x ∉ V) : ∃ v ∈ s.toList, F v x ≠ 0 := by
    obtain ⟨v, hv, hxv⟩ := hcover x hx
    exact ⟨v, Finset.mem_toList.2 hv, hxv⟩
  refine ⟨s.toList.map a, by simpa using ha, fun n ↦ ⟨fun y hy ↦ ?_, fun z ↦ ?_⟩⟩
  -- Each weight class is the first Chern class of the line of the weight's character.
  · simp_rw [← characterFirstChernClass_torusModel_prod_zpow, List.map_map]
    exact singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_mul_eq_zero
      (MapFiber (torusModelProj ι n)) (fun v ↦ ∏ i, torusCoordinate i ^ a v i)
      (F := fun v ↦ F v) (fun v _ ↦ (F v).continuous)
      (fun v hv ↦ hFχ v (Finset.mem_toList.1 hv)) V hV hl hy
  · simp_rw [← characterFirstChernClass_torusModel_prod_zpow, List.map_map]
    exact exists_singularCohomologyAlgHom_totalSpaceMap_eq_list_prod_characterFirstChernClass_mul
      (MapFiber (torusModelProj ι n)) (fun v ↦ ∏ i, torusCoordinate i ^ a v i)
      (F := fun v ↦ F v) (fun v _ ↦ (F v).continuous)
      (fun v hv ↦ hFχ v (Finset.mem_toList.1 hv)) V hV hl z

end TauCeti.ComplexProjectiveSpace
