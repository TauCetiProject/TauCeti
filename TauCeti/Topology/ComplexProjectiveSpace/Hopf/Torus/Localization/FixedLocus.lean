/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.TorusBorel.Homotopy
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Localization

/-!
# The localization theorem for the fixed locus at the finite stages

Let the torus `T = (S¹)^ι` act continuously on a compact Hausdorff space `M`, and let
`ETₙ ×_T M → (CPⁿ)^ι` be its `n`-th finite Borel construction
(`TauCeti.ComplexProjectiveSpace.TorusBorel`). Let `F` be a space on which `T` acts trivially,
such as the fixed locus `M^T`, mapped equivariantly into `M`. The Borel construction of `F` is the
product `(CPⁿ)^ι × F`, and the map of Borel constructions induces the restriction

`ρ : H*(ETₙ ×_T M; ℤ) → H*((CPⁿ)^ι × F; ℤ)`.

This file proves the localization theorem of Atiyah–Bott and Quillen in this form: if `F` is an
equivariant deformation retract of an invariant open neighbourhood `V` of the fixed locus, then
there are finitely many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, with product
`e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of `(CPⁿ)^ι`, such that for every `n` the
kernel and the cokernel of `ρ` are killed by `e`
(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul`, in the
namespace `TauCeti.ComplexProjectiveSpace`):

* if `ρ y = 0`, then `π^* e * y = 0`, for the projection `π : ETₙ ×_T M → (CPⁿ)^ι`;
* every class `z` of `(CPⁿ)^ι × F` has `pr₁^* e * z` in the image of `ρ`.

The weights do not depend on `n`. Here `c ∈ H²(CPⁿ; ℤ)` is the first Chern class of the Hopf line
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`) and `pᵢ : (CPⁿ)^ι → CPⁿ` are the
projections, so `∑ᵢ aᵢ pᵢ^* c` is the first Chern class of the line of the character
`t ↦ ∏ᵢ tᵢ ^ aᵢ`. So, once the nonzero weights are inverted, the equivariant cohomology of `M`
becomes that of `F`. The statement is integral and holds at each finite stage; this file does not
construct the stable equivariant cohomology or its localization at the weights.

The hypothesis on `F` is a condition on how the fixed locus sits in `M`, and the space `M` is
otherwise arbitrary. For a smooth torus action on a compact manifold it holds for `F = M^T`,
through the equivariant normal exponential map of the fixed locus for an invariant metric.

The proof composes two comparisons.

* **`M` and `V`.** Nonzero weights kill the kernel and the cokernel of the restriction
  `H*(ETₙ ×_T M; ℤ) → H*(ETₙ ×_T V; ℤ)`
  (`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_mul`, in the
  namespace `TauCeti.ComplexProjectiveSpace`), since the torus has no fixed points on the compact
  complement of `V`.
* **`V` and `F`.** The equivariant deformation retraction makes the map
  `(CPⁿ)^ι × F → ETₙ ×_T V` an isomorphism on cohomology in every degree
  (`isIso_singularCohomologyMap_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm`, in the namespace
  `TauCeti.ComplexProjectiveSpace`), hence on the cohomology rings
  (`TopCat.bijective_singularCohomologyAlgHom`), and it lies over `(CPⁿ)^ι`, so it carries
  `π_V^* e` to `pr₁^* e`.

## Main results

* `exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul`, in the
  namespace `TauCeti.ComplexProjectiveSpace`: the localization theorem at the finite stages.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, Chapter III.
-/

public section

noncomputable section

open Bundle CategoryTheory ContinuousMap Metric MonoidalCategory TauCeti.AssociatedBundle

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} [Fintype ι] {M : Type} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-- **The localization theorem at the finite stages.** Let the torus `T = (S¹)^ι` act
continuously on a compact Hausdorff space `M`, and let `V ⊆ M` be an invariant open set
containing every fixed point. Let `T` act trivially on a space `F`, and let `i : F → V` and
`r : V → F` be continuous equivariant maps with `r ∘ i = id` and `i ∘ r` joined to the identity of
`V` by a homotopy through equivariant maps, as for an equivariant deformation retraction of `V`
onto the fixed locus `F = M^T`. Then there are finitely many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`,
with product `e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of `(CPⁿ)^ι`, such that for
every `n` the restriction `ρ : H*(ETₙ ×_T M; ℤ) → H*((CPⁿ)^ι × F; ℤ)` along the map of Borel
constructions `(CPⁿ)^ι × F → ETₙ ×_T M` has kernel and cokernel killed by `e`:

* if `ρ y = 0`, then `π^* e * y = 0`;
* for every class `z` of `(CPⁿ)^ι × F`, the product `pr₁^* e * z` lies in the image of `ρ`.

The weights do not depend on `n`. -/
theorem exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul
    [CompactSpace M] [T2Space M] (V : SubMulAction (ι → sphere (0 : ℂ) 1) M)
    (hV : IsOpen (V : Set M)) (hfix : ∀ v : M, (∀ t : ι → sphere (0 : ℂ) 1, t • v = v) → v ∈ V)
    {F : Type} [TopologicalSpace F] [MulAction (ι → sphere (0 : ℂ) 1) F]
    [ContinuousSMul (ι → sphere (0 : ℂ) 1) F] (hF : ∀ (t : ι → sphere (0 : ℂ) 1) (v : F), t • v = v)
    (i : F →[ι → sphere (0 : ℂ) 1] V) (r : V →[ι → sphere (0 : ℂ) 1] F) (hi : Continuous i)
    (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
    (hH : ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : V), H (s, t • v) = t • H (s, v)) :
    ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      (∀ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι n)) (V.subtype.comp i) ∘
              (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hF).symm,
            (continuous_totalSpaceMap _ (continuous_subtypeVal.comp hi)).comp
              (Homeomorph.continuous _)⟩) y = 0 →
        TopCat.singularCohomologyAlgHom
          (AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M)
          (l.map fun a ↦ DirectSum.of _ 2
            ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
              (∑ i, a i • TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
                (hopfLineFirstChernClass n)))).prod * y = 0) ∧
      ∀ z, ∃ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι n)) (V.subtype.comp i) ∘
              (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hF).symm,
            (continuous_totalSpaceMap _ (continuous_subtypeVal.comp hi)).comp
              (Homeomorph.continuous _)⟩) y =
          TopCat.singularCohomologyAlgHom
            (TopCat.ofHom (ContinuousMap.fst : C((ι → ComplexProjectiveSpace n) × F, _)))
            (l.map fun a ↦ DirectSum.of _ 2
              ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
                (∑ i, a i • TopCat.singularCohomologyMap
                  (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))
                  2 (hopfLineFirstChernClass n)))).prod * z := by
  obtain ⟨l, hl, hloc⟩ :=
    exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_mul V hV hfix
  refine ⟨l, hl, fun n ↦ ?_⟩
  -- The Borel map `β : (CPⁿ)^ι × F → ETₙ ×_T V` of the retraction and the restriction to `V`.
  set β : TopCat.of ((ι → ComplexProjectiveSpace n) × F) ⟶
      TopCat.of (TotalSpace V (TorusBorel ι n V)) :=
    TopCat.ofHom ⟨totalSpaceMap i ∘
      (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hF).symm,
      (continuous_totalSpaceMap i hi).comp (Homeomorph.continuous _)⟩
  have hbij : Function.Bijective (TopCat.singularCohomologyAlgHom (k := ℤ) β) :=
    TopCat.bijective_singularCohomologyAlgHom β
      (isIso_singularCohomologyMap_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm ℤ ℤ
        (𝟙_ (ModuleCat ℤ)) hF i r hi hr hri H hH)
  -- The Borel map of `F → M` factors through `β`, and `β` lies over `(CPⁿ)^ι`.
  have hcomp : TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι n))
      (V.subtype.comp i) ∘ (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hF).symm,
      (continuous_totalSpaceMap _ (continuous_subtypeVal.comp hi)).comp
        (Homeomorph.continuous _)⟩ =
      β ≫ TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι n)) V.subtype,
        continuous_totalSpaceMap _ continuous_subtypeVal⟩ := by
    refine TopCat.hom_ext (ContinuousMap.ext fun y ↦ ?_)
    simp only [β, TopCat.hom_comp, TopCat.hom_ofHom, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Function.comp_apply]
    exact totalSpaceMap_comp i V.subtype _
  have hproj : β ≫ AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1)
      (MapFiber (torusModelProj ι n)) V = TopCat.ofHom ContinuousMap.fst := by
    refine TopCat.hom_ext (ContinuousMap.ext fun y ↦ ?_)
    simp only [β, TopCat.hom_comp, TopCat.hom_ofHom, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Function.comp_apply, totalSpaceMap_proj, ContinuousMap.fst_apply]
    exact (fst_prodHomeomorphOfTrivial (P := MapFiber (torusModelProj ι n)) hF _).symm.trans
      (congrArg Prod.fst (Homeomorph.apply_symm_apply _ y))
  rw [hcomp, TopCat.singularCohomologyAlgHom_comp, ← hproj, TopCat.singularCohomologyAlgHom_comp]
  refine ⟨fun y hy ↦ (hloc n).1 y (hbij.1 (hy.trans (map_zero _).symm)), fun z ↦ ?_⟩
  obtain ⟨z', rfl⟩ := hbij.2 z
  obtain ⟨y, hy⟩ := (hloc n).2 z'
  exact ⟨y, by rw [AlgHom.comp_apply, hy, map_mul, AlgHom.comp_apply]⟩

end TauCeti.ComplexProjectiveSpace
