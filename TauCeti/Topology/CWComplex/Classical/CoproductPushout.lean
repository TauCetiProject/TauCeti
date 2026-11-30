/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Pushout
public import TauCeti.Topology.CWComplex.Classical.Sigma
public import TauCeti.Topology.Homeomorph.Sigma

/-!
# Gluing a family of relative CW complexes to a space

Let `C a`, for `a` in an index type, be classical relative CW complexes with bases `D a` in
Hausdorff spaces `X a`, and let `P` be a pushout in `TopCat` of the coproduct of the inclusions
`D a → C a` along a map `g : ∐ a, D a → Z`. This is the shape in which several relative cells, or
several disc bundles relative to their sphere bundles, are attached to `Z` at once, each along its
own attaching map. Then `P` is a CW complex relative to the image of `Z`
(`CategoryTheory.IsPushout.sigmaRelCWComplex`) whose `n`-cells are the pairs of an index `a` and an
`n`-cell of `C a` (`CategoryTheory.IsPushout.sigmaRelCWComplexCellEquiv`), and the characteristic
map of such a cell is that of the cell of `C a` followed by the map `C a → P`
(`CategoryTheory.IsPushout.sigmaRelCWComplex_map_apply`).

The coproduct of the inclusions is identified with the inclusion of the base of the disjoint union
of the relative CW complexes (`Topology.RelCWComplex.sigma`), as subsets of `Σ a, X a`, and the
relative CW structure is then that of a pushout of a single relative CW complex
(`CategoryTheory.IsPushout.relCWComplex`). The summands may have cells in different dimensions, and
no CW structure on `Z` is needed.

## Main definitions

In the namespace `CategoryTheory.IsPushout`:

* `sigmaRelCWComplex`: the relative CW structure on a pushout of a coproduct of base inclusions.
* `sigmaRelCWComplexCellEquiv`: its `n`-cells are the `n`-cells of the summands.

## Main results

* `CategoryTheory.IsPushout.sigmaRelCWComplex_map_apply`: its characteristic maps are those of the
  summands followed by the maps `C a → P`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 and the Appendix.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Topology Set Metric Topology.RelCWComplex

namespace CategoryTheory.IsPushout

open TauCeti

variable {ι : Type u} {X : ι → Type u} [∀ a, TopologicalSpace (X a)] [∀ a, T2Space (X a)]
  {C D : ∀ a, Set (X a)} [∀ a, RelCWComplex (C a) (D a)] {Z P : TopCat.{u}}
  {g : (∐ fun a ↦ TopCat.of (D a)) ⟶ Z} {i : (∐ fun a ↦ TopCat.of (C a)) ⟶ P} {j : Z ⟶ P}
  (h : IsPushout (Limits.Sigma.map fun a ↦ relCWBaseInclusion (C a)) g i j)

/-- The coproduct in `TopCat` of subsets `D a` is their disjoint union, as a subset of
`Σ a, X a`. -/
private def coproductIsoSigma (D : ∀ a, Set (X a)) :
    (∐ fun a ↦ TopCat.of (D a)) ≅ TopCat.of (univ.sigma D) :=
  TopCat.sigmaIsoSigma _ ≪≫ TopCat.isoOfHomeo (Homeomorph.Set.univSigma D).symm

omit [∀ a, T2Space (X a)] in
private theorem coe_coproductIsoSigma_hom_ι_apply (D : ∀ a, Set (X a)) (a : ι) (x : D a) :
    ((coproductIsoSigma D).hom ((Sigma.ι (fun a ↦ TopCat.of (D a)) a :) x) : Σ a, X a) =
      ⟨a, x⟩ := by
  rw [coproductIsoSigma, Iso.trans_hom, ConcreteCategory.comp_apply,
    TopCat.sigmaIsoSigma_hom_ι_apply]
  simp

omit [∀ a, T2Space (X a)] in
private theorem coproductIsoSigma_inv_apply (D : ∀ a, Set (X a)) (a : ι) (x : X a)
    (hx : (⟨a, x⟩ : Σ a, X a) ∈ univ.sigma D) :
    (coproductIsoSigma D).inv ⟨⟨a, x⟩, hx⟩ =
      (Sigma.ι (fun a ↦ TopCat.of (D a)) a :) ⟨x, (mem_sigma_iff.1 hx).2⟩ := by
  rw [← Iso.hom_inv_id_apply (coproductIsoSigma D)
    ((Sigma.ι (fun a ↦ TopCat.of (D a)) a :) ⟨x, (mem_sigma_iff.1 hx).2⟩)]
  exact congrArg _ (Subtype.ext
    (coe_coproductIsoSigma_hom_ι_apply D a ⟨x, (mem_sigma_iff.1 hx).2⟩).symm)

omit [∀ a, T2Space (X a)] in
include h in
/-- A pushout of a coproduct of base inclusions is a pushout of the base inclusion of the
disjoint union. -/
private theorem isPushout_relCWBaseInclusion_sigma :
    letI := RelCWComplex.sigma C D
    IsPushout (relCWBaseInclusion (univ.sigma C)) ((coproductIsoSigma D).inv ≫ g)
      ((coproductIsoSigma C).inv ≫ i) j :=
  letI := RelCWComplex.sigma C D
  h.of_iso (coproductIsoSigma D) (coproductIsoSigma C) (.refl _) (.refl _)
    (Sigma.hom_ext _ _ fun a ↦ by
      rw [Sigma.ι_map_assoc]
      refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      -- Both sides send `x : D a` to the point `⟨a, x⟩` of `Σ a, X a`.
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        coe_coproductIsoSigma_hom_ι_apply]
      exact (coe_coproductIsoSigma_hom_ι_apply D a x).symm)
    (by simp) (by simp) (by simp)

/-- **Gluing a family of relative CW complexes, for any pushout square.** Let `C a` be relative
CW complexes with bases `D a` in Hausdorff spaces `X a`, and let `P` be a pushout of the
coproduct `∐ a, D a → ∐ a, C a` of the base inclusions along a map `g : ∐ a, D a → Z`, with maps
`i : ∐ a, C a → P` and `j : Z → P`. Then `P` is a CW complex relative to the image of `j`. Its
`n`-cells are the pairs of an index `a` and an `n`-cell of `C a`
(`CategoryTheory.IsPushout.sigmaRelCWComplexCellEquiv`), with the characteristic maps of `C a`
followed by `i` (`CategoryTheory.IsPushout.sigmaRelCWComplex_map_apply`). -/
@[instance_reducible]
def sigmaRelCWComplex : RelCWComplex (univ : Set P) (range j) :=
  letI := RelCWComplex.sigma C D
  (isPushout_relCWBaseInclusion_sigma h).relCWComplex

/-- The `n`-cells of the relative CW structure on a pushout of `∐ a, D a → ∐ a, C a` are the
pairs of an index `a` and an `n`-cell of `C a`. -/
def sigmaRelCWComplexCellEquiv (n : ℕ) :
    letI := h.sigmaRelCWComplex
    cell (univ : Set P) n ≃ Σ a, cell (C a) n :=
  letI := RelCWComplex.sigma C D
  ((isPushout_relCWBaseInclusion_sigma h).relCWComplexCellEquiv n).trans
    (RelCWComplex.sigmaCellEquiv C D n)

/-- The characteristic map of the cell of a pushout of `∐ a, D a → ∐ a, C a` given by an `n`-cell
`c` of `C a` is the characteristic map of `c` followed by `i` on the summand `C a`. -/
theorem sigmaRelCWComplex_map_apply (n : ℕ) (a : ι) (c : cell (C a) n)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    letI := h.sigmaRelCWComplex
    RelCWComplex.map n ((h.sigmaRelCWComplexCellEquiv n).symm ⟨a, c⟩) x =
      i ((Sigma.ι (fun a ↦ TopCat.of (C a)) a :) ⟨RelCWComplex.map n c x,
        closedCell_subset_complex n c (mem_image_of_mem _ x.property)⟩) := by
  let := RelCWComplex.sigma C D
  refine ((isPushout_relCWBaseInclusion_sigma h).relCWComplex_map_apply n
    ((h.sigmaRelCWComplexCellEquiv n).symm ⟨a, c⟩) x).trans ?_
  have hc : (isPushout_relCWBaseInclusion_sigma h).relCWComplexCellEquiv n
      ((h.sigmaRelCWComplexCellEquiv n).symm ⟨a, c⟩) = (RelCWComplex.sigmaCellEquiv C D n).symm
        ⟨a, c⟩ := by
    rw [sigmaRelCWComplexCellEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  simp only [hc, RelCWComplex.coe_map_sigma, Function.comp_apply, ConcreteCategory.comp_apply]
  exact congrArg i (coproductIsoSigma_inv_apply C a _ _)

end CategoryTheory.IsPushout
