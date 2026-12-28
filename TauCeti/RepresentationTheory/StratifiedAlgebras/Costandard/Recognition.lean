/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Flag
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal

/-!
# Recognizing costandards from triangular cokernel flags

Suppose modules `W i` embed in the labelled injective envelopes `E i`, have lower
support and have cokernels filtered by `W j` for `i < j`. Then their images are
the costandard submodules. The resulting isomorphisms respect the embeddings
and turn the given flags into costandard flags.

This is the injective counterpart of the triangular presentation argument in
`TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Recognition`.
It applies to images of dual Verma modules once the embeddings, support and
flags have been supplied. Neither finite length nor a duality is needed here.

## References

* E. Cline, B. Parshall and L. Scott, *Finite dimensional algebras and highest weight
  categories*, Example 3.3(c) and Theorem 3.6.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {W : I → ModuleCat.{v} R}

section

variable [LE I] (E : I → ModuleCat.{v} R) (i : I)

/-- If the quotient by a submodule has a flag by subobjects of excluded injectives,
the submodule contains the costandard. Only the labels of the factors need injectivity. -/
theorem cotraceFamily_le_of_hasFiniteFlag_quotient {s : Set I}
    {F : ExactStructure (ModuleCat.{v} R)} {K : Submodule R (E i)}
    (hK : F.hasFiniteFlag (ObjectProperty.ofObjOn W s) (ModuleCat.of R (E i ⧸ K)))
    (hs : ∀ j ∈ s, ¬ j ≤ i) (hE : ∀ j ∈ s, Injective (E j))
    (hu : ∀ j ∈ s, ∃ u : W j ⟶ E j, Mono u) :
    Module.cotraceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(E j)) (E i) ≤ K := by
  have hz : costandardι E i ≫ ModuleCat.ofHom K.mkQ = 0 := by
    refine hK.hom_eq_zero_of_tgt ?_ _
    intro Z hZ g
    obtain ⟨j, hj, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff W).mp hZ
    obtain ⟨u, hu⟩ := hu j hj
    have := hE j hj
    exact (comp_eq_zero_iff_of_mono (e.hom ≫ u)).mp
      (costandard_hom_eq_zero E i j (hs j hj) _)
  rw [← Submodule.ker_mkQ K, LinearMap.le_ker_iff_comp_subtype_eq_zero]
  simpa only [ModuleCat.hom_comp, costandardι_hom, ModuleCat.hom_ofHom,
    ModuleCat.hom_zero] using congrArg ModuleCat.Hom.hom hz

/-- If every map from `N` to an excluded module `E j` vanishes and the cokernel of
`u : N ⟶ E i` has a flag by subobjects of excluded injectives, the image of `u` is the
costandard submodule of `E i`. The map need not be monic. -/
theorem range_eq_cotraceFamily_of_hasFiniteFlag {N : ModuleCat.{v} R} (u : N ⟶ E i)
    (hN : ∀ j, ¬ j ≤ i → ∀ f : N ⟶ E j, f = 0)
    {s : Set I} (hs : ∀ j ∈ s, ¬ j ≤ i) (hE : ∀ j ∈ s, Injective (E j))
    {F : ExactStructure (ModuleCat.{v} R)}
    (hk : F.hasFiniteFlag (ObjectProperty.ofObjOn W s)
      (ModuleCat.of R (E i ⧸ LinearMap.range u.hom)))
    (hu : ∀ j ∈ s, ∃ v : W j ⟶ E j, Mono v) :
    LinearMap.range u.hom = Module.cotraceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(E j)) (E i) := by
  refine le_antisymm ?_ (cotraceFamily_le_of_hasFiniteFlag_quotient E i hk hs hE hu)
  exact (Module.range_le_cotraceFamily_iff_comp_eq_zero
    (fun j : {j // ¬j ≤ i} ↦ E j) _ _ u).mpr fun j f ↦ hN j j.property (u ≫ f)

end

variable [Preorder I] (D : LabelledCovers.{u, v} R I) {E : I → ModuleCat.{v} R}
  {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i)) [∀ i, Injective (E i)]
  (u : ∀ i, W i ⟶ E i) [∀ i, Mono (u i)] {F : ExactStructure (ModuleCat.{v} R)}

include hι

/-- If `W i` is supported on labels at most `i` and the cokernel of `u i` has a flag
by `W j` with `i < j`, the image of `u i` is the costandard submodule of `E i`. -/
theorem range_eq_cotraceFamily_of_triangular (i : I)
    (hs : D.supportedOn (Set.Iic i) (W i))
    (hk : F.hasFiniteFlag (ObjectProperty.ofObjOn W (Set.Ioi i))
      (ModuleCat.of R (E i ⧸ LinearMap.range (u i).hom))) :
    LinearMap.range (u i).hom =
      Module.cotraceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(E j)) (E i) :=
  range_eq_cotraceFamily_of_hasFiniteFlag E i (u i)
    (fun j hj ↦ D.hom_eq_zero_of_supportedOn (hι j) hs hj)
    (s := Set.Ioi i) (fun _ hj ↦ not_le_of_gt hj) (fun _ _ ↦ inferInstance)
    hk (fun j _ ↦ ⟨u j, inferInstance⟩)

/-- The cokernels of the canonical costandard inclusions inherit the strict upper flags. -/
theorem hasFiniteFlag_costandardObjects_of_triangular
    (hs : ∀ i, D.supportedOn (Set.Iic i) (W i))
    (hk : ∀ i, F.hasFiniteFlag (ObjectProperty.ofObjOn W (Set.Ioi i))
      (ModuleCat.of R (E i ⧸ LinearMap.range (u i).hom))) (i : I) :
    F.hasFiniteFlag (costandardObjects E (Set.Ioi i))
      (ModuleCat.of R (E i ⧸ LinearMap.range (costandardι E i).hom)) := by
  have he := fun j ↦ range_eq_cotraceFamily_of_triangular D hι u j (hs j) (hk j)
  have hW : costandardObjects E (Set.Ioi i) = ObjectProperty.ofObjOn W (Set.Ioi i) :=
    ObjectProperty.ofObjOn_congr fun j _ ↦ ⟨(costandardIsoOfRangeEq E j (u j) (he j)).symm⟩
  rw [hW, costandardι_hom, Submodule.range_subtype, ← he i]
  exact hk i

end TauCeti.StratifiedAlgebras
