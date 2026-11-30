/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Fiberwise
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.ThomMap

/-!
# Naturality of the twisted Thom isomorphism along fibrewise isomorphisms

Let `E` and `E'` be real vector bundles of rank `r` over a common base `B`, let `k` be a
commutative ring, `ℤ` included, and let `φ b : E'_b ≃ E_b` be a fibrewise isomorphism whose
total-space map is continuous, with map of Thom pairs `Φ : (E', E'₀) ⟶ (E, E₀)`
(`TauCeti.thomPairMapOfFiberwise`). The bundles need not be orientable. Their Thom isomorphisms
with coefficients in the orientation local systems,

`Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)`,

are descended from the orientation double covers
(`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyIsoTwistedHomologyOfClass`). This
file proves that they commute with `Φ` and with the isomorphism `o(E') ≅ o(E)` of orientation local
systems induced by `φ` (`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`):

`Hₚ₊ᵣ(E', E'₀; k) ⟶ Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` equals
`Hₚ₊ᵣ(E', E'₀; k) ≅ Hₚ(B; o(E') ⊗ k) ⟶ Hₚ(B; o(E) ⊗ k)`,

for Thom classes with coefficients in the orientation systems which correspond under `Φ`, such as
the canonical ones (`TauCeti.twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass`). Over
`ℤ` the twisted groups can have torsion, so this is more than a statement about ranks.

The statement holds already for the chain maps `C(E, E₀; k) ⟶ C(B; o(E) ⊗ k)[r]` inducing the
isomorphisms (`TauCeti.VectorBundleOrientationCover.thomPairTwistedChainMap`), defined from a
cocycle `φ_E` of the Thom pair of the pull-back of `E` to its orientation cover which the deck
involution negates. Let `Ψ` be the lift of `φ` to the Thom pairs of the orientation covers
(`TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise`) and `q`, `q'` the maps from
the Thom pairs of the covers to those of `E` and `E'`. Since `q'_*` is onto on chains
(`TauCeti.VectorBundleOrientationCover.epi_singularChainComplexMap_coverThomPairMap`) and
`Ψ ≫ q = q' ≫ Φ`, it suffices to compare the two sides on chains `q'_* x`, where the chain-level
Thom map is a cap product on the cover followed by reading chains of the cover as twisted chains
of `B` (in the namespace `TauCeti.VectorBundleOrientationCover`,
`singularChainComplexMap_coverThomPairMap_comp_thomPairTwistedChainMap`).
The cap product is natural in `Ψ` (`TopPair.pushforwardCapChainMap_naturality`) and the reading of
chains of the covers is natural in `φ`
(`TauCeti.VectorBundleOrientationCover.coverSignChainMap_naturality_of_fiberwise`).

## Main results

In the namespace `TauCeti.VectorBundleOrientationCover`:

* `thomPairTwistedChainMap_naturality_of_fiberwise`: the chain-level Thom maps of cocycles
  related by `Ψ` commute with `Φ` and the change of coefficients `o(E') ≅ o(E)`.
* `thomPairSingularHomologyIsoTwistedHomology_hom_naturality_of_fiberwise`: the same for the Thom
  isomorphisms of semi-invariant Thom cocycles.
* `thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_of_fiberwise`: the same for the
  Thom isomorphisms of twisted classes related by `Φ`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism and bundle maps) and §12 (the orientation double
  cover).
* E. H. Spanier, *Algebraic Topology*, McGraw-Hill (1966), Chapter 5, Section 7 (the Thom
  isomorphism with local coefficients).
-/

public section

noncomputable section

open Bundle CategoryTheory Module TauCeti.LocalCoefficientSystem

namespace TauCeti.VectorBundleOrientationCover

universe w

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E E' : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']
  {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F) {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
  (k : Type w) [CommRing k]

-- The actions of `ℤˣ` on the Thom pairs of the orientation covers through which
-- `thomPairTwistedChainMap` and `TopPair.IsSemiInvariantCocycle` are read.
attribute [local instance] instMulActionCoverThomPairFst instMulActionCoverThomPairSnd
  instContinuousConstSMulCoverThomPairFst instContinuousConstSMulCoverThomPairSnd

/-- **The chain-level twisted Thom map is natural in fibrewise isomorphisms.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism with map of Thom pairs `Φ` and lift `Ψ` to the Thom
pairs of the pull-backs to the orientation covers (`coverThomPairMapOfFiberwise`). For
semi-invariant relative cocycles `φ_E` and `φ_{E'}` of degree `r` of these Thom pairs with
`Ψ^* φ_E = φ_{E'}`, pushing chains forward along `Φ` and applying the chain-level Thom map
`thomPairTwistedChainMap` of `φ_E` is applying that of `φ_{E'}` and changing coefficients along
the isomorphism `o(E') ≅ o(E)` induced by `φ` (`signLocalSystemIsoOfFiberwise`). -/
theorem thomPairTwistedChainMap_naturality_of_fiberwise
    {φE : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    {φE' : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E'))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hφE : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) φE)
    (hφE' : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) φE')
    (h : HomologicalComplex.cyclesMap (TopPair.singularCochainComplexMap
      (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)) (finrank ℝ F) φE =
        φE') :
    TopPair.singularChainComplexMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) ≫ thomPairTwistedChainMap F E hι k hφE =
      thomPairTwistedChainMap F E' hι k hφE' ≫
        HomologicalComplex.extendMap
          (twistedChainComplexCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv)
          (ComplexShape.embeddingDownNatAdd (finrank ℝ F)) := by
  have := epi_singularChainComplexMap_coverThomPairMap F E' hι k
  -- Every relative chain of `(E', E'₀)` lifts to the orientation cover, where `Ψ ≫ q = q' ≫ Φ`
  -- and the chain-level Thom maps are cap products followed by `coverSignChainMap`.
  rw [← cancel_epi (TopPair.singularChainComplexMap (coverThomPairMap F E' ι) (ModuleCat.of k k)),
    ← TopPair.singularChainComplexMap_comp_assoc,
    ← coverThomPairMapOfFiberwise_comp_coverThomPairMap (g := ContinuousMap.id B) hι hφ,
    TopPair.singularChainComplexMap_comp_assoc,
    singularChainComplexMap_coverThomPairMap_comp_thomPairTwistedChainMap,
    reassoc_of% singularChainComplexMap_coverThomPairMap_comp_thomPairTwistedChainMap,
    -- the cap product with `φ_E` pulled back along `Ψ`, which covers the map of orientation covers
    reassoc_of% (TopPair.pushforwardCapChainMap_naturality
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)) (thomPairProj F _)
      (ModuleCat.of k k) (finrank ℝ F) _ (thomPairProj F _) _
      (coverThomPairMapOfFiberwise_fst_comp_thomPairProj (g := ContinuousMap.id B) hι hφ)
      ((TopPair.singularCochainComplex
          (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
          (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles (finrank ℝ F) φE)
      (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles _ _ φE)),
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    coverSignChainMap_naturality_of_fiberwise]
  -- What remains is `Ψ^* φ_E = φ_{E'}` on the underlying cochains.
  subst h
  have hi := congr(ModuleCat.Hom.hom $(HomologicalComplex.cyclesMap_i
    (TopPair.singularCochainComplexMap
      (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)) (finrank ℝ F)) φE)
  congr 2
  exact hi.symm

/-- **The twisted Thom isomorphism of a semi-invariant Thom cocycle is natural in fibrewise
isomorphisms.** For a fibrewise isomorphism `φ b : E'_b ≃ E_b` with map of Thom pairs `Φ` and
lift `Ψ` to the orientation covers, and semi-invariant Thom cocycles `φ_E`, `φ_{E'}` of the
pull-backs to the orientation covers with `Ψ^* φ_E = φ_{E'}`, the square

`Hₚ₊ᵣ(E', E'₀; k) ≅ Hₚ(B; o(E') ⊗ k)`, `Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)`

of `thomPairSingularHomologyIsoTwistedHomology` commutes with `Φ_*` and the change of coefficients
along the isomorphism `o(E') ≅ o(E)` induced by `φ`. -/
theorem thomPairSingularHomologyIsoTwistedHomology_hom_naturality_of_fiberwise
    {φE : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    {φE' : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E'))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hφE : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) φE)
    (hφE' : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) φE')
    (huE : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      ((TopPair.singularCochainComplex
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ (finrank ℝ F) φE))
    (huE' : IsThomClass F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E')
      ((TopPair.singularCochainComplex
        (thomPair F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E'))
        (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ (finrank ℝ F) φE'))
    (h : HomologicalComplex.cyclesMap (TopPair.singularCochainComplexMap
      (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)) (finrank ℝ F) φE =
        φE') (p : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
      (thomPairSingularHomologyIsoTwistedHomology F E hι k hφE huE p).hom =
    (thomPairSingularHomologyIsoTwistedHomology F E' hι k hφE' huE' p).hom ≫
      twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  rw [thomPairSingularHomologyIsoTwistedHomology_hom,
    thomPairSingularHomologyIsoTwistedHomology_hom, Category.assoc,
    ← HomologicalComplex.extendHomologyIso_hom_naturality,
    ← HomologicalComplex.homologyMap_comp_assoc, ← HomologicalComplex.homologyMap_comp_assoc,
    ← thomPairTwistedChainMap_naturality_of_fiberwise hι hφ k hφE hφE' h]

/-- **The twisted Thom isomorphism of a class is natural in fibrewise isomorphisms.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism with map of Thom pairs `Φ`, and let
`U ∈ Hʳ(E, E₀; π^*o(E), k)` and `U' ∈ Hʳ(E', E'₀; π'^*o(E'), k)` be classes whose lifts to the
orientation covers are Thom classes, with `U'` the pull-back of `U` along `Φ`, read with
coefficients in `π'^*o(E')` (`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`). Then
`Φ_* : Hₚ₊ᵣ(E', E'₀; k) ⟶ Hₚ₊ᵣ(E, E₀; k)` followed by the Thom isomorphism of `U` is the Thom
isomorphism of `U'` followed by the change of coefficients `Hₚ(B; o(E') ⊗ k) ⟶ Hₚ(B; o(E) ⊗ k)`
along the isomorphism induced by `φ`. The Thom classes with coefficients in the orientation systems
correspond in this way (`TauCeti.twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass`), and
their lifts are Thom classes
(`TauCeti.VectorBundleOrientationCover.isThomClass_thomPairSignCohomologyMap_twistedThomClass`). -/
theorem thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_of_fiberwise
    (U : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E k hι) k (ModuleCat.of k k)
      (finrank ℝ F))
    (hU : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      (thomPairSignCohomologyMap F E hι k k (ModuleCat.of k k) (finrank ℝ F) U))
    (U' : (thomPair F E').twistedCohomology (thomPairSignLocalSystem F E' k hι) k
      (ModuleCat.of k k) (finrank ℝ F))
    (hU' : IsThomClass F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E')
      (thomPairSignCohomologyMap F E' hι k k (ModuleCat.of k k) (finrank ℝ F) U'))
    (hUU' : (thomPair F E').twistedCohomologyCoefficientMap k (ModuleCat.of k k)
        (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv (finrank ℝ F)
        (TopPair.twistedCohomologyMap k (ModuleCat.of k k)
          (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) (thomPairSignLocalSystem F E k hι)
          (finrank ℝ F) U) = U') (p : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
      (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k U hU p).hom =
    (thomPairSingularHomologyIsoTwistedHomologyOfClass F E' hι k U' hU' p).hom ≫
      twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  -- Represent `U` by a twisted cocycle `ψ`; its pull-back `ψ'` along `Φ` represents `U'`.
  obtain ⟨ψ, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (HomologicalComplex.homologyπ
      ((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι) k
        (ModuleCat.of k k)) (finrank ℝ F))) U
  set ψ' := HomologicalComplex.cyclesMap (TopPair.twistedCochainComplexMap k (ModuleCat.of k k)
      (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) (thomPairSignLocalSystem F E k hι) ≫
    (thomPair F E').twistedCochainComplexCoefficientMap k (ModuleCat.of k k)
      (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv) (finrank ℝ F) ψ with hψ'
  have hπ : ((thomPair F E').twistedCochainComplex (thomPairSignLocalSystem F E' k hι) k
      (ModuleCat.of k k)).homologyπ (finrank ℝ F) ψ' = U' := by
    rw [← hUU', hψ', ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.homologyMap_comp]
    -- `TopPair.twistedCohomologyMap` and `TopPair.twistedCohomologyCoefficientMap` are the
    -- abbreviations for these maps on cohomology, which `rw` does not unfold
    rfl
  subst hπ
  rw [thomPairSingularHomologyIsoTwistedHomologyOfClass_eq,
    thomPairSingularHomologyIsoTwistedHomologyOfClass_eq,
    thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass_def,
    thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass_def]
  -- The lifts of `ψ` and `ψ'` to the orientation covers are related by `Ψ`.
  refine thomPairSingularHomologyIsoTwistedHomology_hom_naturality_of_fiberwise hι hφ k _ _ _ _ ?_ p
  rw [hψ', ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← HomologicalComplex.cyclesMap_comp, ← HomologicalComplex.cyclesMap_comp,
    thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise,
    Category.assoc]

end TauCeti.VectorBundleOrientationCover
