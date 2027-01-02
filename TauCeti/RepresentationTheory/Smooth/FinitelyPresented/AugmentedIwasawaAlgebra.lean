/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Basic
public import TauCeti.RepresentationTheory.Smooth.FinitelyPresented
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Exact
import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.CompactInduction
import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Module
import TauCeti.RingTheory.Length

/-!
# Finite presentation of smooth representations over the augmented Iwasawa algebra

Let `G` be a topological group and `A` a commutative ring, and let `A⟨G⟩` be the augmented Iwasawa
algebra of `G` over `A` (`TauCeti.augmentedIwasawaAlgebra`). Using the `A⟨G⟩`-module dictionary from
`TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Module` and the extension-of-scalars
isomorphism `c-Ind_U^G W ≃ₗ[A⟨G⟩] A⟨G⟩ ⊗_{A[[U]]} W` from
`TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.CompactInduction`, this file proves
finite-presentation results for compact inductions and characterizes smooth finite presentation
(`Representation.IsFinitelyPresented`) as ordinary finite presentation over `A⟨G⟩`:

* If `U` is a compact open subgroup and `σ` is a smooth representation of `U` finitely presented
  over `A[[U]]`, then `c-Ind_U^G W` is finitely presented over `A⟨G⟩`.
* If `U` is an open subgroup contained in a compact subgroup `U₀` with `A[[U₀]]` left Noetherian,
  and `σ` is a smooth representation of `U` finitely generated over `A`, then `c-Ind_U^G W` is
  finitely presented over `A⟨G⟩`.
* Smooth finite presentation implies finite presentation over `A⟨G⟩` when `G` has a compact open
  subgroup `U₀` with `A[[U₀]]` left Noetherian.
* Conversely, a smooth representation finitely presented over `A⟨G⟩` is finitely presented in the
  smooth sense when `G` has a compact open subgroup and every finitely generated `A`-submodule has
  finite length.
* Combining both gives the equivalence, and for a torsion representation over a ring of Krull
  dimension at most one, the finite-length hypothesis holds automatically (with Noetherianity of
  `A` following from that of `A[[U₀]]` via the augmentation map).

## Main results

* `Representation.finitePresentation_compactInduction_augmentedIwasawaAlgebra`: for a compact open
  subgroup `U` and a smooth representation `σ` finitely presented over `A[[U]]`, `c-Ind_U^G W` is
  finitely presented over `A⟨G⟩`.
* `Representation.finitePresentation_compactInduction_augmentedIwasawaAlgebra_of_le`: for an open
  subgroup `U ≤ U₀` with `U₀` compact and `A[[U₀]]` left Noetherian, and a smooth representation
  `σ` finitely generated over `A`, `c-Ind_U^G W` is finitely presented over `A⟨G⟩`.
* `Representation.IsFinitelyPresented.finitePresentation_augmentedIwasawaAlgebra`: smooth finite
  presentation implies finite presentation over `A⟨G⟩` when `G` has a compact open subgroup `U₀`
  with `A[[U₀]]` left Noetherian.
* `Representation.isFinitelyPresented_of_finitePresentation_augmentedIwasawaAlgebra`: a smooth
  representation finitely presented over `A⟨G⟩` is finitely presented in the smooth sense when `G`
  has a compact open subgroup and every finitely generated `A`-submodule has finite length.
* `Representation.isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra` and
  `Representation.isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra_of_isTorsion`:
  smooth finite presentation is equivalent to finite presentation over `A⟨G⟩`, under both sets of
  hypotheses above, and for torsion representations over a ring of Krull dimension at most one.

## References

* J. Shotton, *The category of finitely presented smooth mod `p` representations of `GL₂(F)`*,
  Documenta Mathematica 25 (2020), 143–157, Lemmas 2.4 and 3.6, Proposition 3.8.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale `p`-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2, p. 10.
-/

public section

open TauCeti TauCeti.augmentedIwasawaAlgebra
open scoped MonoidAlgebra

universe u v

section CompactInduction

namespace Representation

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G] [ContinuousMul G]
  {U : Subgroup G} {W : Type*} [AddCommGroup W] [Module A W] (σ : Representation A U W) [IsSmooth σ]

/-- If `U` is a compact open subgroup and `W` is finitely presented over `A[[U]]`, then
`c-Ind_U^G W` is finitely presented over `A⟨G⟩`. -/
theorem finitePresentation_compactInduction_augmentedIwasawaAlgebra [CompactSpace U]
    (hU : IsOpen (U : Set G))
    (hW : letI := σ.completedGroupAlgebraModule
          Module.FinitePresentation (completedGroupAlgebra A U) W) :
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    Module.FinitePresentation (augmentedIwasawaAlgebra A G) σ.compactInduction.toSubmodule := by
  let := σ.completedGroupAlgebraModule
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  exact Module.FinitePresentation.of_equiv (N := σ.compactInduction.toSubmodule)
    (compactInductionEquivBalancedExtension σ hU).symm

/-- If `U` is an open subgroup contained in a compact subgroup `U₀` whose completed group algebra
`A[[U₀]]` is left Noetherian, then the compact induction of any finitely generated smooth
representation `σ` of `U` is finitely presented over `A⟨G⟩`. -/
theorem finitePresentation_compactInduction_augmentedIwasawaAlgebra_of_le
    (hU : IsOpen (U : Set G)) {U₀ : Subgroup G}
    [CompactSpace U₀] (hUU₀ : U ≤ U₀) [IsNoetherianRing (completedGroupAlgebra A U₀)]
    [Module.Finite A W] :
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    Module.FinitePresentation (augmentedIwasawaAlgebra A G) σ.compactInduction.toSubmodule := by
  have : CompactSpace U := isCompact_iff_compactSpace.1
    ((isCompact_iff_compactSpace.2 ‹CompactSpace U₀›).of_isClosed_subset
      (U.isClosed_of_isOpen hU) hUU₀)
  let := σ.completedGroupAlgebraModule
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  have := σ.isScalarTower_completedGroupAlgebraModule
  have : Module.Finite (completedGroupAlgebra A U) W :=
    Module.Finite.of_restrictScalars_finite A (completedGroupAlgebra A U) W
  let j := RingHomClass.toRingHom
    (completedGroupAlgebra.map A (Subgroup.inclusion hUU₀) (continuous_inclusion hUU₀))
  let i := RingHomClass.toRingHom (ofCompleted (A := A) U₀.subtype continuous_subtypeVal)
  have hfac : i.comp j =
      RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal) :=
    RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, RingHom.coe_coe,
        ofCompleted_map U₀.subtype continuous_subtypeVal
          (Subgroup.inclusion hUU₀) (continuous_inclusion hUU₀) x]
      simp only [Subgroup.subtype_comp_inclusion]
  have : Module.FinitePresentation (completedGroupAlgebra A U₀) (BalancedExtension j W) :=
    Module.finitePresentation_of_finite _ _
  have : Module.FinitePresentation (augmentedIwasawaAlgebra A G)
      (BalancedExtension
        (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W) :=
    Module.FinitePresentation.of_equiv (R := augmentedIwasawaAlgebra A G)
      ((BalancedExtension.cancelBaseChange j i).trans (BalancedExtension.congrRingHom hfac))
  exact Module.FinitePresentation.of_equiv (N := σ.compactInduction.toSubmodule)
    (compactInductionEquivBalancedExtension σ hU).symm

end Representation

end CompactInduction

section Characterization

variable {A : Type u} {G : Type v} {V : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [ContinuousMul G] [AddCommGroup V] [Module A V] {ρ : Representation A G V}

namespace Representation

/-- **A finitely presented smooth representation is finitely presented over `A⟨G⟩`**, provided `G`
contains a compact open subgroup whose completed group algebra is left Noetherian. -/
theorem IsFinitelyPresented.finitePresentation_augmentedIwasawaAlgebra
    (hρ : IsFinitelyPresented ρ) {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    [IsNoetherianRing (completedGroupAlgebra A U₀)] :
    haveI := hρ.isSmooth
    letI := ρ.augmentedIwasawaAlgebraModule
    Module.FinitePresentation (augmentedIwasawaAlgebra A G) V := by
  have := hρ.isSmooth
  let := ρ.augmentedIwasawaAlgebraModule
  obtain ⟨U, -, hle⟩ := hρ.exists_forall_le_surjective
  let U' : OpenSubgroup G := U ⊓ U₀
  have : CompactSpace U₀ := isCompact_iff_compactSpace.1 hU₀
  obtain ⟨W, hW, p, hp, hpk⟩ := hle U' inf_le_left
  have : IsNoetherian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).1
  let := W.obj.ρ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  have := finitePresentation_compactInduction_augmentedIwasawaAlgebra_of_le W.obj.ρ U'.isOpen
    (inf_le_right : (U' : Subgroup G) ≤ U₀)
  refine Module.finitePresentation_of_surjective
    (M := W.obj.ρ.compactInduction.toSubmodule) (N := V)
    p.toAugmentedIwasawaAlgebraLinearMap
    (p.toAugmentedIwasawaAlgebraLinearMap_surjective_iff.2 hp) ?_
  rw [p.ker_toAugmentedIwasawaAlgebraLinearMap]
  exact (Subrepresentation.fg_orderIsoAugmentedIwasawaAlgebraSubmodule_iff p.ker).2 hpk

/-- **A smooth representation finitely presented over `A⟨G⟩` is finitely presented in the smooth
sense**, provided `G` has a compact open subgroup and the finitely generated `A`-submodules of `ρ`
have finite length. -/
theorem isFinitelyPresented_of_finitePresentation_augmentedIwasawaAlgebra [IsSmooth ρ]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hfl : ∀ S : Submodule A V, S.FG → IsFiniteLength A S)
    (hfp : letI := ρ.augmentedIwasawaAlgebraModule
           Module.FinitePresentation (augmentedIwasawaAlgebra A G) V) :
    IsFinitelyPresented ρ := by
  let := ρ.augmentedIwasawaAlgebraModule
  have : Module.Finite A[G] ρ.asModule :=
    (finite_augmentedIwasawaAlgebra_iff_finite_asModule ρ).1 inferInstance
  obtain ⟨U, W, hU, hW, p, hp⟩ :=
    exists_smoothRep_compactInduction_surjective_of_isFiniteLength (ρ := ρ) hG hfl
  have : IsNoetherian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).1
  have := finite_asModule_compactInduction U.isOpen W.obj.ρ
  let := W.obj.ρ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  have : Module.Finite (augmentedIwasawaAlgebra A G) W.obj.ρ.compactInduction.toSubmodule :=
    (finite_augmentedIwasawaAlgebra_iff_finite_asModule _).2 inferInstance
  have hker := Module.FinitePresentation.fg_ker
    (M := W.obj.ρ.compactInduction.toSubmodule) (N := V)
    p.toAugmentedIwasawaAlgebraLinearMap
    (p.toAugmentedIwasawaAlgebraLinearMap_surjective_iff.2 hp)
  rw [p.ker_toAugmentedIwasawaAlgebraLinearMap,
    Subrepresentation.fg_orderIsoAugmentedIwasawaAlgebraSubmodule_iff] at hker
  exact isFinitelyPresented_iff_exists_surjective_finite_asModule_ker.2 ⟨U, W, hU, hW, p, hp, hker⟩

/-- **Smooth finite presentation is finite presentation over `A⟨G⟩`.** Let `G` have a compact open
subgroup `U₀` whose completed group algebra `A[[U₀]]` is left Noetherian, and let `ρ` be a smooth
representation whose finitely generated `A`-submodules have finite length. Then `ρ` is finitely
presented in the smooth sense if and only if its underlying module is finitely presented over
`A⟨G⟩`. -/
theorem isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra [IsSmooth ρ]
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    [IsNoetherianRing (completedGroupAlgebra A U₀)]
    (hfl : ∀ S : Submodule A V, S.FG → IsFiniteLength A S) :
    letI := ρ.augmentedIwasawaAlgebraModule
    IsFinitelyPresented ρ ↔ Module.FinitePresentation (augmentedIwasawaAlgebra A G) V :=
  ⟨fun h ↦ h.finitePresentation_augmentedIwasawaAlgebra hU₀,
    isFinitelyPresented_of_finitePresentation_augmentedIwasawaAlgebra ⟨U₀, hU₀⟩ hfl⟩

/-- **Smooth finite presentation is finite presentation over `A⟨G⟩` for torsion representations.**
Over a commutative ring `A` of Krull dimension at most one, if `G` has a compact open subgroup `U₀`
whose completed group algebra `A[[U₀]]` is left Noetherian (which also makes `A` Noetherian via the
augmentation), then a smooth torsion representation is finitely presented in the smooth sense if and
only if its underlying module is finitely presented over `A⟨G⟩`. -/
theorem isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra_of_isTorsion
    [Ring.KrullDimLE 1 A] [IsSmooth ρ] {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    [IsNoetherianRing (completedGroupAlgebra A U₀)] (ht : Module.IsTorsion A V) :
    letI := ρ.augmentedIwasawaAlgebraModule
    IsFinitelyPresented ρ ↔ Module.FinitePresentation (augmentedIwasawaAlgebra A G) V := by
  have : IsNoetherianRing A :=
    isNoetherianRing_of_surjective (completedGroupAlgebra A U₀) A
      (completedGroupAlgebra.augmentation A U₀)
      (fun r ↦ ⟨algebraMap A (completedGroupAlgebra A U₀) r,
        completedGroupAlgebra.augmentation_algebraMap (R := A) (Γ := U₀) r⟩)
  refine isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra hU₀ fun S hS ↦ ?_
  have : Module.Finite A S := Module.Finite.iff_fg.2 hS
  exact (ht.of_injective S.subtype_injective).isFiniteLength

end Representation

end Characterization
