/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Lifting
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.RepresentationTheory.Irreducible.Quotient
import TauCeti.RepresentationTheory.Rep.DirectSum.Decomposition
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.RingTheory.Semisimple.Criteria

/-!
# Compact representations are semisimple, projective and, if admissible, injective

Let `𝕜` be a star-ordered field, for instance `ℚ`, `ℝ` or `ℂ`, and let `G` be a topological group
whose compact open subgroups form a neighbourhood basis of `1`. A smooth representation of `G` is
compact if its matrix coefficients have compact support.

Every compact representation of `G` is semisimple. Indeed an irreducible quotient of a cyclic
subrepresentation is compact, and intertwining maps out of irreducible compact representations lift
along surjections of smooth representations
(`Representation.HasCompactMatrixCoefficients.exists_comp_eq_of_surjective_of_isIrreducible`), so
the quotient splits off. This suffices for semisimplicity
(`IsSemisimpleModule.of_forall_isCoatom_span_singleton_exists_isCompl`).

A compact representation is therefore a direct sum of irreducible compact ones, and the lifting
property follows for all compact representations: they are projective in the category of smooth
representations. The smooth dual of an admissible compact representation is again compact, and
therefore intertwining maps into an admissible compact representation extend along injections of
smooth representations. So admissible compact representations, for instance the irreducible ones,
are injective in the category of smooth representations.

## Main results

* `Representation.HasCompactMatrixCoefficients.isSemisimpleRepresentation`: compact
  representations are semisimple.
* `Representation.HasCompactMatrixCoefficients.exists_comp_eq_of_surjective`: intertwining maps out
  of compact representations lift along surjections of smooth representations.
* `Representation.HasCompactMatrixCoefficients.exists_comp_eq_of_injective`: intertwining maps into
  admissible compact representations extend along injections of smooth representations.
* `TauCeti.SmoothRep.projective_of_hasCompactMatrixCoefficients`: compact representations are
  projective among the smooth representations.
* `TauCeti.SmoothRep.injective_of_hasCompactMatrixCoefficients`: admissible compact representations
  are injective among the smooth representations.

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

/-- **Compact representations are semisimple**: over a star-ordered field, a representation with
compactly supported matrix coefficients is semisimple, if the compact open subgroups form a
neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficients.isSemisimpleRepresentation [HasCompactMatrixCoefficients ρ]
    (hG : TauCeti.HasCofinalUnitProOrder 𝕜 G) : ρ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  refine .of_forall_isCoatom_span_singleton_exists_isCompl fun v ↦ ?_
  have hv : (cyclicSubrepresentation ρ (ρ.asModuleEquiv v)).asSubmodule =
      Submodule.span 𝕜[G] {v} :=
    -- `ρ.asModule` is a type synonym of `V` and `ρ.asModuleEquiv` is the identity, so the two
    -- generators agree by definition.
    asSubmodule_cyclicSubrepresentation _
  rw [← hv]
  intro N' hN'
  -- Pass from submodules to subrepresentations of the cyclic subrepresentation `U` of `v`.
  let U := cyclicSubrepresentation ρ (ρ.asModuleEquiv v)
  let e : Subrepresentation U.toRepresentation ≃o Submodule 𝕜[G] U.asSubmodule :=
    Subrepresentation.subrepresentationSubmoduleOrderIso.trans
      (Submodule.orderIsoMapComap U.asModuleEquivAsSubmodule)
  obtain ⟨N, rfl⟩ := e.surjective N'
  suffices ∃ C, IsCompl N C from this.imp' e fun C hC ↦ e.isCompl hC
  -- The quotient by a maximal subrepresentation is irreducible and compact, so it splits off.
  obtain ⟨U₀, hU₀, hA⟩ := hG.exists_openSubgroup
  have : HasCompactMatrixCoefficients U.toRepresentation :=
    .of_injective hU₀ hA U.subtype U.subtype_injective
  have : HasCompactMatrixCoefficients N.quotient := .of_surjective N.mkQ N.mkQ_surjective
  have : N.quotient.IsIrreducible :=
    Subrepresentation.isIrreducible_quotient_iff_isCoatom.2 ((e.isCoatom_iff N).1 hN')
  obtain ⟨s, hs⟩ := exists_comp_eq_of_surjective_of_isIrreducible hG N.mkQ N.mkQ_surjective (.id _)
  have hsq (x) : N.toSubmodule.mkQ (s x) = x := by simpa using congr($hs x)
  refine ⟨s.range, Subrepresentation.isCompl_toSubmodule.1 ?_⟩
  have := LinearMap.isCompl_range_ker_of_leftInverse (f := s.toLinearMap) hsq
  rw [Submodule.ker_mkQ, ← IntertwiningMap.range_toSubmodule] at this
  exact this.symm

/-- **Lifting out of a compact representation**: over a star-ordered field, an intertwining map from
a compact representation to a quotient of a smooth representation lifts, if the compact open
subgroups form a neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficients.exists_comp_eq_of_surjective [HasCompactMatrixCoefficients ρ]
    (hG : TauCeti.HasCofinalUnitProOrder 𝕜 G)
    {U U' : Type*} [AddCommGroup U] [Module 𝕜 U] [AddCommGroup U'] [Module 𝕜 U']
    {τ : Representation 𝕜 G U} {τ' : Representation 𝕜 G U'} [IsSmooth τ]
    (p : IntertwiningMap τ τ') (hp : Surjective p) (f : IntertwiningMap ρ τ') :
    ∃ g : IntertwiningMap ρ τ, p.comp g = f := by
  classical
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1
    (isSemisimpleRepresentation hG)
  -- `ρ` is a direct sum of irreducible representations, and `f` lifts on each summand.
  obtain ⟨s, e, -, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp 𝕜[G] ρ.asModule
  obtain ⟨S, hS, ⟨E⟩⟩ := exists_nonempty_equiv_directSum_isIrreducible_of_linearEquiv e hs
  obtain ⟨U₀, hU₀, hA⟩ := hG.exists_openSubgroup
  have hSc (m) : HasCompactMatrixCoefficients (S m).toRepresentation :=
    .of_injective hU₀ hA (S m).subtype (S m).subtype_injective
  choose g hg using fun m ↦ exists_comp_eq_of_surjective_of_isIrreducible hG p hp
    ((f.comp E.symm.toIntertwiningMap).comp (IntertwiningMap.lof _ m))
  have h : p.comp (IntertwiningMap.directSumToModule g) = f.comp E.symm.toIntertwiningMap :=
    IntertwiningMap.directSum_ext fun m ↦ IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
      simpa using congr($(hg m) x)
  refine ⟨(IntertwiningMap.directSumToModule g).comp E.toIntertwiningMap,
    IntertwiningMap.ext <| LinearMap.ext fun v ↦ ?_⟩
  simpa only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply,
    Equiv.coe_toIntertwiningMap, Equiv.symm_apply_apply] using congr($h (E v))

/-- **Extension into an admissible compact representation**: over a star-ordered field, an
intertwining map from a subrepresentation of a smooth representation to an admissible compact
representation, for instance an irreducible one, extends, if the compact open subgroups form a
neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficients.exists_comp_eq_of_injective [HasCompactMatrixCoefficients ρ]
    [IsAdmissible ρ] (hG : TauCeti.HasCofinalUnitProOrder 𝕜 G)
    {U U' : Type*} [AddCommGroup U] [Module 𝕜 U] [AddCommGroup U'] [Module 𝕜 U']
    {σ : Representation 𝕜 G U} {τ : Representation 𝕜 G U'} [IsSmooth σ]
    (i : τ.IntertwiningMap σ) (hi : Injective i) (f : τ.IntertwiningMap ρ) :
    ∃ g : σ.IntertwiningMap ρ, g.comp i = f := by
  obtain ⟨U₀, hU₀, hA⟩ := hG.exists_openSubgroup
  have : IsSmooth τ := .of_injective i hi
  have : HasCompactMatrixCoefficients (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual :=
    smoothDual hU₀ hA
  -- Lift the transpose of `f` along the transpose of `i`, and transpose back.
  obtain ⟨g, hg⟩ := exists_comp_eq_of_surjective
    (V := ρ.dual.smoothVectors.toSubmodule) (U := σ.dual.smoothVectors.toSubmodule)
    (U' := τ.dual.smoothVectors.toSubmodule) (ρ := ρ.smoothDual) hG i.smoothDualMap
    (i.smoothDualMap_surjective_of_injective hi hU₀ hA) f.smoothDualMap
  refine ⟨(ρ.smoothBidualEquiv hG).symm.toIntertwiningMap.comp (smoothDualHomEquiv _ _ g),
    IntertwiningMap.ext <| LinearMap.ext fun v ↦ (ρ.smoothBidualEquiv hG).injective ?_⟩
  refine Subtype.ext <| LinearMap.ext fun l ↦ ?_
  simpa using congr(($hg l : Dual 𝕜 U') v)

end Representation

open CategoryTheory Representation

universe w u v

namespace TauCeti.SmoothRep

variable {𝕜 : Type u} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **A compact representation over a star-ordered field**, for instance over `ℚ`, `ℝ` or `ℂ`, **is
projective** in the category of smooth representations, if the compact open subgroups of `G` form a
neighbourhood basis of `1`. -/
theorem projective_of_hasCompactMatrixCoefficients (hG : HasCofinalUnitProOrder 𝕜 G)
    (W : SmoothRep.{w} 𝕜 G) [HasCompactMatrixCoefficients W.obj.ρ] :
    CategoryTheory.Projective W where
  factors {E X} f e _ := by
    obtain ⟨g, hg⟩ := HasCompactMatrixCoefficients.exists_comp_eq_of_surjective hG e.hom.hom
      ((epi_iff_surjective e).1 ‹_›) f.hom.hom
    exact ⟨ObjectProperty.homMk (Rep.ofHom g), ObjectProperty.hom_ext _ (Rep.hom_ext hg)⟩

/-- **An admissible compact representation over a star-ordered field**, for instance over `ℚ`, `ℝ`
or `ℂ`, **is injective** in the category of smooth representations, if the
compact open subgroups of `G` form a neighbourhood basis of `1`. -/
theorem injective_of_hasCompactMatrixCoefficients (hG : HasCofinalUnitProOrder 𝕜 G)
    (W : SmoothRep.{w} 𝕜 G) [HasCompactMatrixCoefficients W.obj.ρ]
    [IsAdmissible W.obj.ρ] : CategoryTheory.Injective W where
  factors {X Y} f i _ := by
    obtain ⟨g, hg⟩ := HasCompactMatrixCoefficients.exists_comp_eq_of_injective hG i.hom.hom
      ((mono_iff_injective i).1 ‹_›) f.hom.hom
    exact ⟨ObjectProperty.homMk (Rep.ofHom g), ObjectProperty.hom_ext _ (Rep.hom_ext hg)⟩

end TauCeti.SmoothRep
