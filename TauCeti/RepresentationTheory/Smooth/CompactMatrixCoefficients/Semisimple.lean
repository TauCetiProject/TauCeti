/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Projective
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Quotient
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.RingTheory.Semisimple.Criteria

/-!
# Compact representations are semisimple and projective

Let `𝕜` be a star-ordered field, for instance `ℚ`, `ℝ` or `ℂ`, and let `G` be a topological group
whose compact open subgroups form a neighbourhood basis of `1`. A smooth representation of `G` is
compact if its matrix coefficients have compact support.

Every compact representation of `G` is semisimple. Indeed an irreducible quotient of a cyclic
subrepresentation is compact, and intertwining maps out of irreducible compact representations lift
along surjections of smooth representations
(`Representation.HasCompactMatrixCoefficients.exists_comp_eq_of_surjective_of_isIrreducible`), so
the quotient splits off. This suffices for semisimplicity
(`IsSemisimpleModule.of_forall_isCoatom_exists_isCompl`).

A compact representation is therefore a direct sum of irreducible compact ones, and the lifting
property follows for all compact representations: they are projective in the category of smooth
representations.

## Main results

* `Representation.HasCompactMatrixCoefficients.isSemisimpleRepresentation`: compact
  representations are semisimple.
* `Representation.HasCompactMatrixCoefficients.exists_comp_eq_of_surjective`: intertwining maps out
  of compact representations lift along surjections of smooth representations.
* `TauCeti.SmoothRep.projective_of_hasCompactMatrixCoefficients`: compact representations are
  projective among the smooth representations.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, pp. 22–26.
-/

public section

open Function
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
  refine .of_forall_isCoatom_exists_isCompl fun v ↦ ?_
  have hv := asSubmodule_cyclicSubrepresentation (ρ := ρ) (ρ.asModuleEquiv v)
  refine hv ▸ fun N' hN' ↦ ?_
  -- Pass from submodules to subrepresentations of the cyclic subrepresentation `U` of `v`.
  let U := cyclicSubrepresentation ρ (ρ.asModuleEquiv v)
  let e : Subrepresentation U.toRepresentation ≃o Submodule 𝕜[G] U.asSubmodule :=
    Subrepresentation.subrepresentationSubmoduleOrderIso.trans
      (Submodule.orderIsoMapComap U.asModuleEquivAsSubmodule)
  obtain ⟨N, rfl⟩ := e.surjective N'
  suffices ∃ C, IsCompl N C from this.imp' e fun C hC ↦ e.isCompl hC
  -- The quotient by a maximal subrepresentation is irreducible and compact, so it splits off.
  have : HasCompactMatrixCoefficients U.toRepresentation :=
    .of_injective hG U.subtype U.subtype_injective
  have : HasCompactMatrixCoefficients N.quotient := .of_surjective N.mkQ N.mkQ_surjective
  have : N.quotient.IsIrreducible :=
    Subrepresentation.isIrreducible_quotient_iff_isCoatom.2 ((e.isCoatom_iff N).1 hN')
  obtain ⟨s, hs⟩ := exists_comp_eq_of_surjective_of_isIrreducible hG N.mkQ N.mkQ_surjective (.id _)
  have hsq (x) : N.toSubmodule.mkQ (s x) = x := by simpa using congr($hs x)
  refine ⟨s.range, Subrepresentation.isCompl_toSubmodule.1 ⟨Submodule.disjoint_def.2 ?_,
    codisjoint_iff_le_sup.2 fun x _ ↦ Submodule.mem_sup.2 ⟨x - s (N.toSubmodule.mkQ x),
      (Submodule.Quotient.mk_eq_zero _).1 ?_, _, ⟨_, rfl⟩, sub_add_cancel _ _⟩⟩⟩
  · rintro _ hx ⟨w, rfl⟩
    have := (hsq w).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hx)
    simp [this]
  · rw [← Submodule.mkQ_apply, map_sub, hsq, sub_self]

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
  let p' := IntertwiningMap.equivLinearMapAsModule τ τ' p
  let f' := IntertwiningMap.equivLinearMapAsModule ρ τ' f
  have key (m : Submodule 𝕜[G] ρ.asModule) (_ : IsSimpleModule 𝕜[G] m)
      (h : m →ₗ[𝕜[G]] τ'.asModule) : ∃ g : m →ₗ[𝕜[G]] τ.asModule, p' ∘ₗ g = h := by
    obtain ⟨T, rfl : T.asSubmodule = m⟩ :=
      Subrepresentation.subrepresentationSubmoduleOrderIso.surjective m
    have : HasCompactMatrixCoefficients T.toRepresentation :=
      .of_injective hG T.subtype T.subtype_injective
    have : T.toRepresentation.IsIrreducible :=
      isIrreducible_toRepresentation_of_isAtom
        (Subrepresentation.isSimpleModule_asSubmodule_iff.1 ‹_›)
    let E := T.intertwiningMapEquivLinearMapAsSubmodule τ'
    obtain ⟨g, hg⟩ := exists_comp_eq_of_surjective_of_isIrreducible hG p hp (E.symm h)
    refine ⟨T.intertwiningMapEquivLinearMapAsSubmodule τ g, LinearMap.ext fun x ↦ ?_⟩
    have := congr($((congrArg E hg).trans (E.apply_symm_apply h)) x)
    rw [Subrepresentation.intertwiningMapEquivLinearMapAsSubmodule_apply] at this
    rw [LinearMap.comp_apply, Subrepresentation.intertwiningMapEquivLinearMapAsSubmodule_apply]
    exact this
  choose g hg using fun m : s ↦ key m (hs m)
    (f' ∘ₗ e.symm.toLinearMap ∘ₗ DFinsupp.lsingle (M := fun m : s ↦ m.val) m)
  refine ⟨(IntertwiningMap.equivLinearMapAsModule ρ τ).symm (DFinsupp.lsum ℕ g ∘ₗ e.toLinearMap),
    (IntertwiningMap.equivLinearMapAsModule ρ τ').injective ?_⟩
  have h : p' ∘ₗ DFinsupp.lsum ℕ g = f' ∘ₗ e.symm.toLinearMap :=
    DFinsupp.lhom_ext' fun m ↦ by
      refine LinearMap.ext fun x ↦ ?_
      simpa only [LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.lsum_single] using
        congr($(hg m) x)
  refine LinearMap.ext fun v ↦ ?_
  have := congr($h (e v))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at this
  -- `equivLinearMapAsModule` does not change the underlying functions.
  exact this

end Representation

open CategoryTheory Representation

universe u v

namespace TauCeti.SmoothRep

variable {𝕜 : Type u} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **A compact representation over a star-ordered field**, for instance over `ℚ`, `ℝ` or `ℂ`, **is
projective** in the category of smooth representations, if the compact open subgroups of `G` form a
neighbourhood basis of `1`. -/
theorem projective_of_hasCompactMatrixCoefficients (hG : HasCofinalUnitProOrder 𝕜 G)
    (W : SmoothRep.{max u v} 𝕜 G) [HasCompactMatrixCoefficients W.obj.ρ] :
    CategoryTheory.Projective W where
  factors {E X} f e _ := by
    obtain ⟨g, hg⟩ := HasCompactMatrixCoefficients.exists_comp_eq_of_surjective hG e.hom.hom
      ((epi_iff_surjective e).1 ‹_›) f.hom.hom
    exact ⟨ObjectProperty.homMk (Rep.ofHom g), ObjectProperty.hom_ext _ (Rep.hom_ext hg)⟩

end TauCeti.SmoothRep
