/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Strong.Criterion
public import TauCeti.RingTheory.GlobalDimension
import TauCeti.CategoryTheory.Preadditive.Projective.Cover

/-!
# Adapted orders on hereditary rings

On a left Artinian hereditary ring every adapted partial order is left strongly
quasihereditary. In particular, this applies to every linear order on the simple labels.

Over a semiprimary ring of left global dimension at most one, the division condition
already holds for any reflexive relation. Adaptedness and finite generation of the
standard kernels then give the higher standard flags by the projective kernel criterion.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726v3),
  Proposition 2.14, for quasiheredity in the Artin algebra case.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] [IsSemiprimaryRing R] {I : Type w}

/-- Trace standards over a hereditary semiprimary ring have division endomorphism
rings for every reflexive relation on the labels. -/
theorem hasDivisionStandardEnds_of_globalDimension_le_one [r : LE I] [Std.Refl r.le]
    (D : LabelledCovers.{u, v} R I) (hd : globalDimension.{v} R ≤ 1) :
    HasDivisionStandardEnds D := by
  apply (hasDivisionStandardEnds_def D).mpr
  intro i
  have hi : i ≤ i := Std.Refl.refl i
  refine ⟨fun hz ↦ (isZero_standardQuotient_iff D i).mp hz hi, fun f hf ↦ ?_⟩
  let q := standardQuotientπ D.P i
  obtain ⟨g, hg⟩ := Projective.factors (q ≫ f) q
  -- The epimorphism onto the image of the lift is a cover of a projective object.
  have hg₀ : g ≠ 0 := fun h ↦ hf (zero_of_epi_comp q (by rw [← hg, h, zero_comp]))
  have := (D.cover i).isEssentialEpi.isLocalRing_end_of_simple
  have hq : IsEssentialEpi (factorThruImage g) :=
    isEssentialEpi_of_isLocalRing_end fun h ↦ hg₀ (by rw [← image.fac g, h, zero_comp])
  have := (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE (ModuleCat.{v} R) 1).mp
    (by simpa using hd) (cokernel (image.ι g))
  have := projective_of_mono_of_hasProjectiveDimensionLE_one (image.ι g)
  have := hq.isIso_of_projective_target
  have hm : Mono g := by
    rw [← image.fac g]
    infer_instance
  -- Killing the simple head would make this monomorphism nilpotent.
  apply (isIso_iff_comp_standardHead_ne_zero D i hi f).mpr
  intro h
  have hproj : g ≫ D.projection i = 0 := by
    rw [← standardQuotientπ_standardHead D i hi, reassoc_of% hg, h, comp_zero]
  have hker : LinearMap.range g.hom ≤ LinearMap.ker (D.projection i).hom := by
    rw [LinearMap.range_le_ker_iff, ← ModuleCat.hom_comp, hproj, ModuleCat.hom_zero]
  have hrad := hker.trans (D.cover i).ker_le_jacobson
  rw [jacobson_eq_jacobson_smul_top] at hrad
  obtain ⟨n, hn⟩ := Ideal.isNilpotent_of_mem_ker_endMapQ _ _ IsSemiprimaryRing.isNilpotent
    ((Ideal.mem_ker_endMapQ_iff _ _).mpr hrad)
  apply hg₀
  apply ModuleCat.hom_ext
  ext x
  apply ((ModuleCat.mono_iff_injective g).mp hm).iterate n
  simp only [← pow_apply_eq_iterate, hn, LinearMap.zero_apply]

/-- Every adapted partial order on the simples of a hereditary semiprimary ring
is left strongly quasihereditary if the standard kernels are finitely generated.
This finiteness is automatic for left Artinian rings. -/
theorem IsAdapted.isLeftStronglyQuasihereditary [PartialOrder I]
    {D : LabelledCovers.{u, v} R I} [∀ i, Module.Finite R (standardKernel D.P i)]
    (h : IsAdapted D) (hd : globalDimension.{v} R ≤ 1) :
    IsLeftStronglyQuasihereditary D := by
  refine (isLeftStronglyQuasihereditary_def D).mpr
    ⟨?_, hasDivisionStandardEnds_of_globalDimension_le_one D hd⟩
  refine (isLeftStronglyPrestandardlyStratified_iff_isAdapted_and_projective D).mpr
    ⟨h, fun i ↦ ?_⟩
  exact (hasProjectiveDimensionLE_one_standardQuotient_iff D.P i).mp
    ((Abelian.globalDimension_le_iff_hasProjectiveDimensionLE (ModuleCat.{v} R) 1).mp
      (by simpa using hd) _)

end TauCeti.StratifiedAlgebras
