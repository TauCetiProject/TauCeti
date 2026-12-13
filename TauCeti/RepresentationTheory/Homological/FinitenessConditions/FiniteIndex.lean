/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.RepresentationTheory.Homological.FinitenessConditions.Basic
import TauCeti.Algebra.Module.PseudoCoherent.RestrictScalars
import TauCeti.Algebra.MonoidAlgebra.CosetBasis
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Finiteness types and subgroups of finite index

Let `H` be a subgroup of finite index of a group `G`, and `R` a commutative ring. Then `G` is of
type `FP_n` over `R` exactly when `H` is, and types `FP` and `FL` pass from `G` to `H`.

The group ring `R[G]` is a free `R[H]`-module of rank `[G : H]`, with basis the inverses of
representatives of the left cosets of `H` (`TauCeti.MonoidAlgebra.basisCosets`), and restricting
the trivial `R[G]`-module `R` to `R[H]` gives the trivial `R[H]`-module
(`Representation.trivialAsModuleCompHomEquiv`). So pseudocoherence of `R` can be tested over
`R[H]` instead of `R[G]` (`TauCeti.Huber.isPseudoCoherentOver_restrictScalars_iff`), and a finite
projective or free resolution of `R` over `R[G]` is one over `R[H]` (`TauCeti.Module.IsFPD.trans`,
`TauCeti.Module.HasFiniteFreeResolutionLE.trans`).

Type `FP` does not pass from `H` up to `G` in general: over `ℤ`, the group `ℤ/2 × ℤ` is not of type
`FP`, since a group of type `FP` over `ℤ` is torsion-free, while its subgroup `0 × ℤ` of index `2`
is of type `FL`.

## Main results

* `TauCeti.isOfTypeFPn_subgroup_iff`: for `H` of finite index, `H` is of type `FP_n` over `R`
  exactly when `G` is.
* `TauCeti.IsOfTypeFP.subgroup`, `TauCeti.IsOfTypeFL.subgroup`: if `G` is of type `FP` (`FL`) over
  `R`, so is every subgroup of finite index.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter VIII, §5.
-/

public section

open MonoidAlgebra

namespace TauCeti

universe u

variable {R G : Type u} [CommRing R] [Group G] {n : ℕ∞}

section Restriction

variable (H : Subgroup G) [H.FiniteIndex]

variable (R) in
/-- The instances used to restrict scalars from `R[G]` to `R[H]` along
`mapDomainRingHom R H.subtype`: the scalar towers this restriction defines, and freeness and
finiteness of `R[G]` over `R[H]`, from the coset basis `TauCeti.MonoidAlgebra.basisCosets`. -/
private theorem restrictSubgroup_free :
    letI : Module R[H] R[G] := (mapDomainRingHom R H.subtype).toModule
    letI := Module.compHom (Representation.trivial R G R).asModule (mapDomainRingHom R H.subtype)
    IsScalarTower R[H] R[G] R[G] ∧
      IsScalarTower R[H] R[G] (Representation.trivial R G R).asModule ∧
      Module.Finite R[H] R[G] ∧ Module.Free R[H] R[G] := by
  let _ : Module R[H] R[G] := (mapDomainRingHom R H.subtype).toModule
  let _ := Module.compHom (Representation.trivial R G R).asModule (mapDomainRingHom R H.subtype)
  let b := TauCeti.MonoidAlgebra.basisCosets R H.subtype H.subtype_injective
  have : Finite (G ⧸ H.subtype.range) := by rw [Subgroup.range_subtype]; infer_instance
  exact ⟨⟨fun x y z ↦ mul_assoc _ y z⟩, ⟨fun x y z ↦ mul_smul _ y z⟩, .of_basis b, .of_basis b⟩

end Restriction

variable (R) in
/-- **Type `FP_n` and subgroups of finite index.** For a subgroup `H` of finite index in `G`, `H`
is of type `FP_n` over `R` exactly when `G` is (Brown, *Cohomology of Groups*, VIII.5). -/
theorem isOfTypeFPn_subgroup_iff (H : Subgroup G) [H.FiniteIndex] :
    IsOfTypeFPn R H n ↔ IsOfTypeFPn R G n := by
  let _ : Module R[H] R[G] := (mapDomainRingHom R H.subtype).toModule
  let _ := Module.compHom (Representation.trivial R G R).asModule (mapDomainRingHom R H.subtype)
  obtain ⟨_, _, _, _⟩ := restrictSubgroup_free R H
  -- `R[G]` is finite free, hence `⊤`-pseudocoherent, over `R[H]`.
  have hG : Huber.IsPseudoCoherentOver R[H] R[G] n := .mono .of_projective le_top
  rw [isOfTypeFPn_iff, isOfTypeFPn_iff, ← Huber.isPseudoCoherentOver_restrictScalars_iff hG]
  let e := Representation.trivialAsModuleCompHomEquiv R R H.subtype
  exact ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- **Type `FP` passes to subgroups of finite index**: a resolution of finite length by finitely
generated projective `R[G]`-modules is one by finitely generated projective `R[H]`-modules
(Brown, *Cohomology of Groups*, VIII.5). -/
theorem IsOfTypeFP.subgroup (h : IsOfTypeFP R G) (H : Subgroup G) [H.FiniteIndex] :
    IsOfTypeFP R H := by
  let _ : Module R[H] R[G] := (mapDomainRingHom R H.subtype).toModule
  let _ := Module.compHom (Representation.trivial R G R).asModule (mapDomainRingHom R H.subtype)
  obtain ⟨_, _, _, _⟩ := restrictSubgroup_free R H
  obtain ⟨m, hm⟩ := (isOfTypeFP_iff R G).mp h
  exact (isOfTypeFP_iff R H).mpr
    ⟨m, hm.trans.of_equiv (Representation.trivialAsModuleCompHomEquiv R R H.subtype).symm⟩

/-- **Type `FL` passes to subgroups of finite index**: a resolution of finite length by finitely
generated free `R[G]`-modules is one by finitely generated free `R[H]`-modules
(Brown, *Cohomology of Groups*, VIII.5). -/
theorem IsOfTypeFL.subgroup (h : IsOfTypeFL R G) (H : Subgroup G) [H.FiniteIndex] :
    IsOfTypeFL R H := by
  let _ : Module R[H] R[G] := (mapDomainRingHom R H.subtype).toModule
  let _ := Module.compHom (Representation.trivial R G R).asModule (mapDomainRingHom R H.subtype)
  obtain ⟨_, _, _, _⟩ := restrictSubgroup_free R H
  exact (isOfTypeFL_iff R H).mpr <| ((isOfTypeFL_iff R G).mp h).trans.of_equiv
    (Representation.trivialAsModuleCompHomEquiv R R H.subtype).symm

end TauCeti
