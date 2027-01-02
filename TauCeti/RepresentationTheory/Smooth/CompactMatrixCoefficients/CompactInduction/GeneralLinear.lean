/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.CompactInduction
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.GeneralLinear

/-!
# Jacquet modules of compactly induced representations of `GL_m` over a local field

Let `F` be a nonarchimedean local field and `H` a subgroup of `GL_m(F)` that is compact modulo the
centre. An admissible compactly induced representation `c-Ind_H σ`, over a field in which the order
of the residue field of `F` is invertible, is compact modulo the centre. So its Jacquet modules are
zero for all proper standard parabolic subgroups, by
`Representation.HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unitriangularSubgroup_eq_top`.
For `m = 2` and the identity ranking, the unipotent radical is the group `N` of the upper
unitriangular matrices, so an irreducible admissible `c-Ind_H σ` is cuspidal in the sense of
Bushnell and Henniart, that is, `V_N = 0`.

## Main results

* `Representation.subsingleton_coinvariants_unitriangularSubgroup_compactInduction`: the Jacquet
  modules of an admissible compactly induced representation are zero.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.4, with §10.2 for the passage from compact matrix coefficients to `V_N = 0`.
-/

public section

open Matrix TauCeti ValuativeRel

namespace Representation

/-- **The Jacquet modules of an admissible compactly induced representation are zero.** Let `H` be a
subgroup of `GL_m(F)` that is compact modulo the centre, such that `c-Ind_H σ` is admissible. Then
its coinvariants for the unipotent radical of every proper standard parabolic subgroup are zero. In
the coefficient field the order of the residue field of `F` is assumed to be nonzero. For `GL_2(F)`
and an irreducible `c-Ind_H σ` this is cuspidality in the sense of Bushnell and Henniart, that is,
`V_N = 0` for the group `N` of the upper unitriangular matrices. It is weaker than
`Representation.IsCuspidal`, which asks for finite generation and for zero coinvariants under the
unipotent radicals of all proper `F`-parabolic subgroups of an algebraic group. -/
theorem subsingleton_coinvariants_unitriangularSubgroup_compactInduction {k F I β W : Type*}
    [Field k] [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Fintype I] [DecidableEq I] [LinearOrder β] [AddCommGroup W] [Module k W]
    {H : Subgroup (GL I F)} [CompactSpace (H ⧸ (Subgroup.center (GL I F)).subgroupOf H)]
    {σ : Representation k H W}
    [IsAdmissible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation]
    (hF : IsUnit (Nat.card 𝓀[F] : k)) {b : I → β} (hb : unitriangularSubgroup b F ≠ ⊥) :
    Subsingleton (Coinvariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp (unitriangularSubgroup b F).subtype)) :=
  have := hasCompactMatrixCoefficientsModCenter_compactInduction (σ := σ)
    (GeneralLinear.hasCofinalUnitProOrder F I hF)
  (Coinvariants.subsingleton_iff _).2 <|
    HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unitriangularSubgroup_eq_top
      (V := σ.compactInduction.toSubmodule) hF hb

end Representation
