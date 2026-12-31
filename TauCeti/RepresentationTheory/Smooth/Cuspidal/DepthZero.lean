/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.StandardParabolic
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import TauCeti.RepresentationTheory.Coinvariants.Unitriangular
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Coinvariants
import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
import TauCeti.RepresentationTheory.Smooth.ResidueInflation
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Depth-zero cuspidal representations of `GLₙ`

Let `F` be a field with the topology of a valuative relation, for example a nonarchimedean local
field, with valuation ring `O` and residue field `k_F`. Let `H` be a subgroup of `GL_{n+1}(F)`
containing `GL_{n+1}(O)`, such as `F^× GL_{n+1}(O)`, and let `σ` be a representation of `H` whose
restriction to `GL_{n+1}(O)` is inflated from a representation `τ` of `GL_{n+1}(k_F)`. If `τ` has no
nonzero coinvariants under the unipotent radicals of the maximal standard parabolic subgroups of
`GL_{n+1}(k_F)`, then `c-Ind_H^G σ` is quasi-cuspidal.

Indeed, let `P = M N` be a maximal standard parabolic subgroup. By the Iwasawa decomposition
`GL_{n+1}(F) = P GL_{n+1}(O)`, and `P` normalizes `N`, so it is enough that `σ` has no nonzero
coinvariants under `H ∩ N`. This follows from the hypothesis, since `N(O)` maps onto `N(k_F)`.

The compact induction of a finitely generated representation is finitely generated, so
`c-Ind_H^G σ` is cuspidal if `σ` is finitely generated over the group algebra of `H`. If the residue
field is finite and the coefficients are a field, the hypothesis on `τ` follows if these unipotent
radicals fix no nonzero vector.

## Main results

* `Representation.isQuasiCuspidal_compactInduction_of_residue`: the compact induction is
  quasi-cuspidal, for `GL_{n+1}`.
* `Representation.isCuspidal_compactInduction_of_residue`: the compact induction of a finitely
  generated representation is cuspidal, for `GL_{n+1}`.
* `Representation.isCuspidal_compactInduction_of_residue_of_invariants_eq_bot`: the same with the
  hypothesis in terms of fixed vectors, over a coefficient field and with a finite residue field.
  The case of `GL₂` is `Representation.isCuspidal_compactInduction_of_residue_fin_two`, in
  `TauCeti.RepresentationTheory.GL2.DepthZero`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti TauCeti.GeneralLinear ValuativeRel
open scoped MonoidAlgebra TauCeti.PointTopology

universe u

namespace Representation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsValuativeTopology F]
  {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] {n : ℕ}
  {H : Subgroup (GL (Fin (n + 1)) F)}

/-- **Depth-zero quasi-cuspidal representations of `GL_{n+1}`.** Let `H` be a subgroup of
`GL_{n+1}(F)` containing `GL_{n+1}` of the valuation ring, and let `σ` be a representation of `H`
whose restriction to that group is inflated from a representation `τ` over the residue field. If for
each `i ≠ 0` the coinvariants of `τ` under the matrices `[1, *; 0, 1]` with first diagonal block of
size `i` are zero, then `c-Ind σ` is quasi-cuspidal. -/
theorem isQuasiCuspidal_compactInduction_of_residue {σ : Representation A H V}
    (hO : (GeneralLinearGroup.map (valuation F).valuationSubring.subtype).range ≤ H)
    {τ : Representation A
      (GL (Fin (n + 1)) (IsLocalRing.ResidueField (valuation F).valuationSubring)) V}
    (hσ : ∀ (g : GL (Fin (n + 1)) (valuation F).valuationSubring)
      (hg : GeneralLinearGroup.map (valuation F).valuationSubring.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map (valuation F).valuationSubring.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue (valuation F).valuationSubring) g))
    (hτ : ∀ i : Fin (n + 1), i ≠ 0 → Coinvariants.ker
      (τ.comp (unitriangularSubgroup (fun a ↦ decide (i ≤ a)) _).subtype) = ⊤) :
    IsQuasiCuspidal (G := .of F (coordinateHopfAlgebra F (n + 1)))
      (V := σ.compactInduction.toSubmodule) (σ.compactInduction.toRepresentation.comp
        (pointsMulEquiv (R := F) (A := F) (n + 1)).toMonoidHom) := by
  have := isSmooth_of_residue hσ
  refine isQuasiCuspidal_comp_pointsMulEquiv_iff.mpr ⟨inferInstance, fun i hi ↦ ?_⟩
  refine coinvariantsKer_compactInduction_eq_top_of_normalizer
    ((valuation F).isOpen_valuationSubring.isOpenEmbedding_subtypeVal
      |>.isOpen_of_range_generalLinearGroup_map_le hO) (fun g ↦ ?_)
    (coinvariantsKer_unitriangularSubgroup_subgroupOf_eq_top_of_surjective
      IsLocalRing.residue_surjective ((Subgroup.map_le_range _ _).trans hO)
      (fun g _ ↦ hσ g _) (hτ i hi))
  -- The Iwasawa decomposition: `g k` is block upper triangular for some integral `k`.
  obtain ⟨k, hk⟩ :=
    (valuation F).valuationSubring.isValuationPair_toSubring.exists_mul_blockTriangular
      (fun a ↦ decide (i ≤ a)) g.val
  refine ⟨g * GeneralLinearGroup.map (valuation F).valuationSubring.subtype k,
    blockTriangularGroup_le_normalizer_unitriangularSubgroup F _
      (mem_blockTriangularGroup_iff.mpr hk),
    GeneralLinearGroup.map (valuation F).valuationSubring.subtype k⁻¹, hO ⟨k⁻¹, rfl⟩, ?_⟩
  rw [map_inv, mul_inv_cancel_right]

/-- **Depth-zero cuspidal representations of `GL_{n+1}`.** In the situation of
`Representation.isQuasiCuspidal_compactInduction_of_residue`, if `σ` is moreover finitely generated
over the group algebra of `H`, for instance if `V` is a finitely generated `A`-module, then
`c-Ind σ` is cuspidal. -/
theorem isCuspidal_compactInduction_of_residue {σ : Representation A H V}
    [Module.Finite A[H] σ.asModule]
    (hO : (GeneralLinearGroup.map (valuation F).valuationSubring.subtype).range ≤ H)
    {τ : Representation A
      (GL (Fin (n + 1)) (IsLocalRing.ResidueField (valuation F).valuationSubring)) V}
    (hσ : ∀ (g : GL (Fin (n + 1)) (valuation F).valuationSubring)
      (hg : GeneralLinearGroup.map (valuation F).valuationSubring.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map (valuation F).valuationSubring.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue (valuation F).valuationSubring) g))
    (hτ : ∀ i : Fin (n + 1), i ≠ 0 → Coinvariants.ker
      (τ.comp (unitriangularSubgroup (fun a ↦ decide (i ≤ a)) _).subtype) = ⊤) :
    IsCuspidal (G := .of F (coordinateHopfAlgebra F (n + 1)))
      (V := σ.compactInduction.toSubmodule) (σ.compactInduction.toRepresentation.comp
        (pointsMulEquiv (R := F) (A := F) (n + 1)).toMonoidHom) := by
  have := isSmooth_of_residue hσ
  have := finite_asModule_compactInduction
    ((valuation F).isOpen_valuationSubring.isOpenEmbedding_subtypeVal
      |>.isOpen_of_range_generalLinearGroup_map_le hO) σ
  exact
    { isQuasiCuspidal_compactInduction_of_residue hO hσ hτ with
      finite := finite_asModule_comp_of_forall_exists_finite _ _ fun v ↦
        ⟨{v}, Set.finite_singleton v, fun g ↦ ⟨(pointsMulEquiv (n + 1)).symm g, v, rfl, by simp⟩⟩ }

/-- **Depth-zero cuspidal representations of `GL_{n+1}`, in terms of fixed vectors.** In the
situation of `Representation.isCuspidal_compactInduction_of_residue`, let the coefficients be a
field and the residue field be finite. If for each `i ≠ 0` the matrices `[1, *; 0, 1]` over the
residue field with first diagonal block of size `i` fix no nonzero vector of `τ`, then `c-Ind σ` is
cuspidal. -/
theorem isCuspidal_compactInduction_of_residue_of_invariants_eq_bot {k : Type*} [Field k]
    [Module k V] [Finite (IsLocalRing.ResidueField (valuation F).valuationSubring)]
    {σ : Representation k H V} [Module.Finite k[H] σ.asModule]
    (hO : (GeneralLinearGroup.map (valuation F).valuationSubring.subtype).range ≤ H)
    {τ : Representation k
      (GL (Fin (n + 1)) (IsLocalRing.ResidueField (valuation F).valuationSubring)) V}
    (hσ : ∀ (g : GL (Fin (n + 1)) (valuation F).valuationSubring)
      (hg : GeneralLinearGroup.map (valuation F).valuationSubring.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map (valuation F).valuationSubring.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue (valuation F).valuationSubring) g))
    (hτ : ∀ i : Fin (n + 1), i ≠ 0 →
      invariants (τ.comp (unitriangularSubgroup (fun a ↦ decide (i ≤ a)) _).subtype) = ⊥) :
    IsCuspidal (G := .of F (coordinateHopfAlgebra F (n + 1)))
      (V := σ.compactInduction.toSubmodule) (σ.compactInduction.toRepresentation.comp
        (pointsMulEquiv (R := F) (A := F) (n + 1)).toMonoidHom) := by
  obtain ⟨p, hp⟩ := CharP.exists (IsLocalRing.ResidueField (valuation F).valuationSubring)
  have : Fact p.Prime :=
    ⟨CharP.char_is_prime (IsLocalRing.ResidueField (valuation F).valuationSubring) p⟩
  exact isCuspidal_compactInduction_of_residue hO hσ fun i hi ↦
    coinvariantsKer_unitriangularSubgroup_eq_top (p := p) (by simp) (hτ i hi)

end Representation
