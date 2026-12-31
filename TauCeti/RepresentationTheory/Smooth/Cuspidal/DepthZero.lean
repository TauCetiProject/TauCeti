/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.StandardParabolic
import Mathlib.Algebra.Algebra.ZMod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RepresentationTheory.Coinvariants.Semisimple
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Coinvariants
import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
import TauCeti.RepresentationTheory.Smooth.ResidueInflation

/-!
# Depth-zero cuspidal representations of `GLₙ`

Let `F` be a nonarchimedean local field with ring of integers `O` and residue field `k_F`, and let
`H` be a subgroup of `GL_{n+1}(F)` containing `GL_{n+1}(O)`, such as `F^× GL_{n+1}(O)`. Let `σ` be a
representation of `H` whose restriction to `GL_{n+1}(O)` is inflated from a representation `τ` of
`GL_{n+1}(k_F)`. If `τ` has no nonzero coinvariants under the unipotent radicals of the maximal
standard parabolic subgroups of `GL_{n+1}(k_F)`, then `c-Ind_H^G σ` is quasi-cuspidal.

Indeed, let `P = M N` be a maximal standard parabolic subgroup. By the Iwasawa decomposition
`GL_{n+1}(F) = P GL_{n+1}(O)`, and `P` normalizes `N`, so it is enough that `σ` has no nonzero
coinvariants under `H ∩ N`. This follows from the hypothesis, since `N(O)` maps onto `N(k_F)`.

The compact induction of a finitely generated module is finitely generated, so `c-Ind_H^G σ` is
cuspidal if the module of `σ` is finitely generated. For `GL₂`, over a coefficient field, the
hypothesis on `τ` says that no nonzero vector is fixed by the upper unitriangular matrices.

## Main results

* `Representation.coinvariantsKer_unitriangularSubgroup_subgroupOf_eq_top_of_residue`: vanishing of
  coinvariants passes from the residue field to `H ∩ N`, for any valuation subring.
* `Representation.isQuasiCuspidal_compactInduction_of_residue`: the compact induction is
  quasi-cuspidal, for `GL_{n+1}`.
* `Representation.isCuspidal_compactInduction_of_residue`: the compact induction of a finitely
  generated module is cuspidal, for `GL_{n+1}`.
* `Representation.isCuspidal_compactInduction_of_residue_fin_two`: the case of `GL₂` over a
  coefficient field, in terms of fixed vectors.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti TauCeti.GeneralLinear ValuativeRel
open scoped TauCeti.PointTopology

universe u

namespace Representation

section Valuation

variable {A F V α m : Type*} [CommRing A] [Field F] [AddCommGroup V] [Module A V] [Fintype m]
  [DecidableEq m] [LinearOrder α] {O : ValuationSubring F} {H : Subgroup (GL m F)}

/-- Let `O` be a valuation ring of `F`, let `H` be a subgroup of `GL_m(F)` containing `GL_m(O)`, and
let `σ` be a representation of `H` whose restriction to `GL_m(O)` is inflated from a representation
`τ` over the residue field. If the coinvariants of `τ` under a block unitriangular subgroup are
zero, then so are those of `σ` under the intersection of `H` with the block unitriangular subgroup
over `F`. -/
theorem coinvariantsKer_unitriangularSubgroup_subgroupOf_eq_top_of_residue
    {σ : Representation A H V} {τ : Representation A (GL m (IsLocalRing.ResidueField O)) V}
    (hO : (GeneralLinearGroup.map O.subtype).range ≤ H)
    (hσ : ∀ (g : GL m O) (hg : GeneralLinearGroup.map O.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map O.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue O) g))
    {b : m → α}
    (hτ : Coinvariants.ker (τ.comp
      (unitriangularSubgroup b (IsLocalRing.ResidueField O)).subtype) = ⊤) :
    Coinvariants.ker (σ.comp ((unitriangularSubgroup b F).subgroupOf H).subtype) = ⊤ := by
  rw [eq_top_iff, ← hτ, Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨⟨x, hx⟩, v⟩, rfl⟩
  rw [← map_generalLinearGroupMap_unitriangularSubgroup b IsLocalRing.residue_surjective] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyH : GeneralLinearGroup.map O.subtype y ∈ H := hO ⟨y, rfl⟩
  have hyN : (⟨_, hyH⟩ : H) ∈ (unitriangularSubgroup b F).subgroupOf H :=
    Subgroup.mem_subgroupOf.mpr ((mem_unitriangularSubgroup b).mpr
      (((mem_unitriangularSubgroup b).mp hy).map O.subtype))
  have h := Coinvariants.sub_mem_ker
    (ρ := σ.comp ((unitriangularSubgroup b F).subgroupOf H).subtype) ⟨_, hyN⟩ v
  simpa [hσ] using h

end Valuation

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] {n : ℕ}
  {H : Subgroup (GL (Fin (n + 1)) F)}

/-- A subgroup of `GL_m(F)` containing `GL_m` of the ring of integers is open. -/
private theorem isOpen_of_range_map_le {m : Type*} [Fintype m] [DecidableEq m]
    {H : Subgroup (GL m F)}
    (hO : (GeneralLinearGroup.map (valuation F).valuationSubring.subtype).range ≤ H) :
    IsOpen (H : Set (GL m F)) := by
  have hopen := HeckeRing.GLn.isOpen_integralGL_integer F m
  rw [(valuation F).integralGL_integer_eq, HeckeRing.GLn.integralGL,
    ValuationSubring.map_algebraMap_eq_map_subtype] at hopen
  exact Subgroup.isOpen_mono hO hopen

/-- **Depth-zero quasi-cuspidal representations of `GL_{n+1}`.** Let `H` be a subgroup of
`GL_{n+1}(F)` containing `GL_{n+1}` of the ring of integers, and let `σ` be a representation of `H`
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
  refine coinvariantsKer_compactInduction_eq_top_of_normalizer (isOpen_of_range_map_le hO)
    (fun g ↦ ?_) (coinvariantsKer_unitriangularSubgroup_subgroupOf_eq_top_of_residue hO hσ
      (hτ i hi))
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
as a module, then `c-Ind σ` is cuspidal. -/
theorem isCuspidal_compactInduction_of_residue [Module.Finite A V] {σ : Representation A H V}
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
  have := finite_asModule_compactInduction (isOpen_of_range_map_le hO) σ
  exact
    { isQuasiCuspidal_compactInduction_of_residue hO hσ hτ with
      finite := finite_asModule_comp_of_forall_exists_finite _ _ fun v ↦
        ⟨{v}, Set.finite_singleton v, fun g ↦ ⟨(pointsMulEquiv (n + 1)).symm g, v, rfl, by simp⟩⟩ }

/-- The coinvariants of a representation of `GL₂` over a finite field under the upper unitriangular
matrices are zero if these matrices fix no nonzero vector. -/
private theorem coinvariantsKer_unitriangularSubgroup_fin_two_eq_top {k V 𝕜 : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Field 𝕜] [Finite 𝕜] {τ : Representation k (GL (Fin 2) 𝕜) V}
    (hτ : ∀ v, (∀ x, τ (upperRightHom x) v = v) → v = 0) {i : Fin 2} (hi : i ≠ 0) :
    Coinvariants.ker (τ.comp (unitriangularSubgroup (fun a ↦ decide (i ≤ a)) 𝕜).subtype) = ⊤ := by
  obtain ⟨p, hp⟩ := CharP.exists 𝕜
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝕜 p⟩
  obtain rfl : i = 1 := by omega
  let f : Multiplicative 𝕜 →* unitriangularSubgroup (fun a : Fin 2 ↦ decide (1 ≤ a)) 𝕜 :=
    (upperRightHom (R := 𝕜)).toMonoidHom.codRestrict _ fun x ↦
      (mem_unitriangularSubgroup _).mpr (blockUnitriangular_iff_forall_le.mpr fun a b hab ↦ by
        revert hab
        fin_cases a <;> fin_cases b <;> simp)
  let _ : Algebra (ZMod p) 𝕜 := ZMod.algebra 𝕜 p
  have hG : IsPGroup p (Multiplicative 𝕜) := ZModModule.isPGroup_multiplicative p 𝕜
  refine top_le_iff.mp (le_trans (ge_of_eq ?_) (coinvariantsKer_comp_le _ f))
  refine coinvariantsKer_eq_top_of_isPGroup _ hG ((Submodule.eq_bot_iff _).mpr fun v hv ↦
    hτ v fun x ↦ ?_)
  exact hv (Multiplicative.ofAdd x)

/-- **Depth-zero cuspidal representations of `GL₂`.** Let `H` be a subgroup of `GL₂(F)` containing
`GL₂` of the ring of integers, and let `σ` be a finite-dimensional representation of `H` whose
restriction to that group is inflated from a representation `τ` over the residue field. If the upper
unitriangular matrices fix no nonzero vector of `τ`, then `c-Ind σ` is cuspidal. Under the further
hypotheses of `Representation.IsIrreducible.compactInduction_of_residue` it is also irreducible. -/
theorem isCuspidal_compactInduction_of_residue_fin_two {k : Type*} [Field k] [Module k V]
    [FiniteDimensional k V] {H : Subgroup (GL (Fin 2) F)} {σ : Representation k H V}
    (hO : (GeneralLinearGroup.map (valuation F).valuationSubring.subtype).range ≤ H)
    {τ : Representation k (GL (Fin 2) (IsLocalRing.ResidueField (valuation F).valuationSubring)) V}
    (hσ : ∀ (g : GL (Fin 2) (valuation F).valuationSubring)
      (hg : GeneralLinearGroup.map (valuation F).valuationSubring.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map (valuation F).valuationSubring.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue (valuation F).valuationSubring) g))
    (hτ : ∀ v, (∀ x, τ (upperRightHom x) v = v) → v = 0) :
    IsCuspidal (G := .of F (coordinateHopfAlgebra F 2)) (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp
        (pointsMulEquiv (R := F) (A := F) 2).toMonoidHom) := by
  have : Finite (IsLocalRing.ResidueField (valuation F).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[F])
  exact isCuspidal_compactInduction_of_residue (n := 1) hO hσ fun i hi ↦
    coinvariantsKer_unitriangularSubgroup_fin_two_eq_top hτ hi

end LocalField

end Representation
