/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Function.Basic
public import TauCeti.RepresentationTheory.MatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# Spherical functions as matrix coefficients for smooth linear forms

Let `K` be a compact open subgroup of a topological group `G` whose pro-order is invertible in a
field `E`. Suppose that the Hecke algebra of `(G, K)` acts through a character on the nonzero space
of `K`-fixed vectors of a representation `ρ` of `G` over `E`, and let `φ` be the spherical function
of this character. Let `χ` be a character of `G` with values in `E`. If the twist of `ρ` by `χ` is
smooth, then one of its matrix coefficients, for a smooth linear form, is a nonzero multiple of
`χ φ`. So conditions on the matrix coefficients of the twist for smooth linear forms, for instance
square-integrability modulo the centre, are conditions on `φ`.

## Main results

* `Representation.HasSphericalCharacter.exists_matrixCoefficient_charTwist_eq`: the statement above.

## References

* I. G. Macdonald, *Spherical functions on a group of p-adic type*, Publ. Ramanujan Inst. 2 (1971),
  Chapter I.
-/

public section

open Module TauCeti

namespace Representation

variable {E G V : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V]
  {ρ : Representation E G V} [TopologicalSpace G] [SeparatelyContinuousMul G] {K : Subgroup G}

/-- **A spherical matrix coefficient of a twist.** Let `ρ` be a representation over a field `E`, let
`K` be a compact open subgroup whose pro-order is invertible in `E`, for instance any compact open
subgroup if `E` has characteristic zero, and let the Hecke algebra of `K` act on the nonzero space
of `K`-fixed vectors of `ρ` through a character with spherical function `φ`. Let `χ` be a character
of `G` such that the twist of `ρ` by `χ` is smooth. Then the twist has a matrix coefficient, for a
smooth linear form, which is a nonzero multiple of `χ φ`. Neither `χ` nor `ρ` is assumed smooth,
since both are if the twist is. -/
theorem HasSphericalCharacter.exists_matrixCoefficient_charTwist_eq
    [FiniteStabilizerOrbits G (G ⧸ K)] {θ : K.HeckeFunctionAlgebra E →ₐ[E] E}
    (h : ρ.HasSphericalCharacter K θ) (hK : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (hKE : HasUnitProOrder E K) (χ : G →* Eˣ) [IsSmooth (charTwist χ ρ)] :
    ∃ l ∈ (charTwist χ ρ).dual.smoothVectors, ∃ v, l v ≠ 0 ∧
      ∀ g, (charTwist χ ρ).matrixCoefficient l v g = χ g * θ.sphericalFunction g * l v := by
  have := h.nontrivial
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace (ρ.comp K.subtype) 1)
  have hv0 : v ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
  have hfix := mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv
  -- On an open subgroup of `K` both `ρ` and its twist fix `v`, so `χ` is trivial there.
  have hχ : IsSmoothCharacter χ := isSmoothCharacter_iff.2 <|
    Subgroup.isOpen_mono (H₁ := K ⊓ (charTwist χ ρ).stabilizer v) (fun g hg ↦ by
      have hg' := mem_stabilizer.1 hg.2
      rw [charTwist_apply_apply, hfix g hg.1] at hg'
      exact MonoidHom.mem_ker.2 <| Units.ext <|
        smul_left_injective E hv0 (hg'.trans (one_smul E v).symm))
      (hK.inter (IsSmooth.isOpen_stabilizer v))
  have : IsSmooth ρ := (hχ.isSmooth_charTwist_iff ρ).1 ‹_›
  have : CompactSpace (⟨K, hK⟩ : OpenSubgroup G) := isCompact_iff_compactSpace.1 hKc
  obtain ⟨l, hl, hlK, hlv⟩ := ρ.exists_mem_smoothVectors_dual_forall_apply_eq_and_apply_ne_zero
    ⟨K, hK⟩ hKE hfix hv0
  refine ⟨l, hχ.mem_smoothVectors_dual_charTwist_iff.2 hl, v, hlv, fun g ↦ ?_⟩
  rw [matrixCoefficient_apply, charTwist_apply_apply, map_smul,
    h.map_apply_eq_sphericalFunction_smul hv l hlK
      (hKE.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hK g)).ne_zero, smul_eq_mul, smul_eq_mul,
    mul_assoc]

end Representation
