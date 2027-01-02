/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Function.Basic
public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.MeasureTheory.Group.OpenSubgroup.Quotient
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Square-integrability and spherical functions

Let `G` be a topological group, `Z` a normal subgroup, for instance the centre, `E` a field with an
embedding `ι : E →+* ℂ`, and `ρ` a representation of `G` over `E` which is `ι`-square-integrable
modulo `Z`. Its matrix coefficients for smooth linear forms are locally constant, and their absolute
values are taken after applying `ι`. So square-integrability is a statement about sums: if the
elements `x i` of `G` lie in distinct left cosets of `Z K`, for an open subgroup `K`, then
`∑ |ι (c (x i))| ^ 2` converges for every matrix coefficient `c` of a smooth linear form.

Suppose that `K` is open and compact, that its pro-order is invertible in `E`, and that the Hecke
algebra of `(G, K)` acts through a character on the nonzero space of `K`-fixed vectors of a
representation `ρ` over `E`. Let `χ` be a character of `G` with values in `E`. If the twist of `ρ`
by `χ` is smooth, then one of its matrix coefficients, for a smooth linear form, is a nonzero
multiple of `χ φ`, where `φ` is the spherical function of the character of the Hecke algebra. So if
the twist is `ι`-square-integrable modulo `Z`, then `∑ |ι (χ (x i) φ (x i))| ^ 2` converges for
elements `x i` as above.

## Main results

* `Representation.IsIotaSquareIntegrableMod.summable_norm_matrixCoefficient_sq`: the sums over
  cosets for the matrix coefficient of a vector and a smooth linear form.
* `Representation.HasSphericalCharacter.exists_matrixCoefficient_charTwist_eq`: a matrix
  coefficient, for a smooth linear form, which is a nonzero multiple of `χ φ`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §2.5.
* I. G. Macdonald, *Spherical functions on a group of p-adic type*, Publ. Ramanujan Inst. 2 (1971),
  Chapter I.
-/

public section

open MeasureTheory Module TauCeti
open scoped ENNReal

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

/-- **Square-integrability as a sum over cosets.** Let `ρ` be a representation over a field `E` that
is `ι`-square-integrable modulo `Z` for an embedding `ι : E →+* ℂ`, let `K` be an open subgroup and
let the elements `x i` of `G` lie in distinct left cosets of `Z K`. Then `∑ |ι (c (x i))| ^ 2`
converges for every matrix coefficient `c` of a smooth linear form `l`. The measure on `G ⧸ Z`
may be any left-invariant measure that is positive on nonempty open sets, for instance a Haar
measure. -/
theorem IsIotaSquareIntegrableMod.summable_norm_matrixCoefficient_sq {ι : E →+* ℂ}
    {Z : Subgroup G} [Z.Normal] [MeasurableSpace G] [BorelSpace (G ⧸ Z)] {μ : Measure (G ⧸ Z)}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (h : IsIotaSquareIntegrableMod ι ρ Z μ)
    {l : Dual E V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) (hK : IsOpen (K : Set G)) {I : Type*}
    {x : I → G} (hx : ∀ i j, (x i)⁻¹ * x j ∈ Z ⊔ K → i = j) :
    Summable fun i ↦ ‖ι (ρ.matrixCoefficient l v (x i))‖ ^ 2 := by
  have := h.toIsSmooth
  -- The absolute value of the coefficient is invariant under the image `B` in `G ⧸ Z` of an open
  -- subgroup `J ≤ K` that fixes `v`. So its sum over the cosets of `B` is finite.
  set J : Subgroup G := K ⊓ ρ.stabilizer v
  have hJ : IsOpen (J : Set G) := hK.inter (IsSmooth.isOpen_stabilizer v)
  set B : Subgroup (G ⧸ Z) := J.map (QuotientGroup.mk' Z)
  have hBo : IsOpen (B : Set (G ⧸ Z)) := QuotientGroup.isOpenMap_coe _ hJ
  let f : G ⧸ Z → ℝ≥0∞ := fun y ↦ ‖h.hasIotaUnitaryCentralCharacter.normCoeffMod l v y‖ₑ ^ 2
  have hf (y : G ⧸ Z) : f (y : (G ⧸ Z) ⧸ B).out = f y := by
    obtain ⟨⟨_, a, ha, rfl⟩, hy⟩ := QuotientGroup.mk_out_eq_mul B y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have hav : ρ a v = v := mem_stabilizer.1 ha.2
    rw [hy]
    simp only [f, QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, matrixCoefficient_apply, map_mul,
      HasIotaUnitaryCentralCharacter.normCoeffMod_mk, mul_apply_eq_comp, hav]
  have hint : ∫⁻ y, f y ∂μ < ∞ := by
    simpa [f] using lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (h.memLp hl v).eLpNorm_lt_top
  have hsum : μ B * ∑' q : (G ⧸ Z) ⧸ B, f q.out < ∞ :=
    (mul_tsum_le_lintegral_comp_quotientGroup_mk μ hBo.measurableSet fun q ↦ f q.out).trans_lt <| by
      simpa only [hf]
  have hlt : ∑' q : (G ⧸ Z) ⧸ B, f q.out ≠ ∞ := fun htop ↦ hsum.ne <| by
    rw [htop, ENNReal.mul_top (hBo.measure_ne_zero μ ⟨1, B.one_mem⟩)]
  -- The `x i` lie in distinct cosets.
  have hinj : Function.Injective fun i ↦ ((x i : G ⧸ Z) : (G ⧸ Z) ⧸ B) := by
    refine fun i j hij ↦ hx i j ?_
    obtain ⟨a, ha, hax⟩ := QuotientGroup.eq.1 hij
    have hz : a⁻¹ * ((x i)⁻¹ * x j) ∈ Z := QuotientGroup.eq.1 hax
    rw [sup_comm]
    simpa using mul_mem (Subgroup.mem_sup_left ha.1) (Subgroup.mem_sup_right hz)
  refine ((ENNReal.summable_toReal hlt).comp_injective hinj).congr fun i ↦ ?_
  rw [Function.comp_apply, hf]
  simp [f]

end Representation
