/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact

/-!
# Integration identifies the coinvariants of test functions

Let `G` be a totally disconnected locally compact group in which every compact subset lies in a
compact open subgroup whose pro-order is invertible in the commutative ring `A`. The unipotent
radical of a parabolic subgroup of a `p`-adic reductive group is an example, if `p` is a unit in
`A`. Let `M` be an `A`-module and let `μ` be a Haar measure on `G` with values in `A` that gives
some compact open subgroup `U₀` a volume in `Aˣ`. Then the integral

`C_c^∞(G, M) → M, f ↦ ∫ f dμ`

is surjective, and it is invariant under right translation. Its kernel is spanned by the differences
`g f - f`, so that the coinvariants of `G` on `C_c^∞(G, M)` are `M`.

## Main definitions

* `TauCeti.HaarMeasureWithValues.integralSection`: the section `m ↦ 1_{U₀} • (μ(U₀)⁻¹ • m)` of the
  integral.

## Main results

* `TauCeti.HaarMeasureWithValues.integral_compactlySupportedRightRep`: right invariance.
* `TauCeti.HaarMeasureWithValues.integral_integralSection`: the integral is surjective.
* `TauCeti.HaarMeasureWithValues.ker_integral_eq_coinvariantsKer_compactlySupportedRightRep`: its
  kernel is the coinvariant kernel.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.1.
-/

public section

open LocallyConstant Representation TopologicalSpace

namespace TauCeti.HaarMeasureWithValues

variable {A G M : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup M] [Module A M]
  (hG : ∀ C : Set G, IsCompact C →
    ∃ U : CompactOpenSubgroup G, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U)
  (μ : HaarMeasureWithValues A G)

include hG in
/-- **The integral is invariant under right translation** if every compact subset of `G` lies in a
compact open subgroup of invertible pro-order. -/
theorem integral_compactlySupportedRightRep (g : G) (f : compactlySupported A G M) :
    μ.integral (compactlySupportedRightRep A G M g f) = μ.integral f := by
  obtain ⟨U, hU, hg⟩ := hG _ (isCompact_singleton (x := g⁻¹))
  have h : rightTranslation A A G g⁻¹ μ = μ := by
    rw [rightTranslation_apply_eq_smul U.isCompact hU,
      rightTranslationCharacter_apply_of_mem U.isCompact hU (U₁ := U.toOpenSubgroup) U.isCompact
        (hg rfl), Units.val_one, one_smul]
  have hR : compactlySupportedRightRep A G M g f =
      compactlySupportedRep A Gᵐᵒᵖ G M (MulOpposite.op g⁻¹) f :=
    compactlySupported.ext fun x ↦ by simp
  rw [hR, ← integral_rightTranslation, h]

variable {U₀ : CompactOpenSubgroup G}
  (hμ : IsUnit (μ (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact)))

/-- **A section of the integral**: the test function `1_{U₀} • (μ(U₀)⁻¹ • m)` of integral `m`. -/
noncomputable def integralSection : M →ₗ[A] compactlySupported A G M where
  toFun m := ⟨compactOpenIndicator (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact)
    (hμ.unit⁻¹ • m), compactOpenIndicator_mem_compactlySupported _ _⟩
  map_add' m m' := Subtype.ext <|
    (congrArg _ (smul_add _ m m')).trans (compactOpenIndicator_add _ _ _)
  map_smul' a m := Subtype.ext <|
    (congrArg _ (smul_comm _ a m)).trans (compactOpenIndicator_smul _ a _)

/-- The underlying function of `integralSection`. -/
theorem coe_integralSection (m : M) : (μ.integralSection hμ m : LocallyConstant G M) =
    compactOpenIndicator (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact) (hμ.unit⁻¹ • m) :=
  (rfl)

/-- The integral of `integralSection` is `m`. -/
@[simp]
theorem integral_integralSection (m : M) : μ.integral (μ.integralSection hμ m) = m :=
  (CompactOpensAddContent.integral_compactOpenIndicator _ _ _).trans <| by
    rw [Units.smul_def, smul_smul, IsUnit.mul_val_inv, one_smul]

include hG hμ in
/-- **Integration identifies the coinvariants of test functions**: the integral of a test function
`f` is zero if and only if `f` is a linear combination of differences `g f' - f'` of test functions
and their right translates. -/
theorem ker_integral_eq_coinvariantsKer_compactlySupportedRightRep :
    LinearMap.ker (μ.integral (M := M)) = Coinvariants.ker (compactlySupportedRightRep A G M) := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.2 ?_)
  · -- Average `f` over a compact open subgroup `U` containing its support.
    obtain ⟨U, hU, hfU⟩ := hG _ (hasCompactSupport_iff_isCompact_support.1
      (mem_compactlySupported.1 f.property))
    have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isCompact
    let R : Representation A U.toSubgroup (compactlySupported A G M) :=
      (compactlySupportedRightRep A G M).comp U.toSubgroup.subtype
    have hR (u : U.toSubgroup) (k : compactlySupported A G M) (x : G) :
        (R u k).val x = k.val (x * u) := compactlySupportedRightRep_apply_coe _ _ _
    let g := R.smoothAverage hU f
    have hgf : g - f ∈ Coinvariants.ker (compactlySupportedRightRep A G M) :=
      coinvariantsKer_comp_le _ U.toSubgroup.subtype (smoothAverage_apply_sub_mem_ker R hU f)
    have hgU : (g : LocallyConstant G M) =
        compactOpenIndicator (U.toOpenSubgroup.toCompactOpens U.isCompact) (g.val 1) := by
      ext x
      by_cases hx : x ∈ U
      · rw [compactOpenIndicator_of_mem (OpenSubgroup.mem_toCompactOpens.2 hx)]
        have h := congrArg (fun k : compactlySupported A G M ↦ k.val 1)
          (apply_smoothAverage_apply R hU ⟨x, hx⟩ f)
        simp only [hR, one_mul] at h
        exact h
      · rw [compactOpenIndicator_of_notMem (mt OpenSubgroup.mem_toCompactOpens.1 hx)]
        have h0 (u : U.toSubgroup) : f.val (x * u) = 0 := by
          by_contra hne
          exact hx ((U.toSubgroup.mul_mem_cancel_right u.property).1 (hfU hne))
        have h := map_smoothAverage_of_forall_apply_eq R hU (compactlySupported.evalₗ A M x)
          (v := f) fun u ↦ by
            rw [compactlySupported.evalₗ_apply, compactlySupported.evalₗ_apply, hR, h0,
              ← mul_one x, ← Subgroup.coe_one U.toSubgroup, h0]
        rw [compactlySupported.evalₗ_apply, compactlySupported.evalₗ_apply] at h
        exact h.trans (by rw [← mul_one x, ← Subgroup.coe_one U.toSubgroup, h0])
    have h1 : g.val 1 = 0 := by
      have h := map_smoothAverage_of_forall_apply_eq R hU (μ.integral (M := M)) (v := f)
        fun u ↦ μ.integral_compactlySupportedRightRep hG u f
      have hg : g = ⟨_, compactOpenIndicator_mem_compactlySupported _ _⟩ := Subtype.ext hgU
      rw [LinearMap.mem_ker.1 hf] at h
      change μ.integral g = 0 at h
      rw [hg, CompactOpensAddContent.integral_compactOpenIndicator] at h
      exact (μ.isUnit_apply_toCompactOpens_of_hasUnitProOrder U₀.isCompact hμ U.isCompact
        hU).smul_eq_zero.1 h
    have hg0 : g = 0 := Subtype.ext (by rw [hgU, h1, compactOpenIndicator_zero]; rfl)
    rwa [hg0, zero_sub, neg_mem_iff] at hgf
  · rintro _ ⟨⟨g, f⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub,
      μ.integral_compactlySupportedRightRep hG, sub_self]

end TauCeti.HaarMeasureWithValues
