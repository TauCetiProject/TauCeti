/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LevelAlgebra
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
public import TauCeti.RepresentationTheory.Smooth.HeckeAction
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift

/-!
# Test functions of the universal level algebra

For a compact open subgroup `U`, the test function `a ⋆ 1_U` is bi-invariant precisely when
`a` preserves `U`-fixed vectors in every representation. Its coefficients on the cosets recover
the entire action of `a` on fixed vectors. With Haar volume of `U` normalized to `1`, products
of level operators become convolutions, and the test functions act by integration.

The coset and convolution descriptions of Hecke operators are as in Bushnell and Henniart,
*The Local Langlands Conjecture for GL(2)*, §4.2.
-/

public section

open MonoidAlgebra Representation LocallyConstant
open scoped Pointwise

universe u v

namespace TauCeti

variable {R G : Type*} [CommSemiring R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {U : OpenSubgroup G} {hU : IsCompact (U : Set G)}

-- Computing on the identity coset identifies the abstract action with the test function.
private theorem coeff_cosetVector (a : R[G]) (x : G) :
    ((ofMulAction R G (G ⧸ U.toSubgroup)).asAlgebraHom a
      (single ((1 : G) : G ⧸ U.toSubgroup) 1)).coeff x =
        (convIndicator R U hU a : LocallyConstant G R) x := by
  rw [convIndicator_apply]
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.mapDomain_add, ha, hb]
  | single g c =>
    simp [asAlgebraHom_single, ofMulAction_single, MulAction.Quotient.smul_mk]

/-- The test function of a group-algebra element is left `U`-invariant precisely when the
element preserves `U`-fixed vectors in every representation. Right invariance is automatic. -/
theorem mem_universalLevelAlgebra_iff_convIndicator (a : R[G]) :
    a ∈ U.toSubgroup.toSubmonoid.universalLevelAlgebra R ↔
      ∀ u ∈ U, ∀ x, (convIndicator R U hU a : LocallyConstant G R) (u * x) =
        (convIndicator R U hU a : LocallyConstant G R) x := by
  rw [Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff,
    mem_weightSpace_comp_subgroup_subtype_one_iff]
  constructor
  · intro h u hu x
    have he := congrArg (fun z : R[G ⧸ U.toSubgroup] ↦ z.coeff (u * x : G)) (h u hu)
    simpa [coeff_ofMulAction, MulAction.Quotient.smul_mk, coeff_cosetVector (hU := hU)]
      using he.symm
  · intro h u hu
    apply MonoidAlgebra.ext
    refine Finsupp.ext fun y ↦ ?_
    induction y using QuotientGroup.induction_on with | H x =>
    simpa [coeff_ofMulAction, MulAction.Quotient.smul_mk, coeff_cosetVector (hU := hU)]
      using h u⁻¹ (U.inv_mem hu) x

/-- Every compactly supported test function invariant on both sides under `U` has a lift to
the universal level algebra, without division by the size of any coset orbit. -/
theorem exists_convIndicator_eq_of_biinvariant (f : compactlySupported R G R)
    (hl : ∀ u ∈ U, ∀ x, (f : LocallyConstant G R) (u * x) = (f : LocallyConstant G R) x)
    (hr : ∀ u ∈ U, ∀ x, (f : LocallyConstant G R) (x * u) = (f : LocallyConstant G R) x) :
    ∃ a : U.toSubgroup.toSubmonoid.universalLevelAlgebra R, convIndicator R U hU a = f := by
  obtain ⟨a, ha⟩ := (mem_range_convIndicator_iff (hU := hU)).2 hr
  exact ⟨⟨a, (mem_universalLevelAlgebra_iff_convIndicator (hU := hU) a).2 (ha ▸ hl)⟩, ha⟩

/-- Elements with the same test function agree on `U`-fixed vectors in any representation,
regardless of the universe of the representation. -/
theorem _root_.Representation.asAlgebraHom_apply_eq_of_convIndicator_eq {V : Type*}
    [AddCommMonoid V] [Module R V] (ρ : Representation R G V) {a b : R[G]}
    (h : convIndicator R U hU a = convIndicator R U hU b)
    {v : V} (hv : U.toSubgroup ≤ ρ.stabilizer v) : ρ.asAlgebraHom a v = ρ.asAlgebraHom b v := by
  let e : R[G ⧸ U.toSubgroup] := single ((1 : G) : G ⧸ U.toSubgroup) 1
  have hcoset : (ofMulAction R G (G ⧸ U.toSubgroup)).asAlgebraHom a e =
      (ofMulAction R G (G ⧸ U.toSubgroup)).asAlgebraHom b e := by
    apply MonoidAlgebra.ext
    refine Finsupp.ext fun y ↦ ?_
    induction y using QuotientGroup.induction_on with | H x =>
    rw [coeff_cosetVector (hU := hU), coeff_cosetVector (hU := hU), h]
  have he : ρ.cosetLift U.toSubgroup v hv e = v := by simp [e]
  simpa only [IntertwiningMap.apply_asAlgebraHom, he] using
    congrArg (fun z ↦ ρ.cosetLift U.toSubgroup v hv z) hcoset

/-- Two group-algebra elements have the same test function if and only if they act identically
on the fixed vectors of every representation in the universe of the coset representation.
Neither element needs to preserve the fixed subspace for this criterion. -/
theorem convIndicator_eq_iff_forall_asAlgebraHom_apply_eq {R : Type u} {G : Type v}
    [CommSemiring R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {U : OpenSubgroup G} {hU : IsCompact (U : Set G)} (a b : R[G]) :
    convIndicator R U hU a = convIndicator R U hU b ↔
      ∀ (V : Type (max u v)) [AddCommMonoid V] [Module R V] (ρ : Representation R G V)
        (v : V), U.toSubgroup ≤ ρ.stabilizer v → ρ.asAlgebraHom a v = ρ.asAlgebraHom b v := by
  refine ⟨fun h _ _ _ ρ _ hv ↦ ρ.asAlgebraHom_apply_eq_of_convIndicator_eq h hv, fun h ↦ ?_⟩
  have hcoset := h _ (ofMulAction R G (G ⧸ U.toSubgroup)) _
    (le_stabilizer_ofMulAction_single_one R U.toSubgroup)
  ext x
  rw [← coeff_cosetVector, ← coeff_cosetVector, hcoset]

namespace HaarMeasureWithValues

variable [T2Space G] (μ : HaarMeasureWithValues R G)

/-- Convolving a left `U`-invariant function by the indicator of `U` on the left multiplies
it by the volume of `U`. -/
theorem convolution_convIndicator_one (f : compactlySupported R G R)
    (hf : ∀ u ∈ U, ∀ x, (f : LocallyConstant G R) (u * x) = (f : LocallyConstant G R) x) :
    μ.convolution (convIndicator R U hU 1) f = μ (U.toCompactOpens hU) • f := by
  classical
  ext x
  rw [convolution_apply, Submodule.coe_smul, LocallyConstant.coe_smul, Pi.smul_apply,
    ← μ.integral_compactOpenIndicator (U.toCompactOpens hU) ((f : LocallyConstant G R) x)]
  congr 1
  ext y
  simp only [compactlySupported.sliceRight_apply, convolutionKernel_apply, coe_convIndicator_one,
    coe_compactOpenIndicator, OpenSubgroup.coe_toCompactOpens]
  by_cases hy : y ∈ U
  · simp [Set.indicator_of_mem hy, hf y⁻¹ (U.inv_mem hy)]
  · simp [Set.indicator_of_notMem hy]

/-- If `b` preserves the `U`-fixed vectors in every representation, the test function of `a b`
is the convolution of the two test functions, for Haar measure giving `U` volume `1`. No
left-invariance assumption is needed on the test function of `a`. -/
theorem convolution_convIndicator_eq (hμ : μ (U.toCompactOpens hU) = 1) (a : R[G])
    {b : R[G]} (hb : b ∈ U.toSubgroup.toSubmonoid.universalLevelAlgebra R) :
    μ.convolution (convIndicator R U hU a) (convIndicator R U hU b) =
      convIndicator R U hU (a * b) := by
  have hunit := μ.convolution_convIndicator_one (hU := hU) (convIndicator R U hU b)
    ((mem_universalLevelAlgebra_iff_convIndicator (hU := hU) b).1 hb)
  rw [hμ, one_smul] at hunit
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [add_mul, ha, ha']
  | single g c =>
    have hsingle : convIndicator R U hU (single g c) =
        c • compactlySupportedRep R G G R g (convIndicator R U hU 1) := by
      simpa only [mul_one] using (convIndicator_single_mul (U := U) (hU := hU) g c 1)
    rw [hsingle, map_smul, LinearMap.smul_apply, convolution_compactlySupportedRep_left,
      hunit, convIndicator_single_mul]

/-- With `U` of volume `1`, the integrated action of `a ⋆ 1_U` on a `U`-fixed vector is the
ordinary group-algebra action of `a`. The equality holds even if `a` does not preserve the
fixed subspace. -/
theorem integratedAction_convIndicator {V : Type*} [AddCommMonoid V] [Module R V]
    (ρ : Representation R G V) [ρ.IsSmooth] (hμ : μ (U.toCompactOpens hU) = 1)
    (a : R[G]) {v : V} (hv : U.toSubgroup ≤ ρ.stabilizer v) :
    μ.integratedAction ρ (convIndicator R U hU a) v = ρ.asAlgebraHom a v := by
  have hIndicator : convIndicator R U hU (1 : R[G]) =
      ⟨compactOpenIndicator (U.toCompactOpens hU) 1,
        compactOpenIndicator_mem_compactlySupported _ _⟩ := by
    ext x
    rw [coe_convIndicator_one, coe_compactOpenIndicator, OpenSubgroup.coe_toCompactOpens]
  have hunit : μ.integratedAction ρ (convIndicator R U hU (1 : R[G])) v = v := by
    rw [hIndicator, integratedAction_compactOpenIndicator, hμ, one_smul, one_smul]
    exact fun g hg ↦ mem_stabilizer.1 (hv (OpenSubgroup.mem_toCompactOpens.mp hg))
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g c =>
    rw [← mul_one (single g c), convIndicator_single_mul, map_smul, LinearMap.smul_apply,
      integratedAction_compactlySupportedRep, hunit, mul_one, asAlgebraHom_single,
      LinearMap.smul_apply]

end HaarMeasureWithValues

end TauCeti
