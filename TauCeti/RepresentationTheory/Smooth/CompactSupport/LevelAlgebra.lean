/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Level.Algebra
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift

/-!
# Test functions of the universal level algebra

For a compact open subgroup `U`, the test function `a ⋆ 1_U` is bi-invariant precisely when
`a` preserves `U`-fixed vectors in every representation. Its coefficients on the cosets recover
the entire action of `a` on fixed vectors. The convolution and integrated action formulas
carry a factor of the Haar volume of `U`, which disappears at volume `1`.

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

private theorem asAlgebraHom_single_one_eq_iff {a b : R[G]} :
    (ofMulAction R G (G ⧸ U.toSubgroup)).asAlgebraHom a (single ((1 : G) : G ⧸ U.toSubgroup) 1) =
      (ofMulAction R G (G ⧸ U.toSubgroup)).asAlgebraHom b (single ((1 : G) : G ⧸ U.toSubgroup) 1) ↔
        convIndicator R U hU a = convIndicator R U hU b := by
  rw [MonoidAlgebra.ext_iff, Finsupp.ext_iff, QuotientGroup.forall_mk]
  simp only [coeff_ofMulAction_asAlgebraHom_single_one_eq_convIndicator (hU := hU)]
  exact ⟨fun h ↦ by ext x; exact h x, fun h x ↦ by rw [h]⟩

/-- The test function of a group-algebra element is left `U`-invariant precisely when the
element preserves `U`-fixed vectors in every representation. Right invariance is automatic. -/
theorem mem_universalLevelAlgebra_iff_convIndicator (a : R[G]) :
    a ∈ U.toSubgroup.toSubmonoid.universalLevelAlgebra R ↔
      ∀ u ∈ U, ∀ x, (convIndicator R U hU a : LocallyConstant G R) (u * x) =
        (convIndicator R U hU a : LocallyConstant G R) x := by
  rw [Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff,
    mem_weightSpace_comp_subgroup_subtype_one_iff]
  simp only [← asAlgebraHom_single_one, ← mul_apply_eq_comp, ← map_mul,
    asAlgebraHom_single_one_eq_iff (hU := hU)]
  constructor
  · intro h u hu x
    have he := congrArg (fun f : compactlySupported R G R ↦ (f : LocallyConstant G R) x)
      (h u⁻¹ (U.inv_mem hu))
    simpa only [convIndicator_single_mul_apply, inv_inv, one_mul] using he
  · intro h u hu
    ext x
    simpa only [convIndicator_single_mul_apply, one_mul] using h u⁻¹ (U.inv_mem hu) x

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
      (ofMulAction R G (G ⧸ U.toSubgroup)).asAlgebraHom b e :=
    (asAlgebraHom_single_one_eq_iff (hU := hU)).2 h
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
  exact (asAlgebraHom_single_one_eq_iff (hU := hU)).1 hcoset

namespace HaarMeasureWithValues

variable (μ : HaarMeasureWithValues R G)

section Convolution

variable [T2Space G]

/-- Convolving a left `U`-invariant function by the indicator of `U` on the left multiplies
it by the volume of `U`. -/
theorem convolution_convIndicator_one (f : compactlySupported R G R)
    (hf : ∀ u ∈ U, ∀ x, (f : LocallyConstant G R) (u * x) = (f : LocallyConstant G R) x) :
    μ.convolution (convIndicator R U hU 1) f = μ (U.toCompactOpens hU) • f := by
  ext x
  rw [μ.convolution_apply_eq_mul_heckeConv U hU _ _
    (fun u hu y ↦ convIndicator_apply_mul_of_mem 1 y hu) hf, coe_convIndicator_one]
  have he := Subgroup.heckeConv_indicator_one_left (K := U.toSubgroup)
    (f := (f : LocallyConstant G R)) (fun x u hu ↦ hf u hu x)
  exact congrArg (fun F : G → R ↦ μ (U.toCompactOpens hU) * F x) he

/-- If `b` preserves the `U`-fixed vectors in every representation, the convolution of the
level test functions of `a` and `b` is the test function of `a * b` scaled by the volume of `U`.
No left-invariance assumption is needed on the test function of `a`. -/
theorem convolution_convIndicator_convIndicator (a : R[G])
    {b : R[G]} (hb : b ∈ U.toSubgroup.toSubmonoid.universalLevelAlgebra R) :
    μ.convolution (convIndicator R U hU a) (convIndicator R U hU b) =
      μ (U.toCompactOpens hU) • convIndicator R U hU (a * b) := by
  have hunit := μ.convolution_convIndicator_one (hU := hU) (convIndicator R U hU b)
    ((mem_universalLevelAlgebra_iff_convIndicator (hU := hU) b).1 hb)
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [add_mul, ha, ha', smul_add]
  | single g c =>
    have hsingle : convIndicator R U hU (single g c) =
        c • compactlySupportedRep R G G R g (convIndicator R U hU 1) := by
      simpa only [mul_one] using (convIndicator_single_mul (U := U) (hU := hU) g c 1)
    rw [hsingle, map_smul, LinearMap.smul_apply, convolution_compactlySupportedRep_left,
      hunit, convIndicator_single_mul, map_smul, smul_comm c]

end Convolution

/-- The integrated action of `a ⋆ 1_U` on a `U`-fixed vector is the group-algebra action of `a`
scaled by the volume of `U`. The equality holds even if `a` does not preserve the fixed subspace. -/
theorem integratedAction_convIndicator {V : Type*} [AddCommMonoid V] [Module R V]
    (ρ : Representation R G V) [ρ.IsSmooth]
    (a : R[G]) {v : V} (hv : U.toSubgroup ≤ ρ.stabilizer v) :
    μ.integratedAction ρ (convIndicator R U hU a) v =
      μ (U.toCompactOpens hU) • ρ.asAlgebraHom a v := by
  rw [μ.integratedAction_eq_smul_heckeOp U hU ρ _
    (fun u hu y ↦ convIndicator_apply_mul_of_mem a y hu) (fun u hu ↦ mem_stabilizer.1 (hv hu))]
  congr 1
  let e : R[G ⧸ U.toSubgroup] := single ((1 : G) : G ⧸ U.toSubgroup) 1
  let z := (ofMulAction R G (G ⧸ U.toSubgroup)).asAlgebraHom a e
  let L := ρ.cosetLift U.toSubgroup v hv
  have he : L e = v := by simp [L, e]
  have hz : L z = ρ.asAlgebraHom a v := by
    rw [IntertwiningMap.apply_asAlgebraHom, he]
  have hcoeff (q : G ⧸ U.toSubgroup) :
      z.coeff q = (convIndicator R U hU a : LocallyConstant G R) q.out := by
    simpa only [Quotient.out_eq] using
      coeff_ofMulAction_asAlgebraHom_single_one_eq_convIndicator (hU := hU) a q.out
  classical
  rw [heckeOp_def, ← hz, ← z.sum_coeff_single, Finsupp.sum, map_sum]
  rw [finsum_eq_sum_of_support_subset (s := z.coeff.support)]
  · exact Finset.sum_congr rfl fun q _ ↦ by
      simpa only [L, hcoeff, QuotientGroup.out_eq'] using
        (ρ.cosetLift_single U.toSubgroup v hv q.out (z.coeff q)).symm
  · intro q hq
    by_contra hq'
    exact hq (by simp only [← hcoeff, Finsupp.notMem_support_iff.1 hq', zero_smul])

end HaarMeasureWithValues

end TauCeti
