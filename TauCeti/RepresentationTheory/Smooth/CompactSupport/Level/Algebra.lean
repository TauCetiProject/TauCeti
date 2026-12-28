/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandTrick
public import TauCeti.RepresentationTheory.Level.Algebra
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift

/-!
# Test functions of the universal level algebra

For a compact open subgroup `U`, the test function `a ⋆ 1_U` records the action of `a` on
`U`-fixed vectors in every representation, where it acts by the corresponding Hecke operator.
Membership in the universal level algebra is equivalent to left invariance of the test function,
and every bi-invariant test function has a lift. The convolution and integrated action formulas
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

/-- A group-algebra element belongs to the universal level algebra of `U` exactly when its
compactly supported test function is invariant under left translation by `U`. -/
theorem mem_universalLevelAlgebra_iff_convIndicator_mul_left {a : R[G]} :
    a ∈ U.toSubgroup.toSubmonoid.universalLevelAlgebra R ↔
      ∀ u ∈ U, ∀ x, (convIndicator R U hU a : LocallyConstant G R) (u * x) =
        (convIndicator R U hU a : LocallyConstant G R) x := by
  simpa only [convIndicator_apply, OpenSubgroup.mem_toSubgroup] using
    (Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff_mapDomain (K := U.toSubgroup) (a := a))

/-- Every compactly supported test function invariant on both sides under `U` has a lift to
the universal level algebra, without division by the size of any coset orbit. -/
theorem exists_convIndicator_eq_of_biinvariant (f : compactlySupported R G R)
    (hl : ∀ u ∈ U, ∀ x, (f : LocallyConstant G R) (u * x) = (f : LocallyConstant G R) x)
    (hr : ∀ u ∈ U, ∀ x, (f : LocallyConstant G R) (x * u) = (f : LocallyConstant G R) x) :
    ∃ a : U.toSubgroup.toSubmonoid.universalLevelAlgebra R, convIndicator R U hU a = f := by
  obtain ⟨a, ha⟩ := (mem_range_convIndicator_iff (hU := hU)).2 hr
  refine ⟨⟨a, (mem_universalLevelAlgebra_iff_convIndicator_mul_left (hU := hU)).2 ?_⟩, ha⟩
  rw [ha]
  exact hl

/-- On a `U`-fixed vector, a group-algebra element acts as the Hecke operator of its compactly
supported test function. The element need not preserve the fixed subspace. -/
theorem _root_.Representation.asAlgebraHom_apply_eq_heckeOp_convIndicator {V : Type*}
    [AddCommMonoid V] [Module R V] (ρ : Representation R G V) (a : R[G])
    {v : V} (hv : U.toSubgroup ≤ ρ.stabilizer v) :
    ρ.asAlgebraHom a v =
      ρ.heckeOp U.toSubgroup (convIndicator R U hU a : LocallyConstant G R) v := by
  let w : weightSpace (ρ.comp U.toSubgroup.subtype) 1 :=
    ⟨v, mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun _ hu ↦ mem_stabilizer.1 (hv hu)⟩
  rw [ρ.asAlgebraHom_apply_eq_heckeOperator U.toSubgroup a w]
  simp only [← convIndicator_apply (hU := hU)]
  have hfin : {q : G ⧸ U.toSubgroup |
      (convIndicator R U hU a : LocallyConstant G R) q.out ≠ 0}.Finite := by
    simpa only [convIndicator_apply, QuotientGroup.out_eq', Function.HasFiniteSupport,
      Function.support] using
      (a.coeff.mapDomain (QuotientGroup.mk : G → G ⧸ U.toSubgroup)).hasFiniteSupport
  exact ρ.heckeOperator_apply_eq_heckeOp hfin v

/-- Elements with the same test function agree on `U`-fixed vectors in any representation,
regardless of the universe of the representation. -/
theorem _root_.Representation.asAlgebraHom_apply_eq_of_convIndicator_eq {V : Type*}
    [AddCommMonoid V] [Module R V] (ρ : Representation R G V) {a b : R[G]}
    (h : convIndicator R U hU a = convIndicator R U hU b)
    {v : V} (hv : U.toSubgroup ≤ ρ.stabilizer v) : ρ.asAlgebraHom a v = ρ.asAlgebraHom b v := by
  rw [ρ.asAlgebraHom_apply_eq_heckeOp_convIndicator (hU := hU) a hv,
    ρ.asAlgebraHom_apply_eq_heckeOp_convIndicator (hU := hU) b hv, h]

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
  exact compactlySupported.ext fun x ↦ by
    simpa only [convIndicator_apply, coeff_asAlgebraHom_ofMulAction_single_one] using
      congrArg (fun z : R[G ⧸ U.toSubgroup] ↦ z.coeff (x : G ⧸ U.toSubgroup)) hcoset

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
    ((mem_universalLevelAlgebra_iff_convIndicator_mul_left (hU := hU)).1 hb)
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [add_mul, ha, ha', smul_add]
  | single g c =>
    have hsingle : convIndicator R U hU (single g c) =
        c • compactlySupportedRep R G G R g (convIndicator R U hU 1) := by
      simpa only [mul_one] using (convIndicator_single_mul (U := U) (hU := hU) g c 1)
    rw [hsingle, map_smul, LinearMap.smul_apply, convolution_compactlySupportedRep_left,
      hunit, convIndicator_single_mul, map_smul, smul_comm c]

/-- At level volume one, convolution of the test functions of `a` and `b` is the test function
of `a * b` when `b` belongs to the universal level algebra. -/
theorem convolution_convIndicator_convIndicator_of_volume_one
    (hμ : μ (U.toCompactOpens hU) = 1) (a : R[G])
    {b : R[G]} (hb : b ∈ U.toSubgroup.toSubmonoid.universalLevelAlgebra R) :
    μ.convolution (convIndicator R U hU a) (convIndicator R U hU b) =
      convIndicator R U hU (a * b) := by
  rw [μ.convolution_convIndicator_convIndicator a hb, hμ, one_smul]

end Convolution

/-- The integrated action of `a ⋆ 1_U` on a `U`-fixed vector is the group-algebra action of `a`
scaled by the volume of `U`. The equality holds even if `a` does not preserve the fixed subspace. -/
theorem integratedAction_convIndicator {V : Type*} [AddCommMonoid V] [Module R V]
    (ρ : Representation R G V) [ρ.IsSmooth]
    (a : R[G]) {v : V} (hv : U.toSubgroup ≤ ρ.stabilizer v) :
    μ.integratedAction ρ (convIndicator R U hU a) v =
      μ (U.toCompactOpens hU) • ρ.asAlgebraHom a v := by
  rw [μ.integratedAction_eq_smul_heckeOp U hU ρ _
    (fun u hu y ↦ convIndicator_apply_mul_of_mem a y hu) (fun _ hu ↦ mem_stabilizer.1 (hv hu)),
    ← ρ.asAlgebraHom_apply_eq_heckeOp_convIndicator (hU := hU) a hv]

/-- At level volume one, the integrated action of `a ⋆ 1_U` on a `U`-fixed vector equals the
group-algebra action of `a`. -/
theorem integratedAction_convIndicator_of_volume_one (hμ : μ (U.toCompactOpens hU) = 1)
    {V : Type*} [AddCommMonoid V] [Module R V] (ρ : Representation R G V) [ρ.IsSmooth]
    (a : R[G]) {v : V} (hv : U.toSubgroup ≤ ρ.stabilizer v) :
    μ.integratedAction ρ (convIndicator R U hU a) v = ρ.asAlgebraHom a v := by
  rw [μ.integratedAction_convIndicator ρ a hv, hμ, one_smul]

end HaarMeasureWithValues

end TauCeti
