/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
import Mathlib.Topology.Separation.Connected

/-!
# Averaging vectors into a compact induction

Let `H` be a closed subgroup of a totally disconnected topological group `G`, let `σ` be a smooth
representation of `H` over a commutative ring `A`, and let `μ` be an `A`-valued Haar measure on `H`.
A compact open subset `S` of `G` and a vector `v` of `σ` give the function

`x ↦ ∫_H 1_S(h⁻¹ x) σ(h) v dμ(h)`,

which is a vector of `c-Ind_H^G σ`. This file records its dependence on `S`, on `v` and on `σ`.

## Main definitions

* `Representation.averageToCompactInduction`: the averaging map from `σ` to `c-Ind_H^G σ`, linear
  over `A`.

## Main results

* `Representation.averageToCompactInduction_apply`: the value at `x` as an integral over `H`.
* `Representation.averageToCompactInduction_apply_of_forall_apply_eq`: the value at `x` is a volume
  times `v` if the relevant elements of `H` fix `v`.
* `Representation.compactInduction_apply_averageToCompactInduction`: the action of `G`.
* `Representation.averageToCompactInduction_smul`: translating `S` by `h ∈ H` gives the character of
  right translation of `H`.
* `Representation.averageToCompactInduction_eq_sum`: additivity in `S`.
* `Representation.compactInductionMap_averageToCompactInduction`: naturality in `σ`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §3.4.
-/

public section

open Set TauCeti TauCeti.HaarMeasureWithValues TopologicalSpace MulOpposite
open LocallyConstant (compactlySupported)
open scoped Pointwise

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TotallyDisconnectedSpace G] [AddCommGroup V] [Module A V] {H : Subgroup G}
  (σ : Representation A H V) [IsSmooth σ]

variable (hH : IsClosed (H : Set G)) (μ : HaarMeasureWithValues A H)

/-- The compact open set of the `h ∈ H` with `h⁻¹ x ∈ S`. -/
private def transporter (S : CompactOpens G) (x : G) : CompactOpens H where
  carrier := {h | (h : G)⁻¹ * x ∈ S}
  isCompact' := by
    convert hH.isClosedEmbedding_subtypeVal.isCompact_preimage
      (S.isCompact.image (f := fun s ↦ x * s⁻¹) (by fun_prop)) using 1
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
    refine ⟨fun hs ↦ ⟨_, hs, by group⟩, ?_⟩
    rintro ⟨s, hs, e⟩
    rw [← e]
    simpa using hs
  isOpen' := S.isOpen.preimage (by fun_prop)

private theorem isClopen_transporter (S : CompactOpens G) (x : G) :
    IsClopen (transporter hH S x : Set H) :=
  ⟨(transporter hH S x).isCompact.isClosed, (transporter hH S x).isOpen⟩

open Classical in
/-- The test function `h ↦ 1_S(h⁻¹ x) σ(h) v` on `H`, linear in `v`. -/
private noncomputable def testFunction (S : CompactOpens G) (x : G) :
    V →ₗ[A] compactlySupported A H V where
  toFun v := ⟨(σ.orbitLocallyConstant v).indicator (isClopen_transporter hH S x),
    LocallyConstant.indicator_mem_compactlySupported _ _ (transporter hH S x).isCompact⟩
  map_add' v w := LocallyConstant.compactlySupported.ext fun h ↦ by
    by_cases hh : h ∈ (transporter hH S x : Set H) <;>
      simp [hh]
  map_smul' a v := LocallyConstant.compactlySupported.ext fun h ↦ by
    by_cases hh : h ∈ (transporter hH S x : Set H) <;>
      simp [hh]

open Classical in
private theorem testFunction_apply (S : CompactOpens G) (x : G) (v : V) (h : H) :
    (testFunction σ hH S x v : LocallyConstant H V) h =
      if (h : G)⁻¹ * x ∈ S then σ h v else 0 :=
  (LocallyConstant.indicator_apply_eq_if _ _ (isClopen_transporter hH S x)).trans <| by
    rw [orbitLocallyConstant_apply]
    rfl

/-- The integral `∫_H 1_S(h⁻¹ x) σ(h) v dμ(h)`. -/
private noncomputable def averageFun (S : CompactOpens G) (v : V) (x : G) : V :=
  μ.integral (testFunction σ hH S x v)

private theorem averageFun_mul_left (S : CompactOpens G) (v : V) (h : H) (x : G) :
    averageFun σ hH μ S v (h * x) = σ h (averageFun σ hH μ S v x) := by
  classical
  rw [averageFun, averageFun, ← μ.integral_comp_comm,
    ← μ.integral_compactlySupportedRep h (LocallyConstant.compactlySupported.map (σ h) _)]
  congr 1
  refine LocallyConstant.compactlySupported.ext fun y ↦ ?_
  have e : ((h⁻¹ * y : H) : G)⁻¹ * x = (y : G)⁻¹ * (h * x) := by simp [mul_assoc]
  rw [compactlySupportedRep_apply_coe, LocallyConstant.compactlySupported.map_apply,
    testFunction_apply, testFunction_apply, smul_eq_mul, e]
  split_ifs
  · rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  · rw [map_zero]

private theorem averageFun_mul_right (S : CompactOpens G) (v : V) (x y : G) :
    averageFun σ hH μ S v (x * y) = averageFun σ hH μ (op y⁻¹ • S) v x := by
  classical
  rw [averageFun, averageFun]
  congr 1
  refine LocallyConstant.compactlySupported.ext fun h ↦ ?_
  rw [testFunction_apply, testFunction_apply]
  simp only [CompactOpens.mem_smul_iff_inv_smul_mem, ← op_inv, inv_inv, op_smul_eq_mul, mul_assoc]

private theorem averageFun_of_forall_notMem {S : CompactOpens G} {x : G}
    (hx : ∀ h : H, (h : G)⁻¹ * x ∉ S) (v : V) : averageFun σ hH μ S v x = 0 := by
  classical
  have : testFunction σ hH S x v = 0 :=
    LocallyConstant.compactlySupported.ext fun h ↦ by
      rw [testFunction_apply, ite_eq_right (hx h)]
      rfl
  rw [averageFun, this, map_zero]

private theorem averageFun_of_forall_apply_eq {S : CompactOpens G} {x : G} {v : V}
    {T : CompactOpens H} (hT : ∀ h : H, h ∈ T ↔ (h : G)⁻¹ * x ∈ S) (hv : ∀ h ∈ T, σ h v = v) :
    averageFun σ hH μ S v x = μ T • v := by
  classical
  rw [← μ.integral_compactOpenIndicator, averageFun]
  congr 1
  refine LocallyConstant.compactlySupported.ext fun h ↦ ?_
  rw [testFunction_apply]
  split_ifs with hh
  · rw [hv h ((hT h).2 hh)]
    exact (LocallyConstant.compactOpenIndicator_of_mem ((hT h).2 hh) v).symm
  · exact (LocallyConstant.compactOpenIndicator_of_notMem (mt (hT h).1 hh) v).symm

/-- **Averaging into the compact induction.** The linear map that sends `v` to the function
`x ↦ ∫_H 1_S(h⁻¹ x) σ(h) v dμ(h)`, a vector of `c-Ind_H^G σ`; see
`Representation.averageToCompactInduction_apply` for the integral. -/
noncomputable def averageToCompactInduction (S : CompactOpens G) :
    V →ₗ[A] σ.compactInduction.toSubmodule where
  toFun v :=
    let f : σ.coindV H.subtype :=
      ⟨averageFun σ hH μ S v, fun h x ↦ averageFun_mul_left σ hH μ S v h x⟩
    have hf : f ∈ (σ.coind H.subtype).smoothVectors := by
      obtain ⟨W, -, hW⟩ := CompactOpens.exists_openSubgroup_le_forall_mul_mem S ⊤
      refine mem_smoothVectors_iff_exists_openSubgroup.2 ⟨W, fun w hw ↦ mem_stabilizer.2 <|
        Subtype.ext <| funext fun x ↦ ?_⟩
      rw [coe_coind_apply]
      refine (averageFun_mul_right σ hH μ S v x w).trans ?_
      congr 1
      refine CompactOpens.ext (Set.ext fun y ↦ ?_)
      simp only [SetLike.mem_coe, CompactOpens.mem_smul_iff_inv_smul_mem, ← op_inv, inv_inv,
        op_smul_eq_mul]
      exact ⟨fun hy ↦ by simpa using hW _ hy _ (inv_mem hw), fun hy ↦ hW _ hy _ hw⟩
    ⟨f, mem_compactInduction_iff.2 ⟨hf, by
      refine (S.isCompact.image (f := fun s : G ↦ ((s⁻¹ : G) : G ⧸ H))
        (QuotientGroup.continuous_mk.comp continuous_inv)).of_isClosed_subset
        (isClosed_coindSupport_of_mem_smoothVectors hf) ?_
      rw [coindSupport_def]
      rintro _ ⟨x, hx, rfl⟩
      by_contra hn
      refine hx (averageFun_of_forall_notMem σ hH μ (fun h hh ↦ hn ⟨_, hh, ?_⟩) v)
      exact QuotientGroup.eq.2 (by simp)⟩⟩
  map_add' v w := Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    -- `averageFun` is the underlying function
    change averageFun σ hH μ S (v + w) x = averageFun σ hH μ S v x + averageFun σ hH μ S w x
    simp only [averageFun, map_add]
  map_smul' a v := Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    -- `averageFun` is the underlying function
    change averageFun σ hH μ S (a • v) x = a • averageFun σ hH μ S v x
    simp only [averageFun, map_smul]

private theorem averageToCompactInduction_val (S : CompactOpens G) (v : V) (x : G) :
    (averageToCompactInduction σ hH μ S v).val.val x = averageFun σ hH μ S v x :=
  rfl

/-- The value of the average at `x` is the integral over `H` of the test function
`h ↦ 1_S(h⁻¹ x) σ(h) v`. -/
theorem averageToCompactInduction_apply {S : CompactOpens G} {v : V} {x : G}
    {f : compactlySupported A H V}
    (hf : ∀ h : H, f.val h = (S : Set G).indicator (fun _ ↦ σ h v) ((h : G)⁻¹ * x)) :
    (averageToCompactInduction σ hH μ S v).val.val x = μ.integral f := by
  classical
  refine congrArg μ.integral (LocallyConstant.compactlySupported.ext fun h ↦ ?_)
  rw [testFunction_apply, hf, Set.indicator_apply]
  rfl

/-- The average over `S` vanishes at `x` if `x ∉ H S`. -/
theorem averageToCompactInduction_apply_of_forall_notMem {S : CompactOpens G} {x : G}
    (hx : ∀ h : H, (h : G)⁻¹ * x ∉ S) (v : V) :
    (averageToCompactInduction σ hH μ S v).val.val x = 0 :=
  averageFun_of_forall_notMem σ hH μ hx v

/-- If the set `T` of the `h ∈ H` with `h⁻¹ x ∈ S` fixes `v`, then the average of `v` over `S` has
the value `μ(T) v` at `x`. -/
theorem averageToCompactInduction_apply_of_forall_apply_eq {S : CompactOpens G} {x : G} {v : V}
    {T : CompactOpens H} (hT : ∀ h : H, h ∈ T ↔ (h : G)⁻¹ * x ∈ S) (hv : ∀ h ∈ T, σ h v = v) :
    (averageToCompactInduction σ hH μ S v).val.val x = μ T • v :=
  averageFun_of_forall_apply_eq σ hH μ hT hv

/-- Right translation by `y` moves the average over `S` to the average over `S y⁻¹`. -/
theorem compactInduction_apply_averageToCompactInduction (S : CompactOpens G) (v : V) (y : G) :
    σ.compactInduction.toRepresentation y (averageToCompactInduction σ hH μ S v) =
      averageToCompactInduction σ hH μ (op y⁻¹ • S) v :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    rw [compactInduction_apply_apply, averageToCompactInduction_val,
      averageToCompactInduction_val, averageFun_mul_right]

/-- The average over a finite disjoint union is the sum of the averages. -/
theorem averageToCompactInduction_eq_sum {ι : Type*} [Fintype ι] {S : CompactOpens G}
    {T : ι → CompactOpens G} (hT : ∀ i, ∀ x ∈ T i, x ∈ S)
    (hS : ∀ x ∈ S, ∃! i, x ∈ T i) (v : V) :
    averageToCompactInduction σ hH μ S v = ∑ i, averageToCompactInduction σ hH μ (T i) v := by
  classical
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
  have hsum : (∑ i, averageToCompactInduction σ hH μ (T i) v).val.val x =
      ∑ i, (averageToCompactInduction σ hH μ (T i) v).val.val x := by
    simp only [Submodule.coe_sum, Finset.sum_apply]
  rw [hsum]
  simp only [averageToCompactInduction_val, averageFun]
  rw [← map_sum]
  congr 1
  refine LocallyConstant.compactlySupported.ext fun h ↦ ?_
  have hsum' : (∑ i, testFunction σ hH (T i) x v : compactlySupported A H V).val h =
      ∑ i, (testFunction σ hH (T i) x v).val h := by
    simp only [Submodule.coe_sum]
    exact map_sum (FunLike.evalLinearMap A (LocallyConstant H V) h) _ _
  refine Eq.trans ?_ hsum'.symm
  simp only [testFunction_apply]
  by_cases hx : (h : G)⁻¹ * x ∈ S
  · obtain ⟨i, hi, hu⟩ := hS _ hx
    rw [ite_eq_left hx, Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right fun hj' ↦ hj (hu j hj'))
      (by simp), ite_eq_left hi]
  · rw [ite_eq_right hx, Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hi ↦ hx (hT i _ hi)]

/-- Translating the set on the left by `h ∈ H` scales the average by the character of right
translation of `H`. -/
theorem averageToCompactInduction_smul {U₁ : OpenSubgroup H} (hU₁ : IsCompact (U₁ : Set H))
    (h₁ : HasUnitProOrder A U₁) (S : CompactOpens G) (v : V) (h : H) :
    averageToCompactInduction σ hH μ ((h : G) • S) v =
      ((rightTranslationCharacter A hU₁ h₁ h)⁻¹ : Aˣ) •
        averageToCompactInduction σ hH μ S (σ h⁻¹ v) := by
  classical
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
  -- `averageFun` is the underlying function
  change averageFun σ hH μ ((h : G) • S) v x =
    ((rightTranslationCharacter A hU₁ h₁ h)⁻¹ : Aˣ) • averageFun σ hH μ S (σ h⁻¹ v) x
  have key : testFunction σ hH ((h : G) • S) x v =
      compactlySupportedRep A Hᵐᵒᵖ H V (op h⁻¹) (testFunction σ hH S x (σ h⁻¹ v)) := by
    refine LocallyConstant.compactlySupported.ext fun y ↦ ?_
    rw [compactlySupportedRep_apply_coe, testFunction_apply]
    -- the action on a function is the translation of its argument
    change _ = (testFunction σ hH S x (σ h⁻¹ v) : LocallyConstant H V) ((op h⁻¹)⁻¹ • y)
    rw [testFunction_apply, ← op_inv, inv_inv, op_smul_eq_mul]
    have e : ((y * h : H) : G)⁻¹ * x = (h : G)⁻¹ • ((y : G)⁻¹ * x) := by simp [mul_assoc]
    rw [e, ← CompactOpens.mem_smul_iff_inv_smul_mem]
    split_ifs
    · rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_right]
    · rfl
  rw [averageFun, averageFun, key, ← integral_rightTranslation,
    rightTranslation_apply_eq_smul hU₁ h₁, toCompactOpensAddContent_smul,
    CompactOpensAddContent.integral_smul_measure, map_inv, Units.smul_def]

/-- **Naturality in `σ`.** The map on compact inductions given by an intertwining map `t` carries
the average of `v` to the average of `t v`. -/
theorem compactInductionMap_averageToCompactInduction {W : Type*} [AddCommGroup W] [Module A W]
    {τ : Representation A H W} [IsSmooth τ] (t : σ.IntertwiningMap τ) (S : CompactOpens G) (v : V) :
    compactInductionMap t (averageToCompactInduction σ hH μ S v) =
      averageToCompactInduction τ hH μ S (t v) := by
  classical
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
  rw [compactInductionMap_apply_apply, averageToCompactInduction_val,
    averageToCompactInduction_val, averageFun, averageFun]
  refine (CompactOpensAddContent.integral_comp_comm _ t.toLinearMap _).symm.trans ?_
  congr 1
  refine LocallyConstant.compactlySupported.ext fun h ↦ ?_
  rw [LocallyConstant.compactlySupported.map_apply, testFunction_apply, testFunction_apply]
  split_ifs
  · exact t.isIntertwining _ _ _ _
  · exact map_zero t

end Representation
