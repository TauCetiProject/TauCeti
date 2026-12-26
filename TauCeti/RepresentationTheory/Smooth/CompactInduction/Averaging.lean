/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
public import TauCeti.RepresentationTheory.Smooth.Induction.Invariants

/-!
# Averaging vectors into a compact induction

Let `H` be a closed subgroup of a Hausdorff topological group `G`, let `σ` be a smooth
representation of `H` over a commutative semiring `A`, and let `μ` be an `A`-valued Haar measure
on `H`.
A compact open subset `S` of `G` and a vector `v` of `σ` give the function

`x ↦ ∫_H 1_S(h⁻¹ x) σ(h) v dμ(h)`,

which is a vector of `c-Ind_H^G σ`. This file records its dependence on `S`, on `v` and on `σ`.

## Main definitions

* `Representation.averageToCompactInduction`: the averaging map from `σ` to `c-Ind_H^G σ`, linear
  over `A`.

## Main results

* `Representation.averageToCompactInduction_apply`: the value at `x` is the integrated action on `v`
  of the indicator of the set of the `h ∈ H` with `h⁻¹ x ∈ S`.
* `Representation.averageToCompactInduction_apply_of_forall_apply_eq`: the value at `x` is a volume
  times `v` if the relevant elements of `H` fix `v`.
* `Representation.compactInduction_apply_averageToCompactInduction`: the action of `G`.
* `Representation.averageToCompactInduction_smul`: if `H` has a compact open subgroup of invertible
  pro-order and `χ` is the character of right translation of `H`, then
  `avg(h S, v) = χ(h)⁻¹ • avg(S, σ(h⁻¹) v)`.
* `Representation.averageToCompactInduction_eq_sum`: additivity in `S`.
* `Representation.averageToCompactInduction_smul_toCompactOpens_eq_sum`: the average over `g K` as
  the sum of the averages over `g K' r⁻¹`, for representatives `r` of `K / K'`.
* `Representation.averageToCompactInduction_mem_invariants` and
  `Representation.invariantsCompactInductionEquiv_averageToCompactInduction`: for a representation
  over a commutative ring, the average over `g K` is fixed by `K`, and the average over `c q K` of a
  vector fixed by `H ∩ c q K (c q)⁻¹` has its only nonzero double coset coordinate at `q`.
* `Representation.compactInductionMap_averageToCompactInduction`: naturality in `σ`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §3.4.
-/

public section

open Set TauCeti TauCeti.HaarMeasureWithValues TopologicalSpace MulOpposite
open LocallyConstant (compactlySupported compactOpenIndicator)
open scoped Pointwise

namespace Representation

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommMonoid V] [Module A V] {H : Subgroup G}
  (σ : Representation A H V) [IsSmooth σ]

variable (hH : IsClosed (H : Set G)) (μ : HaarMeasureWithValues A H)

/-- The test function `1_T` of the set `T` of the `h ∈ H` with `h⁻¹ x ∈ S`. -/
private noncomputable def testFunction (S : CompactOpens G) (x : G) : compactlySupported A H A :=
  ⟨compactOpenIndicator (CompactOpens.subgroupInvTransporter hH S x) 1,
    LocallyConstant.compactOpenIndicator_mem_compactlySupported _ 1⟩

open Classical in
/-- The value of `1_T` at `h` is `1` if `h⁻¹ x ∈ S` and `0` otherwise. -/
private theorem testFunction_val_apply (S : CompactOpens G) (x : G) (h : H) :
    (testFunction (A := A) hH S x).val h = if (h : G)⁻¹ * x ∈ S then 1 else 0 := by
  by_cases hh : (h : G)⁻¹ * x ∈ S
  · rw [ite_eq_left hh]
    exact LocallyConstant.compactOpenIndicator_of_mem
      ((CompactOpens.mem_subgroupInvTransporter hH).2 hh) 1
  · rw [ite_eq_right hh]
    exact LocallyConstant.compactOpenIndicator_of_notMem
      (mt (CompactOpens.mem_subgroupInvTransporter hH).1 hh) 1

open Classical in
private theorem orbitIntegrand_testFunction_apply (S : CompactOpens G) (x : G) (v : V) (h : H) :
    (σ.orbitIntegrand (testFunction (A := A) hH S x) v : LocallyConstant H V) h =
      if (h : G)⁻¹ * x ∈ S then σ h v else 0 := by
  rw [orbitIntegrand_apply, testFunction_val_apply, ite_smul, one_smul, zero_smul]

/-- The integrated action of `1_T` on `v`, where `T` is the set of the `h ∈ H` with `h⁻¹ x ∈ S`. -/
private noncomputable def averageFun (S : CompactOpens G) (v : V) (x : G) : V :=
  μ.integratedAction σ (testFunction hH S x) v

private theorem averageFun_mul_left (S : CompactOpens G) (v : V) (h : H) (x : G) :
    averageFun σ hH μ S v (h * x) = σ h (averageFun σ hH μ S v x) := by
  have hf : testFunction (A := A) hH S (h * x) =
      compactlySupportedRep A H H A h (testFunction hH S x) := by
    rw [testFunction, testFunction, compactlySupportedRep_apply_compactOpenIndicator]
    simp only [CompactOpens.subgroupInvTransporter_mul_left]
  rw [averageFun, averageFun, hf, integratedAction_compactlySupportedRep]

private theorem averageFun_mul_right (S : CompactOpens G) (v : V) (x y : G) :
    averageFun σ hH μ S v (x * y) = averageFun σ hH μ (op y⁻¹ • S) v x := by
  simp only [averageFun, testFunction, CompactOpens.subgroupInvTransporter_mul_right]

private theorem averageFun_of_forall_notMem {S : CompactOpens G} {x : G}
    (hx : ∀ h : H, (h : G)⁻¹ * x ∉ S) (v : V) : averageFun σ hH μ S v x = 0 := by
  classical
  have : testFunction (A := A) hH S x = 0 :=
    LocallyConstant.compactlySupported.ext fun h ↦ by
      rw [testFunction_val_apply, ite_eq_right (hx h), ZeroMemClass.coe_zero,
        FunLike.coe_zero, Pi.zero_apply]
  rw [averageFun, this, map_zero, LinearMap.zero_apply]

/-- The average, as a function in the coinduction of `σ`. -/
private noncomputable def averageCoind (S : CompactOpens G) (v : V) : σ.coindV H.subtype :=
  ⟨averageFun σ hH μ S v, fun h x ↦ averageFun_mul_left σ hH μ S v h x⟩

private theorem averageCoind_mem_smoothVectors (S : CompactOpens G) (v : V) :
    averageCoind σ hH μ S v ∈ (σ.coind H.subtype).smoothVectors := by
  obtain ⟨W, -, hW⟩ := CompactOpens.exists_openSubgroup_le_forall_mul_mem S ⊤
  refine mem_smoothVectors_iff_exists_openSubgroup.2 ⟨W, ?_⟩
  rw [stabilizer_coind_eq]
  refine fun w hw ↦ mem_rightTranslationStabilizer.2 fun x ↦ ?_
  refine (averageFun_mul_right σ hH μ S v x w).trans ?_
  congr 1
  refine CompactOpens.ext (Set.ext fun y ↦ ?_)
  simp only [SetLike.mem_coe, CompactOpens.mem_smul_iff_inv_smul_mem, ← op_inv, inv_inv,
    op_smul_eq_mul]
  exact ⟨fun hy ↦ by simpa using hW _ hy _ (inv_mem hw), fun hy ↦ hW _ hy _ hw⟩

private theorem isCompact_coindSupport_averageCoind (S : CompactOpens G) (v : V) :
    IsCompact (σ.coindSupport (averageCoind σ hH μ S v)) := by
  refine (S.isCompact.image (f := fun s : G ↦ ((s⁻¹ : G) : G ⧸ H))
    (QuotientGroup.continuous_mk.comp continuous_inv)).of_isClosed_subset
    (isClosed_coindSupport_of_mem_smoothVectors
      (averageCoind_mem_smoothVectors σ hH μ S v)) ?_
  rw [coindSupport_def]
  rintro _ ⟨x, hx, rfl⟩
  by_contra hn
  refine hx (averageFun_of_forall_notMem σ hH μ (fun h hh ↦ hn ⟨_, hh, ?_⟩) v)
  exact QuotientGroup.eq.2 (by simp)

/-- **Averaging into the compact induction.** The linear map that sends `v` to the function
`x ↦ ∫_H 1_S(h⁻¹ x) σ(h) v dμ(h)`, a vector of `c-Ind_H^G σ`; see
`Representation.averageToCompactInduction_apply` for the integral. -/
noncomputable def averageToCompactInduction (S : CompactOpens G) :
    V →ₗ[A] σ.compactInduction.toSubmodule where
  toFun v :=
    ⟨averageCoind σ hH μ S v, mem_compactInduction_iff.2
      ⟨averageCoind_mem_smoothVectors σ hH μ S v, isCompact_coindSupport_averageCoind σ hH μ S v⟩⟩
  map_add' v w := Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, averageCoind, averageFun, map_add]
  map_smul' a v := Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, averageCoind, averageFun,
      map_smul]

private theorem averageToCompactInduction_val (S : CompactOpens G) (v : V) (x : G) :
    (averageToCompactInduction σ hH μ S v).val.val x = averageFun σ hH μ S v x :=
  rfl

/-- The value of the average at `x` is the integrated action on `v` of the indicator of the set of
the `h ∈ H` with `h⁻¹ x ∈ S`. -/
@[simp]
theorem averageToCompactInduction_apply (S : CompactOpens G) (v : V) (x : G) :
    (averageToCompactInduction σ hH μ S v).val.val x =
      μ.integratedAction σ
        ⟨compactOpenIndicator (CompactOpens.subgroupInvTransporter hH S x) 1,
          LocallyConstant.compactOpenIndicator_mem_compactlySupported _ 1⟩ v :=
  (rfl)

/-- The average over `S` vanishes at `x` if `x ∉ H S`. -/
theorem averageToCompactInduction_apply_of_forall_notMem {S : CompactOpens G} {x : G}
    (hx : ∀ h : H, (h : G)⁻¹ * x ∉ S) (v : V) :
    (averageToCompactInduction σ hH μ S v).val.val x = 0 :=
  averageFun_of_forall_notMem σ hH μ hx v

/-- If the set `T` of the `h ∈ H` with `h⁻¹ x ∈ S` fixes `v`, then the average of `v` over `S` has
the value `μ(T) v` at `x`. -/
theorem averageToCompactInduction_apply_of_forall_apply_eq {S : CompactOpens G} {x : G} {v : V}
    {T : CompactOpens H} (hT : ∀ h : H, h ∈ T ↔ (h : G)⁻¹ * x ∈ S) (hv : ∀ h ∈ T, σ h v = v) :
    (averageToCompactInduction σ hH μ S v).val.val x = μ T • v := by
  have h : CompactOpens.subgroupInvTransporter hH S x = T :=
    CompactOpens.ext <| Set.ext fun y ↦
      (CompactOpens.mem_subgroupInvTransporter hH).trans (hT y).symm
  simp only [averageToCompactInduction_val, averageFun, testFunction, h]
  rw [integratedAction_compactOpenIndicator μ σ T 1 hv, one_smul]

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
  have key : testFunction (A := A) hH S x = ∑ i, testFunction hH (T i) x := by
    refine LocallyConstant.compactlySupported.ext fun h ↦ ?_
    have hsum' : (∑ i, testFunction (A := A) hH (T i) x : compactlySupported A H A).val h =
        ∑ i, (testFunction (A := A) hH (T i) x).val h := by
      simp only [Submodule.coe_sum]
      exact map_sum (FunLike.evalLinearMap A (LocallyConstant H A) h) _ _
    refine Eq.trans ?_ hsum'.symm
    simp only [testFunction_val_apply]
    by_cases hx : (h : G)⁻¹ * x ∈ S
    · obtain ⟨i, hi, hu⟩ := hS _ hx
      rw [ite_eq_left hx, Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right fun hj' ↦ hj (hu j hj'))
        (by simp), ite_eq_left hi]
    · rw [ite_eq_right hx, Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hi ↦ hx (hT i _ hi)]
  rw [key, map_sum, LinearMap.sum_apply]

/-- Let `H` have a compact open subgroup of invertible pro-order, and let `χ` be the character of
right translation of `H`. For `h ∈ H`, the average of `v` over `h S` is `χ(h)⁻¹` times the average
of `σ(h⁻¹) v` over `S`. -/
theorem averageToCompactInduction_smul {U₁ : OpenSubgroup H} (hU₁ : IsCompact (U₁ : Set H))
    (h₁ : HasUnitProOrder A U₁) (S : CompactOpens G) (v : V) (h : H) :
    averageToCompactInduction σ hH μ ((h : G) • S) v =
      ((rightTranslationCharacter A hU₁ h₁ h)⁻¹ : Aˣ) •
        averageToCompactInduction σ hH μ S (σ h⁻¹ v) := by
  classical
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
  rw [Units.smul_def, Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply,
    averageToCompactInduction_val, averageToCompactInduction_val, ← Units.smul_def]
  have key : σ.orbitIntegrand (testFunction (A := A) hH ((h : G) • S) x) v =
      compactlySupportedRep A Hᵐᵒᵖ H V (op h⁻¹)
        (σ.orbitIntegrand (testFunction hH S x) (σ h⁻¹ v)) := by
    refine LocallyConstant.compactlySupported.ext fun y ↦ ?_
    rw [compactlySupportedRep_apply_coe, orbitIntegrand_testFunction_apply,
      orbitIntegrand_testFunction_apply, ← op_inv, inv_inv, op_smul_eq_mul]
    have e : ((y * h : H) : G)⁻¹ * x = (h : G)⁻¹ • ((y : G)⁻¹ * x) := by simp [mul_assoc]
    rw [e, ← CompactOpens.mem_smul_iff_inv_smul_mem]
    split_ifs
    · rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_right]
    · rfl
  rw [averageFun, averageFun, integratedAction_apply, integratedAction_apply, key,
    ← integral_rightTranslation, rightTranslation_apply_eq_smul hU₁ h₁,
      toCompactOpensAddContent_smul,
    CompactOpensAddContent.integral_smul_measure, map_inv, Units.smul_def]

/-- For `K' ≤ K`, the average over `g K` is the sum of the averages over the sets `g K' r⁻¹`, where
`r` runs through representatives of the left cosets `K / K'`. -/
theorem averageToCompactInduction_smul_toCompactOpens_eq_sum {K K' : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (hK' : IsCompact (K' : Set G)) (hKK' : K' ≤ K) (g : G) (v : V)
    [Fintype (K ⧸ (K' : Subgroup G).subgroupOf K)] :
    averageToCompactInduction σ hH μ (g • K.toCompactOpens hK) v =
      ∑ i : K ⧸ (K' : Subgroup G).subgroupOf K,
        averageToCompactInduction σ hH μ
          (op ((i.out : K) : G)⁻¹ • g • K'.toCompactOpens hK') v := by
  have hS (x : G) : x ∈ g • K.toCompactOpens hK ↔ g⁻¹ * x ∈ K := by
    simp only [CompactOpens.mem_smul_iff_inv_smul_mem, smul_eq_mul,
      OpenSubgroup.mem_toCompactOpens]
  have hT (i : K ⧸ (K' : Subgroup G).subgroupOf K) (x : G) :
      x ∈ op ((i.out : K) : G)⁻¹ • g • K'.toCompactOpens hK' ↔
        g⁻¹ * x * ((i.out : K) : G) ∈ K' := by
    simp only [CompactOpens.mem_smul_iff_inv_smul_mem, ← op_inv, inv_inv, op_smul_eq_mul,
      smul_eq_mul, OpenSubgroup.mem_toCompactOpens, mul_assoc]
  refine averageToCompactInduction_eq_sum σ hH _ (fun i x hx ↦ (hS x).2 ?_) (fun x hx ↦ ?_) v
  · simpa using mul_mem (hKK' ((hT i x).1 hx)) (inv_mem (i.out : K).property)
  · let z : K := ⟨g⁻¹ * x, (hS x).1 hx⟩
    have hz (i : K ⧸ (K' : Subgroup G).subgroupOf K) :
        x ∈ op ((i.out : K) : G)⁻¹ • g • K'.toCompactOpens hK' ↔
          ((z⁻¹ : K) : K ⧸ (K' : Subgroup G).subgroupOf K) = i := by
      conv_rhs => rw [← QuotientGroup.out_eq' i]
      rw [hT, QuotientGroup.eq, inv_inv, Subgroup.mem_subgroupOf]
      simp [z]
    exact ⟨_, (hz _).2 rfl, fun j hj ↦ ((hz j).1 hj).symm⟩

/-- **Naturality in `σ`.** The map on compact inductions given by an intertwining map `t` carries
the average of `v` to the average of `t v`. -/
theorem compactInductionMap_averageToCompactInduction {W : Type*} [AddCommMonoid W] [Module A W]
    {τ : Representation A H W} [IsSmooth τ] (t : σ.IntertwiningMap τ) (S : CompactOpens G) (v : V) :
    compactInductionMap t (averageToCompactInduction σ hH μ S v) =
      averageToCompactInduction τ hH μ S (t v) := by
  classical
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
  rw [compactInductionMap_apply_apply, averageToCompactInduction_val,
    averageToCompactInduction_val, averageFun, averageFun, map_integratedAction]

section Coordinates

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module A V] {H : Subgroup G}
  (σ : Representation A H V) [IsSmooth σ] (hH : IsClosed (H : Set G))
  (μ : HaarMeasureWithValues A H) {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
  {c : DoubleCoset.Quotient (H : Set G) (K : Subgroup G) → G}
  (hc : ∀ q, DoubleCoset.mk H (K : Subgroup G) (c q) = q)

/-- The average over `g K` is fixed by the compact open subgroup `K`. -/
theorem averageToCompactInduction_mem_invariants {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (g : G) (v : V) :
    averageToCompactInduction σ hH μ (g • K.toCompactOpens hK) v ∈
      invariants (V := σ.compactInduction.toSubmodule)
        (σ.compactInduction.toRepresentation.comp K.toSubgroup.subtype) :=
  mem_invariants_comp_subtype_iff.2 fun k hk ↦ mem_stabilizer.2 <| by
    rw [compactInduction_apply_averageToCompactInduction, smul_comm (op k⁻¹) g,
      OpenSubgroup.op_smul_toCompactOpens hK (inv_mem hk)]

open Classical in
/-- In the double coset coordinates, the average over `c q K` of a vector `w` fixed by
`H ∩ c q K (c q)⁻¹` is `μ(H ∩ c q K (c q)⁻¹) w` at `q` and vanishes elsewhere. -/
theorem invariantsCompactInductionEquiv_averageToCompactInduction
    (q : DoubleCoset.Quotient (H : Set G) (K : Subgroup G))
    (w : invariants (σ.comp ((mackeySubgroup (c q) (K : Subgroup G) H).subgroupOf H).subtype)) :
    σ.invariantsCompactInductionEquiv K K.isOpen hK hc
        ⟨_, averageToCompactInduction_mem_invariants σ hH μ hK (c q) (w : V)⟩ =
      DFinsupp.single q
        (μ (CompactOpens.subgroupInvTransporter hH (c q • K.toCompactOpens hK) (c q)) • w) := by
  refine DFinsupp.ext fun q' ↦ Subtype.ext ?_
  rw [coe_invariantsCompactInductionEquiv_apply]
  by_cases hq : q = q'
  · subst hq
    rw [DFinsupp.single_eq_same, averageToCompactInduction_apply_of_forall_apply_eq σ hH _
      (fun _ ↦ CompactOpens.mem_subgroupInvTransporter hH) fun h hh ↦ ?_]
    · exact (Submodule.coe_smul _ _).symm
    · exact mem_stabilizer.1 <| mem_invariants_comp_subtype_iff.1 w.property <|
        Subgroup.mem_subgroupOf.2 <| mem_mackeySubgroup_iff.2
          ⟨h.property, (CompactOpens.mem_subgroupInvTransporter_smul_toCompactOpens hH hK).1 hh⟩
  · rw [DFinsupp.single_eq_of_ne (Ne.symm hq),
      averageToCompactInduction_apply_of_forall_notMem]
    · exact (ZeroMemClass.coe_zero _).symm
    · intro h hh
      rw [CompactOpens.mem_smul_iff_inv_smul_mem, OpenSubgroup.mem_toCompactOpens] at hh
      refine hq ?_
      rw [← hc q, ← hc q', DoubleCoset.eq]
      exact ⟨h, h.property, _, hh, by simp [mul_assoc]⟩

end Coordinates

end Representation
