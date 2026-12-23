/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.ConjInvariants
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DiscreteTransgression
public import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.GroupTheory.QuotientGroup.ThirdIso
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Pullback

/-!
# The transgression commutes with corestriction and the norm

Let `N` be a normal subgroup of a topological group `G`, let `U` be an open subgroup of finite
index with `N ≤ U`, and let `M` be a topological `G`-module. Write `H = G ⧸ N` and let
`H' = U.map (mk' N)` be the image of `U` in `H`. The subgroup `U` need not be normal. This file
proves

```text
cor ∘ tg_{H'} = tg_H ∘ N_{H/H'} : H¹(N, M)^{H'} → H²(H, M ^ N),
```

where the norm `N_{H/H'}` (`TauCeti.ContCohomology.h1ConjInvariantsNorm`) sends an `H'`-invariant
class to the sum of its translates by representatives of `H ⧸ H' = G ⧸ U`. It relates the
transgression of a finite Galois extension to the transgression over an intermediate field.

The transgression `tg_{H'}` is the transgression of the group `U` and its normal subgroup
`N.subgroupOf U`. Two identifications connect it with `N` and `H'`:

* `h1SubgroupOfEquiv : H¹(N.subgroupOf U, M) ≃+ H¹(N, M)`, which respects conjugation by `U`;
* `h2QuotientSubgroupOfEquiv : H²(U ⧸ N.subgroupOf U, M ^ (N.subgroupOf U)) ≃+ H²(H', M ^ N)`, for
  a topological isomorphism `U ⧸ N.subgroupOf U ≃ₜ* H'` that is the identity on representatives.

## The proof

Let `f : U → M` be a transgression lift of a cocycle `c`, with `f 1 = 0`. Its degree-one
corestriction cochain `F : G → M` has `d¹ F = cor² (d¹ f)`
(`TauCeti.ContCohomology.cochainsCor2_d1`). The transversal words of an element of `N` are
conjugates of this element, so `d¹ F` vanishes on `G × N` and on `N × G`, and `F` is a transgression
lift of its restriction to `N`. This restriction is the sum of the conjugates of `c`, that is, the
norm of `c`. For compatible transversals, the coboundary of `F` descends to the corestriction of the
descended coboundary of `f`.

## Main statements

* `TauCeti.ContCohomology.isTransgressionLift_cochainsCor1`: the corestriction cochain of a
  normalised transgression lift is a transgression lift.
* `TauCeti.ContCohomology.explicitCor2_transgressionOfLifts`: the identity for every topological
  group in which transgression lifts exist.
* `TauCeti.ContCohomology.explicitCor2_transgression`: the identity for a closed normal subgroup of
  a profinite group and a discrete module.
* `TauCeti.ContCohomology.explicitCor2_discreteTransgression`: the identity for a discrete group.

## References

* A. Merkurjev and F. Scavia, *Galois representations modulo `p` that do not lift modulo `p²`*, §2.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5
  and (1.6.7).
-/

public section

namespace TauCeti.ContCohomology

open _root_.Subgroup (inverseConjugationHom inverseConjugationHom_apply
  subgroupOfContinuousMulEquivOfLe)

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]
  {U : Subgroup G}

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-! ### The corestriction of a transgression lift -/

section Lift

variable {G M N} [U.FiniteIndex] (hNU : N ≤ U) (t : G ⧸ U → G)
  (ht : ∀ q : G ⧸ U, (QuotientGroup.mk (t q) : G ⧸ U) = q)

variable {c : N.subgroupOf U → M} {f : U → M}

include hNU in
/-- **The corestriction of a transgression lift.** If a transgression lift `f` on `U` vanishes at
`1`, then its degree-one corestriction cochain is a transgression lift, on `G`, of its own
restriction to `N`. -/
theorem isTransgressionLift_cochainsCor1 (hU : IsOpen (U : Set G)) (hf : IsTransgressionLift c f)
    (hf1 : f 1 = 0) :
    IsTransgressionLift (fun n : N => cochainsCor1 G M U t ht f n) (cochainsCor1 G M U t ht f) := by
  refine .of_d1_apply_eq_zero (continuous_cochainsCor1 G M U t ht hU hf.continuous)
    (fun g n => ?_) fun n g => ?_
  · rw [← cochainsCor2_d1, cochainsCor2_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    have h := hf.d1_apply_coe_right ⟨lWord U t q g, lWord_mem U t ht q g⟩
      ⟨_, mk_lWord_mem_subgroupOf U t ht hNU n.property (g⁻¹ • q)⟩
    rw [h, hf1, smul_zero, smul_zero]
  · rw [← cochainsCor2_d1, cochainsCor2_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    have h := hf.d1_apply_coe_left ⟨_, mk_lWord_mem_subgroupOf U t ht hNU n.property q⟩
      ⟨lWord U t ((n : G)⁻¹ • q) g, lWord_mem U t ht ((n : G)⁻¹ • q) g⟩
    rw [h, hf1, smul_zero]

/-- The restriction to `N` of the corestriction cochain of a normalised transgression lift of `c`
represents the norm of the class of `c`. -/
theorem mk_cochainsCor1_eq_h1ConjInvariantsNorm (hU : IsOpen (U : Set G))
    {c : Z1 (N.subgroupOf U) M} (hf : IsTransgressionLift (c : N.subgroupOf U → M) f)
    (hf1 : f 1 = 0) (y : H1ConjInvariants U M (N.subgroupOf U))
    (hc : (c : H1 (N.subgroupOf U) M) = y) :
    ((⟨_, (isTransgressionLift_cochainsCor1 hNU t ht hU hf hf1).mem_Z1⟩ : Z1 N M) : H1 N M) =
      h1ConjInvariantsNorm G M N hNU y := by
  rw [coe_h1ConjInvariantsNorm G M N hNU t ht, ← hc, h1SubgroupOfEquiv_mk]
  simp only [smul_mk]
  rw [← QuotientAddGroup.mk_sum]
  refine congrArg _ (Subtype.ext (funext fun n => ?_))
  rw [AddSubgroup.val_finsetSum, Finset.sum_apply]
  refine (cochainsCor1_apply G M U t ht f n).trans (Finset.sum_congr rfl fun q _ => ?_)
  have hn : (⟨_, mk_lWord_mem_subgroupOf U t ht hNU n.property q⟩ : N.subgroupOf U) =
      (subgroupOfContinuousMulEquivOfLe hNU).symm (inverseConjugationHom N (t q) n) := by
    ext
    simp [inverseConjugationHom_apply, lWord_of_mem_of_normal U t hNU n.property]
  have h := hf.apply_coe ⟨_, mk_lWord_mem_subgroupOf U t ht hNU n.property q⟩
  rw [hf1, zero_add] at h
  have hc := cocyclesMap1_apply (N.subgroupOf U) M N M
    (subgroupOfContinuousMulEquivOfLe hNU).symm.toContinuousMonoidHom (AddMonoidHom.id M)
    continuous_id (fun n m => by simp [Subgroup.smul_def]) c (inverseConjugationHom N (t q) n)
  refine (congrArg (t q • ·) (h.trans <|
    (congrArg (c : N.subgroupOf U → M) hn).trans hc.symm)).trans ?_
  symm
  exact cocyclesMap1_apply _ _ _ _ _ _ _ _ _ n

end Lift

/-! ### The transgression and corestriction -/

section Transgression

variable [U.FiniteIndex] [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
  [ContinuousSMul (U ⧸ N.subgroupOf U) (FixedPoints.addSubgroup (N.subgroupOf U) M)]
  (hNU : N ≤ U) (hU : IsOpen (U : Set G))

omit [U.FiniteIndex] in
variable {G M N} in
/-- `h2QuotientSubgroupOfEquiv` sends the class of the descended coboundary of a transgression lift
`f` to the class of a cocycle that has the values of `d¹ f` on representatives in `U`. -/
private theorem exists_h2QuotientSubgroupOfEquiv_mk_cocycle
    (e : U ⧸ N.subgroupOf U ≃ₜ* U.map (QuotientGroup.mk' N))
    (he : ∀ a : U, (e a : G ⧸ N) = (a : G)) {c : N.subgroupOf U → M} {f : U → M}
    (hf : IsTransgressionLift c f) :
    ∃ z : Z2 (U.map (QuotientGroup.mk' N)) (FixedPoints.addSubgroup N M),
      h2QuotientSubgroupOfEquiv G M N hNU e he (hf.cocycle : H2 _ _) = (z : H2 _ _) ∧
      ∀ a b : U, ((z : _ × _ → FixedPoints.addSubgroup N M)
        ((QuotientGroup.mk' N).subgroupMap U a, (QuotientGroup.mk' N).subgroupMap U b) : M) =
          d1 U M f (a, b) := by
  have hsymm (a : U) : e.symm ((QuotientGroup.mk' N).subgroupMap U a) = a :=
    e.symm_apply_eq.2 <| Subtype.ext <| by
      rw [MonoidHom.subgroupMap_apply_coe, he, QuotientGroup.mk'_apply]
  exact ⟨_, h2QuotientSubgroupOfEquiv_mk G M N hNU e he hf.cocycle, fun a b =>
    (congrArg Subtype.val (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ _ _)).trans <|
      (congrArg₂ (fun q r => ((hf.cocycle : _ × _ → FixedPoints.addSubgroup (N.subgroupOf U) M)
        (q, r) : M)) (hsymm a) (hsymm b)).trans (hf.coe_cocycle_apply_mk a b)⟩

variable {G M N} in
/-- The corestriction of the class `x` of the descended coboundary of a normalised transgression
lift `f` is the class of the descended coboundary of the corestriction cochain of `f`. -/
private theorem explicitCor2_mk_cocycle (e : U ⧸ N.subgroupOf U ≃ₜ* U.map (QuotientGroup.mk' N))
    (he : ∀ a : U, (e a : G ⧸ N) = (a : G))
    (hU' : IsOpen (U.map (QuotientGroup.mk' N) : Set (G ⧸ N)))
    {c : N.subgroupOf U → M} {f : U → M} (hf : IsTransgressionLift c f) (hf1 : f 1 = 0)
    {x : H2 (U ⧸ N.subgroupOf U) (FixedPoints.addSubgroup (N.subgroupOf U) M)}
    (hx : x = (hf.cocycle : H2 _ _)) :
    explicitCor2 (G ⧸ N) (FixedPoints.addSubgroup N M) (U.map (QuotientGroup.mk' N)) hU'
        (h2QuotientSubgroupOfEquiv G M N hNU e he x) =
      ((isTransgressionLift_cochainsCor1 hNU Quotient.out Quotient.out_eq hU hf hf1).cocycle :
        H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) := by
  subst hx
  obtain ⟨z, hz, hval⟩ := exists_h2QuotientSubgroupOfEquiv_mk_cocycle hNU e he hf
  -- The representatives of `G ⧸ U` give compatible representatives of `(G ⧸ N) ⧸ H'`.
  let ε := QuotientGroup.quotientEquivQuotientMapOfLE hNU
  have hε := QuotientGroup.quotientEquivQuotientMapOfLE_mk hNU
  let r : U.LeftTransversal := ⟨Set.range Quotient.out,
    Subgroup.isComplement_range_left Quotient.out_eq⟩
  let s := Subgroup.leftTransversalRep _ (r.map (QuotientGroup.mk' N) ε hε)
  have hs := Subgroup.leftTransversalRep_mk _ (r.map (QuotientGroup.mk' N) ε hε)
  have hst (q : G ⧸ U) : s (ε q) = QuotientGroup.mk' N q.out :=
    (Subgroup.leftTransversalRep_map_apply r _ ε hε q).trans <|
      congrArg _ (congrFun (Subgroup.leftTransversalRep_range U _ Quotient.out_eq) q)
  have hcoe : (fun p : U × U => (FixedPoints.addSubgroup N M).subtype
      ((z : _ × _ → FixedPoints.addSubgroup N M) ((QuotientGroup.mk' N).subgroupMap U p.1,
        (QuotientGroup.mk' N).subgroupMap U p.2))) = d1 U M f :=
    funext fun p => hval p.1 p.2
  rw [hz, explicitCor2_eq_transversal _ _ _ s hs, explicitCor2Transversal_mk]
  refine congrArg _ (Subtype.ext (funext fun p => ?_))
  obtain ⟨q, r⟩ := p
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction r using QuotientGroup.induction_on with | H h => ?_
  refine Subtype.ext ?_
  have key := cochainsCor2_pullback (U.map (QuotientGroup.mk' N)) U (QuotientGroup.mk' N)
    ((QuotientGroup.mk' N).subgroupMap U) (MonoidHom.subgroupMap_apply_coe _ U) ε hε
    (FixedPoints.addSubgroup N M).subtype (fun g m => by simp) s hs Quotient.out Quotient.out_eq hst
    z g h
  rw [hcoe, cochainsCor2_d1] at key
  rw [coe_cocyclesCor2, IsTransgressionLift.coe_cocycle_apply_mk]
  exact key

/-- **The transgression commutes with corestriction and the norm**, for every topological group in
which transgression lifts exist. For `H = G ⧸ N` and the image `H'` of `U` in `H`, this is
`cor ∘ tg_{H'} = tg_H ∘ N_{H/H'}`. The map `tg_{H'}` is the transgression of `U` and
`N.subgroupOf U`, read in `H²(H', M ^ N)` through an isomorphism `e` of `U ⧸ N.subgroupOf U` with
`H'`. -/
theorem explicitCor2_transgressionOfLifts
    (e : U ⧸ N.subgroupOf U ≃ₜ* U.map (QuotientGroup.mk' N))
    (he : ∀ a : U, (e a : G ⧸ N) = (a : G))
    (hliftU : ∀ c : Z1 (N.subgroupOf U) M,
      (c : H1 (N.subgroupOf U) M) ∈ H1ConjInvariants U M (N.subgroupOf U) →
        ∃ f : U → M, IsTransgressionLift (c : N.subgroupOf U → M) f)
    (hlift : ∀ c : Z1 N M, (c : H1 N M) ∈ H1ConjInvariants G M N →
      ∃ f : G → M, IsTransgressionLift (c : N → M) f)
    (y : H1ConjInvariants U M (N.subgroupOf U)) :
    explicitCor2 (G ⧸ N) (FixedPoints.addSubgroup N M) (U.map (QuotientGroup.mk' N))
        (QuotientGroup.isOpenMap_coe _ hU)
        (h2QuotientSubgroupOfEquiv G M N hNU e he
          (transgressionOfLifts U M (N.subgroupOf U) hliftU y)) =
      transgressionOfLifts G M N hlift (h1ConjInvariantsNorm G M N hNU y) := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (y : H1 (N.subgroupOf U) M)
  obtain ⟨f, hf⟩ := hliftU c (hc ▸ y.property)
  exact (explicitCor2_mk_cocycle hNU hU _ _ _ hf.sub_apply_one (sub_self _)
    (transgressionOfLifts_eq_mk_cocycle U M _ hliftU y c hc hf.sub_apply_one)).trans
      (transgressionOfLifts_eq_mk_cocycle G M N hlift _ _
        (mk_cochainsCor1_eq_h1ConjInvariantsNorm hNU _ _ hU hf.sub_apply_one (sub_self _) y hc)
        _).symm

omit [U.FiniteIndex] in
/-- **The transgression of a profinite group commutes with corestriction and the norm.** Let `N` be
a closed normal subgroup of a profinite group `G`, let `U` be an open subgroup that contains `N`,
and let `M` be a discrete `G`-module. For `H = G ⧸ N` and the image `H'` of `U` in `H`, this is
`cor ∘ tg_{H'} = tg_H ∘ N_{H/H'}` on `H¹(N, M)^{H'}`. The subgroup `U` need not be normal. It is
compact and of finite index because it is open in a compact group. -/
theorem explicitCor2_transgression [CompactSpace G] [TotallyDisconnectedSpace G]
    [DiscreteTopology M] [hN : IsClosed (N : Set G)] (y : H1ConjInvariants U M (N.subgroupOf U)) :
    haveI : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
    haveI : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
    haveI : U.FiniteIndex := U.finiteIndex_of_finite_quotient
    explicitCor2 (G ⧸ N) (FixedPoints.addSubgroup N M) (U.map (QuotientGroup.mk' N))
        (QuotientGroup.isOpenMap_coe _ hU)
        (h2QuotientSubgroupOfEquiv G M N hNU (N.quotientSubgroupOfEquivMapOfCompactSpace U)
          (N.coe_quotientSubgroupOfEquivMapOfCompactSpace_mk U)
          (transgression U M (N.subgroupOf U) (hN.preimage continuous_subtypeVal) y)) =
      transgression G M N hN (h1ConjInvariantsNorm G M N hNU y) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  have h := transgression_def U M (N.subgroupOf U) (hN.preimage continuous_subtypeVal)
  exact (congrArg _ (congrArg _ (DFunLike.congr_fun h y))).trans <|
    (explicitCor2_transgressionOfLifts G M N hNU hU _ _ _ _ y).trans
      (DFunLike.congr_fun (transgression_def G M N hN) _).symm

/-- **The transgression of a discrete group commutes with corestriction and the norm.** For
`N ≤ U ≤ G` with `N` normal and `U` of finite index, `H = G ⧸ N` and the image `H'` of `U` in `H`,
this is `cor ∘ tg_{H'} = tg_H ∘ N_{H/H'}` on `H¹(N, M)^{H'}`. -/
theorem explicitCor2_discreteTransgression [DiscreteTopology G]
    (y : H1ConjInvariants U M (N.subgroupOf U)) :
    explicitCor2 (G ⧸ N) (FixedPoints.addSubgroup N M) (U.map (QuotientGroup.mk' N))
        (QuotientGroup.isOpenMap_coe _ (isOpen_discrete (U : Set G)))
        (h2QuotientSubgroupOfEquiv G M N hNU
          (N.quotientSubgroupOfEquivMap U (isOpen_discrete _))
          (N.coe_quotientSubgroupOfEquivMap_mk U (isOpen_discrete _))
          (discreteTransgression U M (N.subgroupOf U) y)) =
      discreteTransgression G M N (h1ConjInvariantsNorm G M N hNU y) := by
  rw [discreteTransgression_def, discreteTransgression_def]
  exact explicitCor2_transgressionOfLifts G M N hNU (isOpen_discrete _) _ _ _ _ y

end Transgression

end TauCeti.ContCohomology
