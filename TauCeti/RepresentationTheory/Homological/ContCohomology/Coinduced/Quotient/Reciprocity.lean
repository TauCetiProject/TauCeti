/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient.RelativeTrace
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic

/-!
# Equivariant homomorphisms out of the cokernel of the unit of coinduction

Let `U` be an open subgroup of finite index of a topological group `G`, let `M` be a discrete
`G`-module and `N` a `G`-module. By Frobenius reciprocity a `G`-equivariant homomorphism
`Coind_U^G M → N` is a `U`-equivariant homomorphism `φ : M → N`, through `f ↦ ∑ x, x • φ (f x⁻¹)`
over `x : G ⧸ U`. On the image of `M` in `Coind_U^G M` it is the norm `∑ x, x • φ (x⁻¹ • m)` of
`φ`. So the equivariant homomorphisms out of `Coind_U^G M ⧸ M` are the `U`-equivariant `φ` whose
norm vanishes:

```text
Hom_G(Coind_U^G M ⧸ M, N) ≃ ker (N_{G/U} : Hom(M, N)^U → Hom(M, N)^G).
```

For `G` the Galois group of a field and `M = μ_n` this is Kaletha's description of the homomorphisms
from `Res_{E/F} μ_n / μ_n` to a finite multiplicative group.

## Main definitions

* `TauCeti.ContCohomology.CoindQuotient.invariantHomEquiv`: the additive equivalence above, the norm
  being corestriction in degree zero.

## Main results

* `TauCeti.ContCohomology.CoindQuotient.invariantHomEquiv_apply`,
  `TauCeti.ContCohomology.CoindQuotient.invariantHomEquiv_symm_apply_mk` and
  `TauCeti.ContCohomology.CoindQuotient.invariantHomEquiv_symm_apply_mk_single`: its values.
* `TauCeti.ContCohomology.CoindQuotient.invariantHomEquiv_precomp_relativeTrace`: composition with
  the relative trace between two cokernels corresponds to composition with the map of coefficients.
* `TauCeti.ContCohomology.CoindQuotient.invariantHomEquiv_postcomp`: naturality in `N`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, (3.3).
-/

public section

namespace TauCeti.ContCohomology.CoindQuotient

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M]

section Equiv

variable [ContinuousMul G] {U : Subgroup G} [U.FiniteIndex]
  {N : Type*} [AddCommGroup N] [DistribMulAction G N]

/-- On the image of `M` the homomorphism `Coind_U^G M → N` attached to `φ` is the norm of `φ`. -/
private theorem traceComp_unit_eq_norm (φ : H0 U (InternalHom G M N)) (m : M) :
    DiscreteCoind.traceComp (InternalHom.fixedPointsSubgroupEquiv U φ)
        (DiscreteCoind.unit G U M m) =
      (explicitCor0 G (InternalHom G M N) U φ).val.toAddMonoidHom m := by
  rw [DiscreteCoind.traceComp_unit, coe_explicitCor0,
    ← InternalHom.evalPairing_apply (∑ x : G ⧸ U, x.out • (φ : InternalHom G M N)), map_sum,
    sum_apply]
  simp

/-- The restriction of an equivariant homomorphism out of `Coind_U^G M ⧸ M` along
`m ↦ single 1 m`. -/
private noncomputable def restrict (hU : IsOpen (U : Set G))
    (ψ : H0 G (InternalHom G (CoindQuotient G U M) N)) : M →+[U] N :=
  (DiscreteCoind.homEquiv hU).symm
    ((InternalHom.fixedPointsEquiv ψ).comp (coindShortExact G U M).projDistribMulActionHom)

private theorem restrict_apply (hU : IsOpen (U : Set G))
    (ψ : H0 G (InternalHom G (CoindQuotient G U M) N)) (m : M) :
    restrict hU ψ m =
      ψ.val.toAddMonoidHom (mk G U M (DiscreteCoind.single G U M hU 1 m)) := by
  rw [restrict, DiscreteCoind.homEquiv_symm_apply, DistribMulActionHom.comp_apply,
    DiscreteShortExact.projDistribMulActionHom_apply, coindShortExact_proj,
    InternalHom.fixedPointsEquiv_apply]

private theorem traceComp_restrict (hU : IsOpen (U : Set G))
    (ψ : H0 G (InternalHom G (CoindQuotient G U M) N)) (f : DiscreteCoind G U M) :
    DiscreteCoind.traceComp (restrict hU ψ) f = ψ.val.toAddMonoidHom (mk G U M f) := by
  rw [← DiscreteCoind.homEquiv_apply hU, restrict, Equiv.apply_symm_apply,
    DistribMulActionHom.comp_apply, DiscreteShortExact.projDistribMulActionHom_apply,
    coindShortExact_proj, InternalHom.fixedPointsEquiv_apply]

/-- The homomorphism out of `Coind_U^G M ⧸ M` attached to a `U`-equivariant `φ : M → N` of norm
zero. -/
private noncomputable def extend (φ : (explicitCor0 G (InternalHom G M N) U).ker) :
    H0 G (InternalHom G (CoindQuotient G U M) N) :=
  InternalHom.fixedPointsEquiv.symm <|
    liftHom (DiscreteCoind.traceComp (InternalHom.fixedPointsSubgroupEquiv U φ.val)) fun m => by
      rw [traceComp_unit_eq_norm, AddMonoidHom.mem_ker.1 φ.property, ZeroMemClass.coe_zero,
        InternalHom.toAddMonoidHom_zero, zero_apply]

private theorem extend_apply_mk (φ : (explicitCor0 G (InternalHom G M N) U).ker)
    (f : DiscreteCoind G U M) :
    (extend φ).val.toAddMonoidHom (mk G U M f) =
      DiscreteCoind.traceComp (InternalHom.fixedPointsSubgroupEquiv U φ.val) f := by
  rw [extend, InternalHom.coe_fixedPointsEquiv_symm]
  exact liftHom_mk _ _ f

variable (M N) in
/-- **Equivariant homomorphisms out of `Coind_U^G M ⧸ M`** are the `U`-equivariant homomorphisms
`φ : M → N` of norm zero, for an open subgroup `U` of finite index. The homomorphism `ψ` goes to
its composite with `m ↦ single 1 m` (`invariantHomEquiv_apply`), and `φ` to
`f ↦ ∑ x, x • φ (f x⁻¹)` (`invariantHomEquiv_symm_apply_mk`). -/
noncomputable def invariantHomEquiv (hU : IsOpen (U : Set G)) :
    H0 G (InternalHom G (CoindQuotient G U M) N) ≃+
      (explicitCor0 G (InternalHom G M N) U).ker where
  toFun ψ := ⟨(InternalHom.fixedPointsSubgroupEquiv U).symm (restrict hU ψ),
    AddMonoidHom.mem_ker.2 <| Subtype.ext <| InternalHom.ext <| AddMonoidHom.ext fun m => by
      rw [← traceComp_unit_eq_norm, Equiv.apply_symm_apply, traceComp_restrict, mk_unit, map_zero,
        ZeroMemClass.coe_zero, InternalHom.toAddMonoidHom_zero, zero_apply]⟩
  invFun := extend
  left_inv ψ := Subtype.ext <| InternalHom.ext <| addMonoidHom_ext <| AddMonoidHom.ext fun f => by
    rw [AddMonoidHom.comp_apply, extend_apply_mk, Equiv.apply_symm_apply, traceComp_restrict,
      AddMonoidHom.comp_apply]
  right_inv φ := Subtype.ext <| (InternalHom.fixedPointsSubgroupEquiv U).symm_apply_eq.2 <|
    DistribMulActionHom.ext fun m => by
      rw [restrict_apply, extend_apply_mk, DiscreteCoind.traceComp_single, inv_one, one_smul]
  map_add' ψ ψ' := Subtype.ext <| (InternalHom.fixedPointsSubgroupEquiv U).symm_apply_eq.2 <|
    DistribMulActionHom.ext fun m => by
      simp only [InternalHom.fixedPointsSubgroupEquiv_apply, AddSubgroup.coe_add,
        InternalHom.toAddMonoidHom_add, add_apply, restrict_apply,
        InternalHom.coe_fixedPointsSubgroupEquiv_symm, DistribMulActionHom.coe_fn_coe]

/-- The homomorphism `M → N` attached to an equivariant `ψ : Coind_U^G M ⧸ M → N` takes `m` to the
value of `ψ` at the class of the coinduced function supported on `U` with value `m` at `1`. -/
@[simp]
theorem invariantHomEquiv_apply (hU : IsOpen (U : Set G))
    (ψ : H0 G (InternalHom G (CoindQuotient G U M) N)) (m : M) :
    (invariantHomEquiv M N hU ψ).val.val.toAddMonoidHom m =
      ψ.val.toAddMonoidHom (mk G U M (DiscreteCoind.single G U M hU 1 m)) := by
  rw [← restrict_apply hU ψ m]
  exact congrArg (fun φ : InternalHom G M N => φ.toAddMonoidHom m)
    (InternalHom.coe_fixedPointsSubgroupEquiv_symm U (restrict hU ψ))

/-- The equivariant homomorphism attached to a `U`-equivariant `φ : M → N` of norm zero takes the
class of `f` to `∑ x, x • φ (f x⁻¹)`. -/
@[simp]
theorem invariantHomEquiv_symm_apply_mk (hU : IsOpen (U : Set G))
    (φ : (explicitCor0 G (InternalHom G M N) U).ker) (f : DiscreteCoind G U M) :
    ((invariantHomEquiv M N hU).symm φ).val.toAddMonoidHom (mk G U M f) =
      ∑ x : G ⧸ U, x.out • φ.val.val.toAddMonoidHom (f x.out⁻¹) := by
  refine (extend_apply_mk φ f).trans ?_
  simp only [DiscreteCoind.traceComp_apply, InternalHom.fixedPointsSubgroupEquiv_apply]

/-- The equivariant homomorphism attached to a `U`-equivariant `φ : M → N` of norm zero takes the
class of the coinduced function supported on `U * g` with value `m` at `g` to `g⁻¹ • φ m`. Not a
`simp` lemma, since `invariantHomEquiv_symm_apply_mk` already rewrites its left-hand side. -/
theorem invariantHomEquiv_symm_apply_mk_single (hU : IsOpen (U : Set G))
    (φ : (explicitCor0 G (InternalHom G M N) U).ker) (g : G) (m : M) :
    ((invariantHomEquiv M N hU).symm φ).val.toAddMonoidHom
        (mk G U M (DiscreteCoind.single G U M hU g m)) = g⁻¹ • φ.val.val.toAddMonoidHom m := by
  refine (extend_apply_mk φ _).trans ?_
  rw [DiscreteCoind.traceComp_single, InternalHom.fixedPointsSubgroupEquiv_apply]

/-- **Naturality of `invariantHomEquiv` in the target**: composition with an equivariant
homomorphism `f : N → N'` on both sides. -/
theorem invariantHomEquiv_postcomp {N' : Type*} [AddCommGroup N'] [DistribMulAction G N']
    (hU : IsOpen (U : Set G)) (f : N →+[G] N') (ψ : H0 G (InternalHom G (CoindQuotient G U M) N)) :
    (invariantHomEquiv M N' hU
        (explicitCoeff0 G _ (InternalHom.postcomp G f) ψ)).val.val.toAddMonoidHom =
      (f : N →+ N').comp (invariantHomEquiv M N hU ψ).val.val.toAddMonoidHom :=
  AddMonoidHom.ext fun m => by
    rw [invariantHomEquiv_apply, coe_explicitCoeff0, InternalHom.toAddMonoidHom_postcomp,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, invariantHomEquiv_apply]

end Equiv

/-- **Naturality of `invariantHomEquiv` in the source**: composition with the relative trace
`Coind_V^G M ⧸ M → Coind_U^G N ⧸ N` attached to `φ : M → N` corresponds to composition with `φ`. -/
theorem invariantHomEquiv_precomp_relativeTrace [ContinuousMul G]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
    [ContinuousSMul G N] {P : Type*} [AddCommGroup P] [DistribMulAction G P] {U V : Subgroup G}
    [U.FiniteIndex] [V.FiniteIndex] (hV : IsOpen (V : Set G)) (hVU : V ≤ U) (φ : M →+[G] N)
    (ψ : H0 G (InternalHom G (CoindQuotient G U N) P)) :
    (invariantHomEquiv M P hV
        (explicitCoeff0 G _
          (InternalHom.precomp G (relativeTrace (U := U) (V := V) φ)) ψ)).val.val.toAddMonoidHom =
      (invariantHomEquiv N P (Subgroup.isOpen_mono hVU hV) ψ).val.val.toAddMonoidHom.comp
        (φ : M →+ N) :=
  AddMonoidHom.ext fun m => by
    rw [invariantHomEquiv_apply, coe_explicitCoeff0, AddMonoidHom.comp_apply,
      invariantHomEquiv_apply, InternalHom.toAddMonoidHom_precomp]
    exact congrArg ψ.val.toAddMonoidHom (relativeTrace_mk_single hVU φ hV 1 m)

end TauCeti.ContCohomology.CoindQuotient
