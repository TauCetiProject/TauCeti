/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm

/-!
# The action of `G ⧸ N` on `H¹(N, M)`

Let `N` be a normal subgroup of a topological group `G` and `M` a topological `G`-module. The group
`G` acts on `H¹(N, M)` by conjugation on `N` and its action on `M`, and `N` acts trivially
(`TauCeti.ContCohomology.smul_eq_self_of_mem`), so `G ⧸ N` acts
(`TauCeti.ContCohomology.quotientMk_smul_H1`). This file makes `H¹(N, M)` a coefficient module for
the continuous cohomology of `G ⧸ N`, namely that of the Hochschild–Serre terms
`Hⁱ(G ⧸ N, H¹(N, M))`.

For this the coefficients need a topology. If `N` is compact and `M` is discrete, `G ⧸ N` acts
continuously on `H¹(N, M)` with the discrete topology, that is on
`TauCeti.ContCohomology.DiscreteH1 N M`: a cocycle on `N` and its conjugates by the elements close
to `1` agree. The invariants are the conjugation-invariant classes
`TauCeti.ContCohomology.H1ConjInvariants` of the five-term sequence.

## Main definitions

* The instances `DistribMulAction (G ⧸ N) (DiscreteH1 N M)`, and
  `ContinuousSMul (G ⧸ N) (DiscreteH1 N M)` for `N` compact and `M` discrete.
* `TauCeti.ContCohomology.h1ConjInvariantsEquivH0`: `H¹(N, M)^G ≃+ H⁰(G ⧸ N, H¹(N, M))`.

## Main statements

* `TauCeti.ContCohomology.mem_H0_quotient_discreteH1_iff`: a class in `DiscreteH1 N M` is fixed by
  `G ⧸ N` exactly when it is conjugation-invariant.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §§5–6.
-/

public section

namespace TauCeti.ContCohomology

universe uG uM

section Action

variable {G : Type uG} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

/-- `G ⧸ N` acts on the discrete copy of `H¹(N, M)` through its identification with `H¹(N, M)`. -/
noncomputable instance instDistribMulActionQuotientDiscreteH1 :
    DistribMulAction (G ⧸ N) (DiscreteH1 N M) :=
  (discreteH1Equiv N M).distribMulAction (G ⧸ N)

/-- The identification of the discrete copy of `H¹(N, M)` with `H¹(N, M)` is equivariant for
`G ⧸ N`. -/
@[simp]
theorem discreteH1Equiv_quotient_smul (q : G ⧸ N) (x : DiscreteH1 N M) :
    discreteH1Equiv N M (q • x) = q • discreteH1Equiv N M x :=
  (discreteH1Equiv N M).apply_symm_apply _

/-- The inverse of the identification of the discrete copy of `H¹(N, M)` with `H¹(N, M)` is
equivariant for `G ⧸ N`. -/
@[simp]
theorem discreteH1Equiv_symm_quotient_smul (q : G ⧸ N) (x : H1 N M) :
    (discreteH1Equiv N M).symm (q • x) = q • (discreteH1Equiv N M).symm x :=
  (discreteH1Equiv N M).symm_apply_eq.2 <| by
    rw [discreteH1Equiv_quotient_smul, AddEquiv.apply_symm_apply]

end Action

section Continuous

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

/-- A class in the discrete copy of `H¹(N, M)` is fixed by `G ⧸ N` exactly when the corresponding
class in `H¹(N, M)` is conjugation-invariant. -/
theorem mem_H0_quotient_discreteH1_iff {x : DiscreteH1 N M} :
    x ∈ H0 (G ⧸ N) (DiscreteH1 N M) ↔ discreteH1Equiv N M x ∈ H1ConjInvariants G M N := by
  simp only [FixedPoints.mem_addSubgroup, mem_H1ConjInvariants_iff, explicitConj1_apply_eq_smul,
    QuotientGroup.mk_surjective.forall, ← (discreteH1Equiv N M).injective.eq_iff,
    discreteH1Equiv_quotient_smul, quotientMk_smul_H1]

variable (G M) in
/-- **The invariants of `G ⧸ N` in `H¹(N, M)`** are the conjugation-invariant classes, the third
term of the five-term sequence. -/
noncomputable def h1ConjInvariantsEquivH0 :
    H1ConjInvariants G M N ≃+ H0 (G ⧸ N) (DiscreteH1 N M) where
  toFun x := ⟨(discreteH1Equiv N M).symm x, (mem_H0_quotient_discreteH1_iff N).2 <| by
    rw [AddEquiv.apply_symm_apply]; exact x.property⟩
  invFun x := ⟨discreteH1Equiv N M x, (mem_H0_quotient_discreteH1_iff N).1 x.property⟩
  left_inv x := Subtype.ext ((discreteH1Equiv N M).apply_symm_apply _)
  right_inv x := Subtype.ext ((discreteH1Equiv N M).symm_apply_apply _)
  map_add' x y := Subtype.ext (map_add (discreteH1Equiv N M).symm _ _)

/-- `h1ConjInvariantsEquivH0` does not change the underlying class. -/
@[simp]
theorem coe_h1ConjInvariantsEquivH0 (x : H1ConjInvariants G M N) :
    (h1ConjInvariantsEquivH0 G M N x : DiscreteH1 N M) = (discreteH1Equiv N M).symm x :=
  (rfl)

/-- The inverse of `h1ConjInvariantsEquivH0` does not change the underlying class. -/
@[simp]
theorem coe_h1ConjInvariantsEquivH0_symm (x : H0 (G ⧸ N) (DiscreteH1 N M)) :
    ((h1ConjInvariantsEquivH0 G M N).symm x : H1 N M) = discreteH1Equiv N M x :=
  (rfl)

/-- **`G ⧸ N` acts continuously on the discrete group `H¹(N, M)`** when `N` is compact and `M` is
discrete. -/
instance instContinuousSMulQuotientDiscreteH1 [CompactSpace N] [DiscreteTopology M] :
    ContinuousSMul (G ⧸ N) (DiscreteH1 N M) where
  continuous_smul := by
    rw [continuous_prod_of_discrete_right]
    intro x
    obtain ⟨c, rfl⟩ : ∃ c : Z1 N M, (discreteH1Equiv N M).symm (c : H1 N M) = x := by
      obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (discreteH1Equiv N M x)
      exact ⟨c, by rw [hc, AddEquiv.symm_apply_apply]⟩
    refine (QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff).2 ?_
    simp only [Function.comp_def, ← discreteH1Equiv_symm_quotient_smul, quotientMk_smul_H1, smul_mk]
    refine continuous_mk_discreteH1 ?_
    simp only [cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply]
    exact continuous_fst.smul
      ((mem_Z1_iff.1 c.property).1.comp N.continuous_uncurry_inverseConjugationHom)

end Continuous

end TauCeti.ContCohomology
