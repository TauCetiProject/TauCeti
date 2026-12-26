/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
import TauCeti.Topology.CompactOpen

/-!
# The action of `G ⧸ N` on `H¹(N, M)`

Let `N` be a normal subgroup of a topological group `G` and `M` a topological `G`-module. The group
`G` acts on `H¹(N, M)` by conjugation on `N` and its action on `M`, and `N` acts trivially
(`TauCeti.ContCohomology.smul_eq_self_of_mem`). This file records the resulting action of `G ⧸ N`,
which makes `H¹(N, M)` a coefficient module for the cohomology of `G ⧸ N`. This is the coefficient
module of the Hochschild–Serre terms `Hⁱ(G ⧸ N, H¹(N, M))`.

For the continuous cohomology of `G ⧸ N` the coefficients need a topology. If `N` is compact and `M`
is discrete, `G ⧸ N` acts continuously on `H¹(N, M)` with the discrete topology, that is on
`TauCeti.ContCohomology.DiscreteH1 N M`: a cocycle on `N` and its conjugates by the elements close
to `1` agree. The invariants are the conjugation-invariant classes
`TauCeti.ContCohomology.H1ConjInvariants` of the five-term sequence.

## Main definitions

* `TauCeti.ContCohomology.conjQuotient1`: the homomorphism `G ⧸ N →* End H¹(N, M)`.
* The instances `DistribMulAction (G ⧸ N) (H1 N M)` and `DistribMulAction (G ⧸ N) (DiscreteH1 N M)`,
  and `ContinuousSMul (G ⧸ N) (DiscreteH1 N M)` for `N` compact and `M` discrete.
* `TauCeti.ContCohomology.h1ConjInvariantsEquivH0`: `H¹(N, M)^G ≃+ H⁰(G ⧸ N, H¹(N, M))`.

## Main statements

* `TauCeti.ContCohomology.continuous_mk_discreteH1`: the class in `H¹(N, M)` of a jointly continuous
  family of cocycles is locally constant.
* `TauCeti.ContCohomology.continuous_smul_inverseConjugationHom`: the conjugates of a continuous
  cochain on `N` are jointly continuous in the conjugating element and the argument.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §§5–6.
-/

public section

namespace TauCeti.ContCohomology

universe uG uM uX

/-- **The class of a continuous family of cocycles is locally constant.** Let `N` be a compact
group and `M` a discrete `N`-module. If `F x` is a `1`-cocycle on `N` for every `x` in a space `X`,
and `F x n` is continuous in `(x, n)`, then the class of `F x` in the discrete group `H¹(N, M)` is
continuous in `x`. -/
theorem continuous_mk_discreteH1 {N : Type uG} [Monoid N] [TopologicalSpace N] [CompactSpace N]
    {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [IsTopologicalAddGroup M] [DistribMulAction N M] [ContinuousSMul N M]
    {X : Type uX} [TopologicalSpace X] {F : X → Z1 N M}
    (hF : Continuous fun p : X × N => (F p.1 : N → M) p.2) :
    Continuous fun x => (discreteH1Equiv N M).symm (F x : H1 N M) := by
  -- the family is a continuous map into the discrete space `C(N, M)`
  let φ : C(X, C(N, M)) := ContinuousMap.curry ⟨fun p : X × N => (F p.1 : N → M) p.2, hF⟩
  have hφ : IsLocallyConstant φ := (IsLocallyConstant.iff_continuous _).2 φ.continuous
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_).continuous
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 hφ x] with y hy
  exact congrArg (fun z : Z1 N M => (discreteH1Equiv N M).symm (z : H1 N M))
    (Subtype.ext (funext fun n => DFunLike.congr_fun hy n))

section Action

variable {G : Type uG} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

variable (M) in
/-- The conjugation action of `G ⧸ N` on `H¹(N, M)`, as a homomorphism to the additive
endomorphisms: conjugation by `g ∈ G` depends only on the coset of `g`, since `N` acts trivially on
its own cohomology. -/
noncomputable def conjQuotient1 : G ⧸ N →* AddMonoid.End (H1 N M) :=
  QuotientGroup.lift N (DistribMulAction.toAddMonoidEnd G (H1 N M)) fun n hn =>
    MonoidHom.mem_ker.2 <| AddMonoidHom.ext fun x => smul_eq_self_of_mem N ⟨n, hn⟩ x

/-- The conjugation action of `G ⧸ N` on `H¹(N, M)`. -/
noncomputable instance instDistribMulActionQuotientH1 : DistribMulAction (G ⧸ N) (H1 N M) :=
  DistribMulAction.compHom _ (conjQuotient1 M N)

/-- The endomorphism `conjQuotient1 M N q` is the action of `q`. -/
@[simp]
theorem conjQuotient1_apply (q : G ⧸ N) (x : H1 N M) : conjQuotient1 M N q x = q • x :=
  (rfl)

/-- The class of `g` in `G ⧸ N` acts on `H¹(N, M)` as `g` does. -/
@[simp]
theorem quotientMk_smul_H1 (g : G) (x : H1 N M) : (g : G ⧸ N) • x = g • x :=
  (rfl)

/-- `G ⧸ N` acts on the discrete copy of `H¹(N, M)` through its identification with `H¹(N, M)`. -/
noncomputable instance instSMulQuotientDiscreteH1 : SMul (G ⧸ N) (DiscreteH1 N M) where
  smul q x := (discreteH1Equiv N M).symm (q • discreteH1Equiv N M x)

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

/-- The conjugation action of `G ⧸ N` on `H¹(N, M)` with the discrete topology. -/
noncomputable instance instDistribMulActionQuotientDiscreteH1 :
    DistribMulAction (G ⧸ N) (DiscreteH1 N M) :=
  (discreteH1Equiv N M).injective.distribMulAction (discreteH1Equiv N M).toAddMonoidHom
    (discreteH1Equiv_quotient_smul N)

end Action

section Continuous

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

omit [IsTopologicalAddGroup M] in
/-- The conjugates `n ↦ g • f (g⁻¹ n g)` of a continuous cochain `f` on `N` are jointly continuous
in `g` and `n`. -/
theorem continuous_smul_inverseConjugationHom {f : N → M} (hf : Continuous f) :
    Continuous fun p : G × N => p.1 • f (Subgroup.inverseConjugationHom N p.1 p.2) := by
  refine continuous_fst.smul (hf.comp (continuous_induced_rng.2 ?_))
  simp only [Function.comp_def, Subgroup.inverseConjugationHom_apply]
  fun_prop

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
    exact continuous_smul_inverseConjugationHom N (mem_Z1_iff.1 c.property).1

end Continuous

end TauCeti.ContCohomology
