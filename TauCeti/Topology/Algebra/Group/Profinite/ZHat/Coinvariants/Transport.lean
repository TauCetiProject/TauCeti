/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.Evaluation
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Coinvariants.Profinite
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Generator

/-!
# Continuous first cohomology at a chosen procyclic generator

For a group isomorphic to the profinite integers, evaluation at any topological
generator `g` identifies continuous first cohomology with `M / (g - 1) M` for
discrete torsion, finitely generated integral and finite-dimensional rational coefficients.
The generator may be specified independently of the isomorphism, as when evaluating
at arithmetic Frobenius. The evaluation formula determines the isomorphism on
every class. For naturality under continuous equivariant coefficient maps, apply
`DistribMulActionHom.mapQuotientSmulSubId_h1Eval` to the two evaluation formulas.

We use `TauCeti.zHat.h1AddEquivCoinvariantsOfSurjective` and the change of group
`TauCeti.ContCohomology.explicitMap1Equiv`, as in the unramified calculation
`TauCeti.unramifiedH1AddEquivCoinvariants`.

## References

* K. Rubin, *Euler Systems*, 1999 draft, Appendix B, Lemma 2.8.
-/

public section

open TauCeti TauCeti.ContCohomology

universe u

variable {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [DistribMulAction G M]

namespace ContinuousMulEquiv

variable [TopologicalSpace G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M]
  (e : G ≃ₜ* zHat.{u}) {g : G}
include e

/-- Transport the generator evaluation formula from the profinite integers. -/
private theorem exists_h1AddEquiv_of_evalGen_surjective [T1Space M]
    (hg : Dense (Subgroup.zpowers g : Set G))
    (hs : ∀ [DistribMulAction zHat.{u} M] [ContinuousSMul zHat.{u} M],
      Function.Surjective (zHat.evalGen.{u} M)) :
    ∃ E : H1 G M ≃+ M ⧸ (DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M).range,
      ∀ c : Z1 G M, E (c : H1 G M) = QuotientAddGroup.mk (c.val g) := by
  obtain ⟨φ, hφ⟩ := e.exists_apply_gen_eq_of_dense_zpowers hg
  let : DistribMulAction zHat.{u} M := DistribMulAction.compHom M φ.toMonoidHom
  have : ContinuousSMul zHat.{u} M := MulAction.continuousSMul_compHom φ.continuous
  have hdiff : zHat.genSubId.{u} M = DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M := by
    ext m
    rw [zHat.genSubId_apply, MulAction.compHom_smul_def φ.toMonoidHom]
    simp [hφ]
  let E := explicitMap1Equiv G M zHat.{u} M φ (AddEquiv.refl M)
    continuous_id continuous_id (fun _ _ ↦ rfl)
  refine ⟨E.trans ((zHat.h1AddEquivCoinvariantsOfSurjective hs).trans
    (QuotientAddGroup.quotientAddEquivOfEq (congrArg AddMonoidHom.range hdiff))), fun c ↦ ?_⟩
  dsimp only [E, AddEquiv.trans_apply]
  -- Unfold the transported action to match the identity coefficient map.
  erw [explicitMap1Equiv_apply, explicitMap1_mk]
  simp only [zHat.h1AddEquivCoinvariantsOfSurjective_apply,
    zHat.evalGen_mk, QuotientAddGroup.quotientAddEquivOfEq_mk]
  erw [cocyclesMap1_apply]
  simp [hφ]

/-- For discrete torsion coefficients, evaluation at any topological generator
identifies continuous first cohomology with the quotient by `g - 1`. -/
theorem exists_h1AddEquiv_coinvariants_of_isAddTorsion [DiscreteTopology M]
    (hg : Dense (Subgroup.zpowers g : Set G)) (hM : IsAddTorsion M) :
    ∃ E : H1 G M ≃+ M ⧸ (DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M).range,
      ∀ c : Z1 G M, E (c : H1 G M) = QuotientAddGroup.mk (c.val g) :=
  e.exists_h1AddEquiv_of_evalGen_surjective hg <| zHat.evalGen_surjective M hM

/-- Generator evaluation for finitely generated Hausdorff modules over a profinite
ring, including finitely generated modules over the p-adic integers. -/
theorem exists_h1AddEquiv_coinvariants_of_moduleFinite (R : Type*) [Ring R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R]
    [T2Space M] [Module R M] [Module.Finite R M] [ContinuousSMul R M]
    (hg : Dense (Subgroup.zpowers g : Set G)) :
    ∃ E : H1 G M ≃+ M ⧸ (DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M).range,
      ∀ c : Z1 G M, E (c : H1 G M) = QuotientAddGroup.mk (c.val g) :=
  e.exists_h1AddEquiv_of_evalGen_surjective hg <| zHat.evalGen_surjective_of_moduleFinite R M

/-- Generator evaluation for finite-dimensional Hausdorff vector spaces over a
locally compact ultrametric field, including the p-adic numbers. -/
theorem exists_h1AddEquiv_coinvariants_of_finiteDimensional (K : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
    [T2Space M] [Module K M] [FiniteDimensional K M] [ContinuousSMul K M]
    (hg : Dense (Subgroup.zpowers g : Set G)) :
    ∃ E : H1 G M ≃+ M ⧸ (DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M).range,
      ∀ c : Z1 G M, E (c : H1 G M) = QuotientAddGroup.mk (c.val g) :=
  e.exists_h1AddEquiv_of_evalGen_surjective hg <|
    zHat.evalGen_surjective_of_finiteDimensional K M

end ContinuousMulEquiv
