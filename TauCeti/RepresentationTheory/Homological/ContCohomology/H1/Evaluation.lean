/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# Naturality of evaluation on continuous first cohomology

An equivariant map sends differences `g • m - m` to differences, hence acts on the
quotients by `g - 1`. This action commutes with evaluating cocycles at `g`, even when
evaluation fails to be bijective. In particular, this compares procyclic evaluation
isomorphisms for different classes of coefficients.
-/

public section

open TauCeti.ContCohomology

variable {G : Type*} [Monoid G]
  {M N : Type*} [AddCommGroup M] [DistribMulAction G M]
  [AddCommGroup N] [DistribMulAction G N]

namespace DistribMulActionHom

/-- The map on quotients by `g - 1` induced by an equivariant additive map. -/
def mapQuotientSmulSubId (f : M →+[G] N) (g : G) :
    M ⧸ (DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M).range →+
      N ⧸ (DistribSMul.toAddMonoidHom N g - AddMonoidHom.id N).range :=
  QuotientAddGroup.map _ _ f.toAddMonoidHom <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, by simp [map_sub]⟩

@[simp]
theorem mapQuotientSmulSubId_mk (f : M →+[G] N) (g : G) (x : M) :
    f.mapQuotientSmulSubId g (QuotientAddGroup.mk x) = QuotientAddGroup.mk (f x) :=
  QuotientAddGroup.map_mk _ _ _ _ _

variable [TopologicalSpace G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M]
  [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul G N]

/-- Evaluation on first cohomology commutes with change of coefficients. The formula
applies to any two evaluation maps, even for different coefficient classes. -/
theorem mapQuotientSmulSubId_h1Eval (f : M →+[G] N) (hf : Continuous f) (g : G)
    (e : H1 G M → M ⧸ (DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M).range)
    (e' : H1 G N → N ⧸ (DistribSMul.toAddMonoidHom N g - AddMonoidHom.id N).range)
    (he : ∀ c : Z1 G M, e (c : H1 G M) = QuotientAddGroup.mk (c.val g))
    (he' : ∀ c : Z1 G N, e' (c : H1 G N) = QuotientAddGroup.mk (c.val g))
    (x : H1 G M) :
    f.mapQuotientSmulSubId g (e x) = e' (explicitCoeff1 G M f hf x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [he, mapQuotientSmulSubId_mk, explicitCoeff1_mk, he']
    exact congrArg QuotientAddGroup.mk (cocyclesMap1_apply G M G N (ContinuousMonoidHom.id G)
      f.toAddMonoidHom hf (fun a x ↦ f.map_smul a x) c g).symm

end DistribMulActionHom
