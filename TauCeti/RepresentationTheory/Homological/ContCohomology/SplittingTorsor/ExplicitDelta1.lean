/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SplittingTorsor.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality

/-!
# The explicit degree-one connecting map as a cup product with the splitting class

Let `0 → A → B → C → 0` be a short exact sequence of discrete `G`-modules that splits additively,
with splitting class `[γ] ∈ H¹(G, Hom_pt(C, A))`
(`TauCeti.ContCohomology.DiscreteShortExact.explicitSplittingClass`). This file identifies the
explicit connecting map `δ¹ : H¹(G, C) → H²(G, A)` on inhomogeneous cochains with the `(1, 1)` cup
product with `[γ]` formed with the evaluation pairing `Hom_pt(C, A) × C → A`:

```text
δ¹ x = [γ] ⌣ x.
```

When `C` is finite,
`δ¹ x` is `TauCeti.ContCohomology.explicitDualityPairing11` evaluated at the discrete splitting
class `TauCeti.ContCohomology.DiscreteShortExact.explicitDiscreteSplittingClass` (defined in
`SplittingTorsor/Basic.lean`) and `x`. When moreover `A` is killed by a prime `p` and Tate's
degree-one duality map `dualityMap1 G C A` is surjective, a nonzero splitting class forces `δ¹` to
be surjective
(`TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_surjective_of_surjective_dualityMap1`).

## Main statements

* `TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_eq_explicitCup11_explicitSplittingClass`:
  `δ¹ x = [γ] ⌣ x` on inhomogeneous cochains.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_eq_explicitDualityPairing11_explicitDiscreteSplittingClass`:
  the same formula through `explicitDualityPairing11` when `C` is finite.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_surjective_of_surjective_dualityMap1`:
  surjectivity of `δ¹` from surjectivity of `dualityMap1` when the splitting class is nonzero.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §5, Lemma 5.5 and proof of Proposition 5.3.
-/

public section

namespace TauCeti.ContCohomology

universe uG uA uB uC uN

namespace DiscreteShortExact

section CupFormula

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  [ContinuousSMul G A]
  {B : Type uB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type uC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)

omit [IsTopologicalGroup G] [ContinuousSMul G A] [ContinuousSMul G B] [ContinuousSMul G C] in
/-- **The connecting map `δ¹` at the cochain level** for an additive section `s` and a continuous
`1`-cocycle `f`: on inhomogeneous representatives, `S.incl (evalPairing (γ(g)) (g • f(h)))` equals
`g • s(f(h)) - s(f(gh)) + s(f(g))`. -/
theorem incl_evalPairing_splittingCocycle_apply
    (s : S.AddSection) (f : Z1 G C) (g h : G) :
    S.incl (PointwiseHom.evalPairing (S.splittingCocycle s g) (g • (f : G → C) h)) =
      g • s ((f : G → C) h) - s ((f : G → C) (g * h)) + s ((f : G → C) g) := by
  rw [PointwiseHom.evalPairing_apply, S.incl_splittingCocycle_apply, inv_smul_smul,
    (mem_Z1_iff.1 f.property).2 g h, map_add]
  abel

/-- **The explicit connecting map `δ¹` is the cup product with the splitting class**: for a short
exact sequence `0 → A → B → C → 0` of discrete `G`-modules that splits additively,
`δ¹ x = [γ] ⌣ x`, the `(1, 1)` cup product formed with the evaluation pairing
`Hom_pt(C, A) × C → A`. On representatives, `δ¹ [f]` is the class of `(g, h) ↦ γ(g)(g • f(h))`. -/
theorem explicitDelta1_eq_explicitCup11_explicitSplittingClass [Nonempty S.AddSection]
    (x : H1 G C) :
    S.explicitDelta1 x =
      explicitCup11 G (PointwiseHom G C A) C A PointwiseHom.evalPairing
        PointwiseHom.continuous_evalPairing PointwiseHom.evalPairing_equivariant
        S.explicitSplittingClass x := by
  obtain ⟨s⟩ := ‹Nonempty S.AddSection›
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    rw [S.explicitSplittingClass_eq s]
    have hcont : Continuous (fun g : G ↦ s ((f : G → C) g)) :=
      (continuous_of_discreteTopology (f := s)).comp (mem_Z1_iff.1 f.property).1
    have hlift : ∀ g : G, S.proj (s ((f : G → C) g)) = (f : G → C) g := fun g ↦ s.proj_apply _
    exact (S.explicitDelta1_apply f hcont hlift
        (S.incl_evalPairing_splittingCocycle_apply s f)).trans
      (explicitCup11_mk G (PointwiseHom G C A) C A PointwiseHom.evalPairing
        PointwiseHom.continuous_evalPairing PointwiseHom.evalPairing_equivariant
        ⟨S.splittingCocycle s, S.splittingCocycle_mem_Z1 s⟩ f).symm

/-- **The explicit connecting map `δ¹` through `explicitDualityPairing11`**, for finite `C`:
`δ¹ x = ⟨[γ], x⟩`. -/
theorem explicitDelta1_eq_explicitDualityPairing11_explicitDiscreteSplittingClass
    [Finite C] [Nonempty S.AddSection] (x : H1 G C) :
    S.explicitDelta1 x =
      explicitDualityPairing11 G C A S.explicitDiscreteSplittingClass x := by
  rw [S.explicitDelta1_eq_explicitCup11_explicitSplittingClass,
    explicitDualityPairing11_def, explicitDiscreteSplittingClass_def]
  let toInt : PointwiseHom G C A →+[G] InternalHom G C A :=
    { PointwiseHom.toInternalHom.toAddMonoidHom with
      map_smul' := PointwiseHom.toInternalHom_smul }
  have h := explicitCoeff2_explicitCup11 G (PointwiseHom G C A) C A
    (InternalHom G C A) C A
    PointwiseHom.evalPairing continuous_of_discreteTopology
    (PointwiseHom.evalPairing_equivariant)
    (InternalHom.evalPairing G) continuous_of_discreteTopology
    (InternalHom.evalPairing_equivariant (G := G))
    toInt (DistribMulActionHom.id G) (DistribMulActionHom.id G)
    continuous_of_discreteTopology continuous_id continuous_of_discreteTopology
    (fun φ c ↦ (PointwiseHom.evalPairing_apply φ c).trans
      ((PointwiseHom.toInternalHom_apply φ c).symm.trans
        (congrArg (· c) (InternalHom.evalPairing_apply (toInt φ)).symm)))
    S.explicitSplittingClass x
  simpa [explicitCoeff1_id, explicitCoeff2_id, explicitCoeff1Equiv_apply, toInt] using h

end CupFormula

section DualitySurjectivity

/-- **Surjectivity of `δ¹` from degree-one duality.** Let `0 → A → B → C → 0` be a short exact
sequence of discrete `G`-modules that splits additively, with `p` prime, `A` killed by `p`, and `C`
finite. If Tate's degree-one duality map `dualityMap1 G C A` is surjective and the splitting class
`[γ] ∈ H¹(G, InternalHom G C A)` is nonzero, then `δ¹ : H¹(G, C) → H²(G, A)` is surjective. -/
theorem explicitDelta1_surjective_of_surjective_dualityMap1 {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
    {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [ContinuousSMul G A]
    {B : Type uB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    {C : Type uC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [ContinuousSMul G C] [Finite C]
    (S : DiscreteShortExact G A B C) [Nonempty S.AddSection]
    (hA : ∀ a : A, p • a = 0)
    (hsurj : Function.Surjective (dualityMap1 G C A))
    (hγ : S.explicitDiscreteSplittingClass ≠ 0) :
    Function.Surjective S.explicitDelta1 := by
  have hH1 : ∀ z : H1 G (InternalHom G C A), p • z = 0 :=
    nsmul_H1_eq_zero (InternalHom.nsmul_eq_zero hA)
  have hH2 : ∀ z : H2 G A, p • z = 0 := nsmul_H2_eq_zero hA
  intro w
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_apply_eq_of_nsmul_eq_zero hH1 hγ (-w) (hH2 (-w))
  obtain ⟨x, hx⟩ := hsurj φ
  refine ⟨x, ?_⟩
  rw [S.explicitDelta1_eq_explicitDualityPairing11_explicitDiscreteSplittingClass x,
    ← neg_eq_iff_eq_neg.2 (dualityMap1_eq_neg_explicitDualityPairing11 G C A x
      S.explicitDiscreteSplittingClass), hx, hφ, neg_neg]

end DualitySurjectivity

end DiscreteShortExact

end TauCeti.ContCohomology
