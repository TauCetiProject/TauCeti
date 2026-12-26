/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SplittingTorsor.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.ZMod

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

When `C` is finitely generated, the pointwise topology on `Hom_pt(C, A)` is discrete, so `[γ]`
transports to a class in `H¹(G, InternalHom G C A)`
(`TauCeti.ContCohomology.DiscreteShortExact.explicitDiscreteSplittingClass`). When `C` is finite,
`δ¹ x` is `TauCeti.ContCohomology.explicitDualityPairing11` evaluated at this class and `x`. When
moreover `A = ℤ/p` for a prime `p` and Tate's degree-one duality map `dualityMap1 G C N` is
surjective for a `G`-module `N` equivariantly isomorphic to `ℤ/p`, a nonzero splitting class forces
`δ¹` to be surjective
(`TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_surjective_of_surjective_dualityMap1`).

## Main definitions

* `TauCeti.ContCohomology.DiscreteShortExact.explicitDiscreteSplittingClass`: the splitting class
  in `H¹(G, InternalHom G C A)` for finitely generated `C`.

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
    have hae : ∀ g h : G,
        S.incl (PointwiseHom.evalPairing (S.splittingCocycle s g) (g • (f : G → C) h)) =
          g • s ((f : G → C) h) - s ((f : G → C) (g * h)) + s ((f : G → C) g) := by
      intro g h
      rw [PointwiseHom.evalPairing_apply, S.incl_splittingCocycle_apply, inv_smul_smul,
        (mem_Z1_iff.1 f.property).2 g h, map_add]
      abel
    exact (S.explicitDelta1_apply f hcont hlift hae).trans
      (explicitCup11_mk G (PointwiseHom G C A) C A PointwiseHom.evalPairing
        PointwiseHom.continuous_evalPairing PointwiseHom.evalPairing_equivariant
        ⟨S.splittingCocycle s, S.splittingCocycle_mem_Z1 s⟩ f).symm

/-- **The explicit splitting class in `H¹(G, InternalHom G C A)`**, for finite `C`:
the image of `TauCeti.ContCohomology.DiscreteShortExact.explicitSplittingClass` under the
identification `Hom_pt(C, A) ≅ InternalHom G C A`. -/
noncomputable def explicitDiscreteSplittingClass [Finite C] [Nonempty S.AddSection] :
    H1 G (InternalHom G C A) :=
  explicitCoeff1Equiv G (PointwiseHom G C A) PointwiseHom.toInternalHom
    (PointwiseHom.internalHomHomeomorph.continuous.congr
      (fun f ↦ PointwiseHom.internalHomHomeomorph_apply f))
    (PointwiseHom.internalHomHomeomorph.symm.continuous.congr
      (fun f ↦ PointwiseHom.internalHomHomeomorph_symm_apply f))
    PointwiseHom.toInternalHom_smul S.explicitSplittingClass

/-- The discrete splitting class is the image of `explicitSplittingClass` under
`PointwiseHom.toInternalHom`. -/
theorem explicitDiscreteSplittingClass_def [Finite C] [Nonempty S.AddSection] :
    S.explicitDiscreteSplittingClass =
      explicitCoeff1Equiv G (PointwiseHom G C A) PointwiseHom.toInternalHom
        (PointwiseHom.internalHomHomeomorph.continuous.congr
          (fun f ↦ PointwiseHom.internalHomHomeomorph_apply f))
        (PointwiseHom.internalHomHomeomorph.symm.continuous.congr
          (fun f ↦ PointwiseHom.internalHomHomeomorph_symm_apply f))
        PointwiseHom.toInternalHom_smul S.explicitSplittingClass :=
  (rfl)

/-- **The explicit discrete splitting class vanishes exactly when the sequence has an equivariant
additive section.** -/
theorem explicitDiscreteSplittingClass_eq_zero_iff [Finite C] [Nonempty S.AddSection] :
    S.explicitDiscreteSplittingClass = 0 ↔
      ∃ s : S.AddSection, ∀ (g : G) (c : C), s (g • c) = g • s c := by
  rw [explicitDiscreteSplittingClass_def, map_eq_zero_iff _ (AddEquiv.injective _),
    S.explicitSplittingClass_eq_zero_iff]

/-- **The explicit connecting map `δ¹` through `explicitDualityPairing11`**, for finite `C`:
`δ¹ x = ⟨[γ], x⟩`. -/
theorem explicitDelta1_eq_explicitDualityPairing11_explicitDiscreteSplittingClass
    [Finite C] [Nonempty S.AddSection] (x : H1 G C) :
    S.explicitDelta1 x =
      explicitDualityPairing11 G C A S.explicitDiscreteSplittingClass x := by
  rw [S.explicitDelta1_eq_explicitCup11_explicitSplittingClass]
  obtain ⟨s⟩ := ‹Nonempty S.AddSection›
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    rw [S.explicitSplittingClass_eq s, explicitDiscreteSplittingClass_def,
      S.explicitSplittingClass_eq s, H1pi, QuotientAddGroup.mk'_apply,
      explicitCoeff1Equiv_mk, explicitCup11_mk, explicitDualityPairing11_mk]
    refine congrArg (H2pi G A) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    refine (PointwiseHom.evalPairing_apply _ _).trans ?_
    refine (PointwiseHom.toInternalHom_apply _ _).symm.trans ?_
    rw [← InternalHom.evalPairing_apply]
    refine congrArg (fun φ ↦ InternalHom.evalPairing G φ (g • (f : G → C) h)) ?_
    exact (cocyclesMap1_apply G (PointwiseHom G C A) G (InternalHom G C A)
      (ContinuousMonoidHom.id G)
      (DistribMulActionHom.toAddMonoidHom
        ({ PointwiseHom.toInternalHom.toAddMonoidHom with
            map_smul' := PointwiseHom.toInternalHom_smul } :
          PointwiseHom G C A →+[G] InternalHom G C A))
      _ _ ⟨S.splittingCocycle s, S.splittingCocycle_mem_Z1 s⟩ g).symm

end CupFormula

section DualitySurjectivity

/-- On a `ZMod p`-vector space (`p` prime), every nonzero vector is sent to any prescribed vector
in another `ZMod p`-vector space by a linear map. -/
private theorem exists_linearMap_apply_eq {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {v : V} (hv : v ≠ 0) (w : W) : ∃ L : V →ₗ[ZMod p] W, L v = w := by
  have hne : ∃ ψ : Module.Dual (ZMod p) V, ψ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod p) v).1 h)
  obtain ⟨ψ, hψ⟩ := hne
  refine ⟨(LinearMap.toSpanSingleton (ZMod p) W ((ψ v)⁻¹ • w)).comp ψ, ?_⟩
  simp [smul_smul, mul_inv_cancel₀ hψ]

/-- On a `p`-torsion abelian group (`p` prime), every nonzero element is sent to any prescribed
element of another `p`-torsion abelian group by some additive homomorphism. -/
private theorem exists_addMonoidHom_apply_eq {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] (hV : ∀ v : V, p • v = 0) (hW : ∀ w : W, p • w = 0)
    {v : V} (hv : v ≠ 0) (w : W) : ∃ φ : V →+ W, φ v = w := by
  let modV : Module (ZMod p) V := AddCommGroup.zmodModule hV
  let modW : Module (ZMod p) W := AddCommGroup.zmodModule hW
  obtain ⟨L, hL⟩ := @exists_linearMap_apply_eq p _ V W _ modV _ modW v hv w
  exact ⟨L.toAddMonoidHom, hL⟩

/-- Naturality of `explicitDualityPairing11` under a continuous equivariant homomorphism in the
target coefficient module. -/
private theorem explicitCoeff2_explicitDualityPairing11 {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {C : Type uC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [ContinuousSMul G C] [Finite C]
    {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [ContinuousSMul G A]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
    [ContinuousSMul G N]
    (f : A →+[G] N)
    (γ : H1 G (InternalHom G C A)) (x : H1 G C) :
    explicitCoeff2 G A f continuous_of_discreteTopology (explicitDualityPairing11 G C A γ x) =
      explicitDualityPairing11 G C N
        (explicitCoeff1 G (InternalHom G C A) (InternalHom.postcomp G f)
          continuous_of_discreteTopology γ) x := by
  induction γ using QuotientAddGroup.induction_on with
  | _ a =>
    induction x using QuotientAddGroup.induction_on with
    | _ b =>
      rw [explicitDualityPairing11_mk, explicitCoeff2_mk, explicitCoeff1_mk,
        explicitDualityPairing11_mk]
      refine congrArg (H2pi G N) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
      refine (cocyclesMap2_apply G A G N (ContinuousMonoidHom.id G)
        (DistribMulActionHom.toAddMonoidHom f) _ _ _ g h).trans ?_
      refine (InternalHom.evalPairing_postcomp (G := G) f (a.val g) (g • b.val h)).symm.trans ?_
      exact congrArg (fun φ ↦ InternalHom.evalPairing G φ (g • b.val h))
        (cocyclesMap1_apply G (InternalHom G C A) G (InternalHom G C N)
          (ContinuousMonoidHom.id G) (DistribMulActionHom.toAddMonoidHom (InternalHom.postcomp G f))
          _ _ a g).symm

/-- **Surjectivity of `δ¹` from degree-one duality.** Let `0 → ℤ/p → B → C → 0` be a short exact
sequence of discrete `G`-modules that splits additively, with `p` prime and `C` finite. Suppose `N`
is a discrete `G`-module equivariantly isomorphic to `ℤ/p` such that Tate's degree-one duality map
`dualityMap1 G C N` is surjective. If the splitting class `[γ] ∈ H¹(G, InternalHom G C (ℤ/p))` is
nonzero, then `δ¹ : H¹(G, C) → H²(G, ℤ/p)` is surjective. -/
theorem explicitDelta1_surjective_of_surjective_dualityMap1 {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
    {B : Type uB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    {C : Type uC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [ContinuousSMul G C] [Finite C]
    [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]
    (S : DiscreteShortExact G (ZMod p) B C) [Nonempty S.AddSection]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
    [ContinuousSMul G N]
    (e : ZMod p ≃+ N) (he : ∀ (g : G) (a : ZMod p), e (g • a) = g • e a)
    (hsurj : Function.Surjective (dualityMap1 G C N))
    (hγ : S.explicitDiscreteSplittingClass ≠ 0) :
    Function.Surjective S.explicitDelta1 := by
  let f : ZMod p →+[G] N :=
    { toFun := e, map_zero' := e.map_zero, map_add' := e.map_add, map_smul' := he }
  have h2_inj : Function.Injective (explicitCoeff2 G (ZMod p) f continuous_of_discreteTopology) :=
    (explicitCoeff2_bijective G (ZMod p) e.bijective).1
  have h1_inj : Function.Injective
      (explicitCoeff1 G (InternalHom G C (ZMod p)) (InternalHom.postcomp G f)
        continuous_of_discreteTopology) :=
    (explicitCoeff1_bijective G (InternalHom G C (ZMod p))
      (InternalHom.postcomp_bijective e.bijective)).1
  have hN : ∀ y : N, p • y = 0 := fun y ↦ by
    obtain ⟨a, rfl⟩ := e.surjective y
    rw [← map_nsmul, show p • a = 0 by simp [nsmul_eq_mul], map_zero]
  have hH1 : ∀ z : H1 G (InternalHom G C N), p • z = 0 := fun z ↦ by
    induction z using QuotientAddGroup.induction_on with
    | _ c =>
      have h0 : p • c = 0 := Subtype.ext (funext fun g ↦ InternalHom.ext
        (AddMonoidHom.ext fun m ↦ hN _))
      exact (map_nsmul (H1pi G (InternalHom G C N)) p c).symm.trans (by rw [h0, map_zero])
  have hH2 : ∀ z : H2 G N, p • z = 0 := fun z ↦ by
    induction z using QuotientAddGroup.induction_on with
    | _ c =>
      have h0 : p • c = 0 := Subtype.ext (funext fun q ↦ hN _)
      exact (map_nsmul (H2pi G N) p c).symm.trans (by rw [h0, map_zero])
  have hv : explicitCoeff1 G (InternalHom G C (ZMod p)) (InternalHom.postcomp G f)
      continuous_of_discreteTopology S.explicitDiscreteSplittingClass ≠ 0 :=
    (map_ne_zero_iff _ h1_inj).2 hγ
  intro w
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_apply_eq hH1 hH2 hv
    (-(explicitCoeff2 G (ZMod p) f continuous_of_discreteTopology w))
  obtain ⟨x, hx⟩ := hsurj φ
  refine ⟨x, h2_inj ?_⟩
  rw [S.explicitDelta1_eq_explicitDualityPairing11_explicitDiscreteSplittingClass x,
    explicitCoeff2_explicitDualityPairing11 f,
    ← neg_neg (explicitDualityPairing11 G C N _ x),
    ← dualityMap1_eq_neg_explicitDualityPairing11, hx, hφ, neg_neg]

end DualitySurjectivity

end DiscreteShortExact

end TauCeti.ContCohomology
