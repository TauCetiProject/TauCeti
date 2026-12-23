/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Bockstein.Rational
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CarryCocycle
public import Mathlib.Topology.Instances.ZMod

/-!
# The connecting class of a character is its carry class

Let `G` be a topological group and `χ : G → ℚ/ℤ` a character with open kernel. All coefficients
in this introduction have the trivial action. The character is a class in `H¹(G, ℚ/ℤ)`, and the
two sequences

```text
0 → ℤ → ℚ → ℚ/ℤ → 0,      0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0
```

(in the second one the maps are `k ↦ k / n` and multiplication by `n`) have connecting maps that
send it to classes in `H²(G, ℤ)` and `H²(G, ℤ/n)`. This file proves that both are the class of
the carry cocycle `(g, h) ↦ χ'(g) + χ'(h) - χ'(gh)` of `χ`, where `χ'(g) ∈ [0, 1)` represents
`χ(g)`. There is no sign: with the differential `(d¹ f)(g, h) = g • f h - f (gh) + f g`, the
carry cocycle is the coboundary of the lift `χ'` of `χ`, respectively of the lift `χ' / n`.

Both cases follow from one statement on a short exact sequence `0 → A → B → C → 0` whose third
term is a discrete model of `ℚ/ℤ`, with a lift `ℚ → B` of the reduction `ℚ → ℚ/ℤ`
(`TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_characterCocycle`).

For a finite group and the coefficients `ℤ`, the same computation in Tate cohomology is
`TauCeti.TateCohomology.characterConnectingClass_eq_H2π`.

The topology of `AddCircle (1 : ℚ)` is not discrete. So `ℚ/ℤ` is a discrete module `C` with an
additive equivalence to `AddCircle (1 : ℚ)`, as in the file on rational dimension shifting.

## Main definitions

* `TauCeti.ContCohomology.characterCocycle`: a character with open kernel as a continuous
  `1`-cocycle.
* `TauCeti.ContCohomology.zmodRatCircleShortExact`: the sequence `0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0`.

## Main results

* `TauCeti.ContCohomology.explicitDelta1_rationalIntegralShortExact_characterCocycle`: the
  connecting map of `0 → ℤ → ℚ → ℚ/ℤ → 0` sends `χ` to the carry class of `χ` and `1 ∈ ℤ`.
* `TauCeti.ContCohomology.explicitDelta1_zmodRatCircleShortExact_characterCocycle`: the
  connecting map of `0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0` sends `χ` to the carry class of `χ` and `1 ∈ ℤ/n`.

## References

* J.-P. Serre, *Local Fields*, Chapter XIV, §1.
-/

public section

noncomputable section

namespace TauCeti.ContCohomology

universe u v vA vB

section Character

variable {G : Type u} [Group G] [TopologicalSpace G]
  {C : Type v} [AddCommGroup C] [TopologicalSpace C]

section Cocycle

variable [IsTopologicalAddGroup C] [DistribSMul G C]
  (e : C ≃+ AddCircle (1 : ℚ)) (hC : ∀ (g : G) (x : C), g • x = x)

/-- A character `χ : G → ℚ/ℤ` with open kernel as a continuous `1`-cocycle with values in a
topological group `C` isomorphic to `ℚ/ℤ`, with trivial action. The topology of `C` is arbitrary,
because `χ` is locally constant. -/
def characterCocycle [SeparatelyContinuousMul G] (χ : Additive G →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive G))) : Z1 G C :=
  (Z1EquivOfSmulEqSelf hC).symm <| .ofMul
    { AddMonoidHom.toMultiplicativeRight (e.symm.toAddMonoidHom.comp χ) with
      continuous_toFun := (((χ.isLocallyConstant_of_isOpen_ker hχ).comp_continuous
        continuous_ofMul).comp fun x ↦ Multiplicative.ofAdd (e.symm x)).continuous }

/-- The value of the cocycle of `χ` at `g` is `χ(g)`, read in the model of `ℚ/ℤ`. -/
@[simp]
theorem characterCocycle_apply [SeparatelyContinuousMul G] (χ : Additive G →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive G))) (g : G) :
    (characterCocycle e hC χ hχ : G → C) g = e.symm (χ (.ofMul g)) :=
  Z1EquivOfSmulEqSelf_symm_apply hC _ g

end Cocycle

variable [ContinuousMul G] [DiscreteTopology C] [DistribMulAction G C] [ContinuousSMul G C]
  (e : C ≃+ AddCircle (1 : ℚ)) (hC : ∀ (g : G) (x : C), g • x = x)
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G B] [ContinuousSMul G B]

/-- **The connecting class of a character is a carry class.** Let `0 → A → B → C → 0` be a short
exact sequence of discrete `G`-modules, where `C` is a model of `ℚ/ℤ` with trivial action. Let
`q : ℚ → B` be a homomorphism with invariant values that lifts the reduction `ℚ → ℚ/ℤ`, and let
`a ∈ A^G` be the invariant with image `q 1`. Then the connecting map sends the class of a
character `χ` to the class of the carry cocycle of `χ` and `a`. -/
theorem DiscreteShortExact.explicitDelta1_characterCocycle (S : DiscreteShortExact G A B C)
    (q : ℚ →+ B) (hq : ∀ x : ℚ, S.proj (q x) = e.symm (x : AddCircle (1 : ℚ)))
    (hqG : ∀ (g : G) (x : ℚ), g • q x = q x) (a : H0 G A) (ha : S.incl a = q 1)
    (χ : Additive G →+ AddCircle (1 : ℚ)) (hχ : IsOpen (χ.ker : Set (Additive G))) :
    S.explicitDelta1 (characterCocycle e hC χ hχ : H1 G C) =
      (characterCarryCocycle χ hχ a : H2 G A) := by
  -- The lift of `χ` to `B` is `g ↦ q (χ' g)`, with `χ' g ∈ [0, 1)` the representative of `χ g`.
  refine S.explicitDelta1_apply (characterCocycle e hC χ hχ)
    (e := fun g ↦ q (AddCircle.equivIco 1 0 (χ (.ofMul g))))
    (((χ.isLocallyConstant_of_isOpen_ker hχ).comp_continuous continuous_ofMul).comp
      fun x ↦ q (AddCircle.equivIco 1 0 x)).continuous
    (fun g ↦ (hq _).trans ((congrArg e.symm AddCircle.coe_equivIco).trans
      (characterCocycle_apply e hC χ hχ g).symm))
    (a := characterCarryCocycle χ hχ a) fun g h ↦ ?_
  simp only [characterCarryCocycle_apply, map_zsmul, ha, hqG]
  rw [← map_zsmul q, ← map_sub q, ← map_add q, zsmul_one, intCast_characterCarry]
  congr 1
  ring

end Character

section Integral

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [DistribMulAction G (ULift.{u} ℤ)] [ContinuousSMul G (ULift.{u} ℤ)]
  [DistribMulAction G (ULift.{u} ℚ)] [TopologicalSpace (ULift.{u} ℚ)]
  [DiscreteTopology (ULift.{u} ℚ)] [ContinuousSMul G (ULift.{u} ℚ)]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  [DistribMulAction G C] [ContinuousSMul G C]
  (e : C ≃+ AddCircle (1 : ℚ))
  (hℤ : ∀ (g : G) (x : ULift.{u} ℤ), g • x = x)
  (hℚ : ∀ (g : G) (x : ULift.{u} ℚ), g • x = x)
  (hC : ∀ (g : G) (x : C), g • x = x)

/-- The connecting map `H¹(G, ℚ/ℤ) → H²(G, ℤ)` of `0 → ℤ → ℚ → ℚ/ℤ → 0` sends a character to the
class of its carry cocycle at `1 ∈ ℤ`. -/
theorem explicitDelta1_rationalIntegralShortExact_characterCocycle
    (χ : Additive G →+ AddCircle (1 : ℚ)) (hχ : IsOpen (χ.ker : Set (Additive G))) :
    (rationalIntegralShortExact G C e hℤ hℚ hC).explicitDelta1
        (characterCocycle e hC χ hχ : H1 G C) =
      (characterCarryCocycle χ hχ
        ⟨ULift.up 1, (FixedPoints.mem_addSubgroup G _ _).2 fun g ↦ hℤ g _⟩ :
          H2 G (ULift.{u} ℤ)) :=
  (rationalIntegralShortExact G C e hℤ hℚ hC).explicitDelta1_characterCocycle e hC
    (AddEquiv.ulift.symm : ℚ ≃+ ULift.{u} ℚ).toAddMonoidHom
    (fun x ↦ rationalIntegralShortExact_proj_apply G C e hℤ hℚ hC (ULift.up x))
    (fun g _ ↦ hℚ g _) _
    ((rationalIntegralShortExact_incl_apply G C e hℤ hℚ hC _).trans
      (congrArg ULift.up Int.cast_one)) χ hχ

end Integral

section ZMod

variable (G : Type u) [Monoid G]
  (C : Type v) [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (e : C ≃+ AddCircle (1 : ℚ)) (n : ℕ) [NeZero n] [DistribMulAction G (ZMod n)]
  (hZ : ∀ (g : G) (x : ZMod n), g • x = x) (hC : ∀ (g : G) (x : C), g • x = x)

/-- The discrete trivial coefficient sequence `0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0`, with a supplied model
of `ℚ/ℤ`: the inclusion is `k ↦ k / n`, and the projection is multiplication by `n`. -/
def zmodRatCircleShortExact : DiscreteShortExact G (ZMod n) C C where
  incl := e.symm.toAddMonoidHom.comp (ZMod.toRatAddCircle n)
  proj := nsmulAddMonoidHom n
  incl_equivariant g x := by rw [hZ, hC]
  proj_equivariant g x := by rw [hC, hC]
  incl_injective := e.symm.injective.comp (ZMod.toRatAddCircle_injective n)
  proj_surjective c := by
    obtain ⟨x, hx⟩ := IsDivisibleBy.surjective_smul (AddCircle (1 : ℚ)) ℕ (NeZero.ne n) (e c)
    refine ⟨e.symm x, ?_⟩
    rw [nsmulAddMonoidHom_apply, ← map_nsmul, AddEquiv.symm_apply_eq]
    exact hx
  exact c := by
    rw [nsmulAddMonoidHom_apply, ← e.map_eq_zero_iff, map_nsmul,
      ← AddSubgroup.torsionBy.nsmul_iff, ← ZMod.toRatAddCircle_range, AddMonoidHom.mem_range]
    exact exists_congr fun _ ↦ e.symm_apply_eq.symm

/-- The inclusion of the sequence `0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0` is `k ↦ k / n`. -/
@[simp]
theorem zmodRatCircleShortExact_incl_apply (k : ZMod n) :
    (zmodRatCircleShortExact G C e n hZ hC).incl k = e.symm (ZMod.toRatAddCircle n k) :=
  (rfl)

/-- The projection of the sequence `0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0` is multiplication by `n`. -/
@[simp]
theorem zmodRatCircleShortExact_proj_apply (c : C) :
    (zmodRatCircleShortExact G C e n hZ hC).proj c = n • c :=
  (rfl)

end ZMod

section ZModConnecting

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {C : Type v} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  [ContinuousSMul G C] (e : C ≃+ AddCircle (1 : ℚ)) {n : ℕ} [NeZero n]
  [DistribMulAction G (ZMod n)] [ContinuousSMul G (ZMod n)]
  (hZ : ∀ (g : G) (x : ZMod n), g • x = x) (hC : ∀ (g : G) (x : C), g • x = x)

/-- The connecting map `H¹(G, ℚ/ℤ) → H²(G, ℤ/n)` of `0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0` sends a character to
the class of its carry cocycle at `1 ∈ ℤ/n`. -/
theorem explicitDelta1_zmodRatCircleShortExact_characterCocycle
    (χ : Additive G →+ AddCircle (1 : ℚ)) (hχ : IsOpen (χ.ker : Set (Additive G))) :
    (zmodRatCircleShortExact G C e n hZ hC).explicitDelta1
        (characterCocycle e hC χ hχ : H1 G C) =
      (characterCarryCocycle χ hχ
        ⟨1, (FixedPoints.mem_addSubgroup G _ _).2 fun g ↦ hZ g 1⟩ : H2 G (ZMod n)) := by
  -- The lift of `ℚ → ℚ/ℤ` along multiplication by `n` is `x ↦ x / n`.
  refine (zmodRatCircleShortExact G C e n hZ hC).explicitDelta1_characterCocycle e hC
    (e.symm.toAddMonoidHom.comp ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
      (AddMonoidHom.mulRight (n : ℚ)⁻¹))) (fun x ↦ ?_) (fun g _ ↦ hC g _) _ ?_ χ hχ
  · have h : n • ((x * (n : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) = (x : AddCircle (1 : ℚ)) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_left_comm,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), mul_one]
    exact (zmodRatCircleShortExact_proj_apply G C e n hZ hC _).trans
      ((map_nsmul e.symm n ((x * (n : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ))).symm.trans
        (congrArg e.symm h))
  · have h : ZMod.toRatAddCircle n 1 = ((1 * (n : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
      rw [ZMod.toRatAddCircle_one, one_div, one_mul]
    exact (zmodRatCircleShortExact_incl_apply G C e n hZ hC 1).trans (congrArg e.symm h)

end ZModConnecting

end TauCeti.ContCohomology
