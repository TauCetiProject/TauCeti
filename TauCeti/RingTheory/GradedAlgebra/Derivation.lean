/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
import TauCeti.Algebra.DirectSum.Internal
import Mathlib.Tactic.Ring

/-!
# Grading derivations

An additive weight on the grading monoid of an internally graded commutative algebra defines a
derivation that multiplies each homogeneous element by its weight. Integer normal weights give the
degree derivations used to exponentiate function walls in scattering diagrams.


References: T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
Example 2.1(i), [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5); M. Gross, P. Hacking,
S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*, §1.1,
[arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2); M. Carl, M. Pumperla, and B. Siebert,
*A tropical view on Landau–Ginzburg models*,
[arXiv:2205.07753v2](https://arxiv.org/abs/2205.07753v2).

Adapted from `Mei/RingTheory/Derivation/Grading.lean` and `Mei/RingTheory/Derivation/Exp.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti.GradedAlgebra

open _root_.DirectSum

variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι]
  [CommSemiring R] [CommSemiring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]
  {S : Type*} [Semiring S] [Module S A] [SMulCommClass R S A]

private def gradingLinearMap (φ : ι →+ S) : A →ₗ[R] A :=
  (DirectSum.toModule R ι A fun i => φ i • (𝒜 i).subtype).comp
    (decomposeLinearEquiv 𝒜).toLinearMap

private theorem gradingLinearMap_apply (φ : ι →+ S) {i : ι} {a : A}
    (ha : a ∈ 𝒜 i) : gradingLinearMap 𝒜 φ a = φ i • a := by
  simp [gradingLinearMap, decomposeLinearEquiv_apply, decompose_of_mem 𝒜 ha, ← lof_eq_of R]

variable [IsScalarTower S A A]

/-- The derivation multiplying degree `i` by the additive weight `φ i`. -/
def gradingDerivation (φ : ι →+ S) : Derivation R A A where
  __ := gradingLinearMap 𝒜 φ
  map_one_eq_zero' := by
    rw [gradingLinearMap_apply 𝒜 φ SetLike.GradedOne.one_mem]
    simp
  leibniz' a b := by
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous i a =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous j b =>
        rw [gradingLinearMap_apply 𝒜 φ (SetLike.GradedMul.mul_mem a.property b.property),
          gradingLinearMap_apply 𝒜 φ a.property, gradingLinearMap_apply 𝒜 φ b.property]
        simp only [map_add, add_smul, smul_eq_mul, mul_smul_comm]
        ac_rfl
      | add b c hb hc => simp only [mul_add, map_add, hb, hc, smul_eq_mul]; ring
    | add a b ha hb => simp only [add_mul, map_add, ha, hb, smul_eq_mul]; ring

/-- On a homogeneous element the grading derivation is scalar multiplication by its weight. -/
theorem gradingDerivation_apply_of_mem (φ : ι →+ S) {i : ι} {a : A}
    (ha : a ∈ 𝒜 i) : gradingDerivation 𝒜 φ a = φ i • a :=
  gradingLinearMap_apply 𝒜 φ ha

/-- The grading derivation on a homogeneous element with degree in its type. -/
@[simp]
theorem gradingDerivation_apply (φ : ι →+ S) {i : ι} (a : 𝒜 i) :
    gradingDerivation 𝒜 φ a = φ i • (a : A) :=
  gradingDerivation_apply_of_mem 𝒜 φ a.property

/-- The grading derivation preserves each homogeneous component. -/
theorem gradingDerivation_mem [SMul S R] [IsScalarTower S R A]
    (φ : ι →+ S) {i : ι} {a : A} (ha : a ∈ 𝒜 i) : gradingDerivation 𝒜 φ a ∈ 𝒜 i := by
  rw [gradingDerivation_apply_of_mem 𝒜 φ ha]
  exact (𝒜 i).smul_of_tower_mem _ ha

/-- If the weights act through the coefficient ring, the grading derivation multiplies each
component by its own weight. -/
@[simp] theorem decompose_gradingDerivation [SMul S R] [IsScalarTower S R A]
    (φ : ι →+ S) (a : A) (i : ι) :
    (decompose 𝒜 (gradingDerivation 𝒜 φ a) i : A) = φ i • (decompose 𝒜 a i : A) := by
  exact (TauCeti.DirectSum.map_decompose_restrict 𝒜 𝒜 (gradingDerivation 𝒜 φ)
    (fun _ _ ↦ gradingDerivation_mem 𝒜 φ) i a).symm.trans
    (gradingDerivation_apply 𝒜 φ _)

end TauCeti.GradedAlgebra
