/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.RingTheory.SimpleModule.Socle
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.Algebra.Module.Dual.ProjectiveInjective
import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Principal idempotent ideals with a common socle generator

Suppose the left ideal `Ae` and the right ideal `fA` have socles spanned over the
ground field by the same element `z`. Multiplication followed by a linear functional
detecting `z` pairs these ideals perfectly. This identifies `Ae` with the dual of the
projective right module `fA`, proving injectivity of `Ae`. The equivalence `E` is
linear over the field. Associativity gives `E (a • x) y = E x (op a • y)`, the
compatibility with the left action on the dual by precomposition.

It suffices that `fA` be finite-dimensional and every nonzero submodule of `Ae`
contain a simple submodule, as holds in particular for finite-dimensional algebras.
-/

public section

open MulOpposite TauCeti

namespace IsIdempotentElem

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
  {e f z : A} [IsAtomic (Submodule A (Ideal.span {e}))]
  [FiniteDimensional k (Ideal.span {op f})]
  (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
  (hP : ((socle A (Ideal.span {e})).map (Ideal.span {e}).subtype).restrictScalars k =
    Submodule.span k {z})
  (hQ : ((socle Aᵐᵒᵖ (Ideal.span {op f})).map (Ideal.span {op f}).subtype).restrictScalars k =
    Submodule.span k {op z})

/-- Suppose every nonzero submodule of `Ae` contains a simple submodule and
`fA` is finite-dimensional over `k`. If the socles of these idempotent ideals
are both spanned by `z` over `k` and `ℓ z = 0 → z = 0`, then the pairing
`(x, y) ↦ ℓ (y * x)` identifies `Ae` with the dual of `fA` over `k`. -/
noncomputable def spanSingletonEquivDualOfSocleEqSpan (ℓ : Module.Dual k A)
    (hℓ : ℓ z = 0 → z = 0) :
    (Ideal.span {e}) ≃ₗ[k] Module.Dual k (Ideal.span {op f}) := by
  let P := Ideal.span {e}
  let Q := Ideal.span {op f}
  let B : P →ₗ[k] Q →ₗ[k] k := ((LinearMap.mul k A).compr₂ ℓ).flip.compl₁₂
    (P.subtype.restrictScalars k)
    ((opLinearEquiv k).symm.toLinearMap ∘ₗ Q.subtype.restrictScalars k)
  have hB (x : P) (y : Q) : B x y = ℓ (y.val.unop * x.val) := by simp [B]
  have : IsArtinian Aᵐᵒᵖ Q := isArtinian_of_tower k inferInstance
  have : B.IsPerfPair := by
    apply LinearMap.IsPerfPair.of_injective'
    · refine (injective_iff_map_eq_zero B).mpr fun x hx ↦ ?_
      by_contra hx0
      obtain ⟨a, ha, hz⟩ := exists_smul_eq_of_socle_le_span hP.le hx0
      rw [smul_eq_mul] at ha
      have hzQ : op z ∈ Q := Q.map_subtype_le (socle Aᵐᵒᵖ Q)
        (hQ.ge (Submodule.mem_span_singleton_self _))
      have hfz : f * z = z := congrArg unop ((mem_span_singleton_iff_mul_eq_self hf.op).mp hzQ)
      refine hz (hℓ ?_)
      simpa only [hB, unop_mul, unop_op, mul_assoc, ha, hfz, LinearMap.zero_apply] using
        LinearMap.congr_fun hx ⟨op a * op f, Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩⟩
    · refine (injective_iff_map_eq_zero B.flip).mpr fun y hy ↦ ?_
      by_contra hy0
      obtain ⟨a, ha, hz⟩ := exists_smul_eq_of_socle_le_span hQ.le hy0
      rw [smul_eq_mul] at ha
      have hzP : z ∈ P := P.map_subtype_le (socle A P)
        (hP.ge (Submodule.mem_span_singleton_self _))
      have hze := (mem_span_singleton_iff_mul_eq_self he).mp hzP
      refine (op_ne_zero_iff z).mp hz (hℓ ?_)
      simpa only [LinearMap.flip_apply, hB, ← mul_assoc, ← unop_mul, ha, unop_op, hze,
        LinearMap.zero_apply] using
        LinearMap.congr_fun hy ⟨a.unop * e, Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩⟩
  exact B.toPerfPair

@[simp]
theorem spanSingletonEquivDualOfSocleEqSpan_apply (ℓ : Module.Dual k A)
    (hℓ : ℓ z = 0 → z = 0) (x : Ideal.span {e}) (y : Ideal.span {op f}) :
    he.spanSingletonEquivDualOfSocleEqSpan hf hP hQ ℓ hℓ x y = ℓ (y.val.unop * x.val) := by
  simp only [spanSingletonEquivDualOfSocleEqSpan, LinearMap.toPerfPair_apply,
    LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.compr₂_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
    coe_opLinearEquiv_symm_toLinearMap, LinearMap.mul_apply']

/-- The equivalence intertwines left multiplication on `Ae` with precomposition by
right multiplication on `fA`. -/
theorem spanSingletonEquivDualOfSocleEqSpan_smul_apply (ℓ : Module.Dual k A)
    (hℓ : ℓ z = 0 → z = 0) (a : A) (x : Ideal.span {e}) (y : Ideal.span {op f}) :
    he.spanSingletonEquivDualOfSocleEqSpan hf hP hQ ℓ hℓ (a • x) y =
      he.spanSingletonEquivDualOfSocleEqSpan hf hP hQ ℓ hℓ x (op a • y) := by
  simp [mul_assoc]

include he hf hP hQ in
/-- Suppose every nonzero submodule of `Ae` contains a simple submodule and
`fA` is finite-dimensional over `k`. If the socles of these idempotent ideals
are both spanned by the same element over `k`, then `Ae` is injective. -/
theorem injective_span_singleton_of_socle_eq_span : Module.Injective A (Ideal.span {e}) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual k A, ℓ z = 0 → z = 0 := by
    by_cases hz : z = 0
    · exact ⟨0, fun _ ↦ hz⟩
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero k hz
    exact ⟨ℓ, fun h ↦ (hℓ h).elim⟩
  have := hf.op.projective_span_singleton
  exact (he.spanSingletonEquivDualOfSocleEqSpan hf hP hQ ℓ hℓ).moduleInjective_of_dual_projective
    (he.spanSingletonEquivDualOfSocleEqSpan_smul_apply hf hP hQ ℓ hℓ)

end IsIdempotentElem
