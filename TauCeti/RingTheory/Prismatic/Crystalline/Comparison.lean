/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.BaseChange
public import TauCeti.RingTheory.Prismatic.Crystalline.PDEnvelope

/-!
# Termwise comparison by base change of the relations

Let `B` be the prismatic envelope of `(R,J)`, with `p ∈ J`. Suppose a delta map
`R → A` flat modulo `p` carries the relations to `(p) + φ(I)A`. Then the completed
tensor product of `B` with `A` over `R` is the completed rational PD envelope of
`I` in `A`. The comparison identifies the delta structures. Before completion,
the comparison sends a pure tensor to the product of the two structure maps.
-/

public noncomputable section

open TensorProduct

namespace TauCeti.Prism.IsEnvelope

open DeltaRing periodPDEnvelopeOfIdeal

universe u v w

variable {p : ℕ} [Fact p.Prime] {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [DeltaRing p R] [DeltaRing p A] [DeltaRing p B] [Algebra ℤ_[p] A]
  {J : Ideal R} {Q : Prism p B} {I : Ideal A}
  (h : IsEnvelope.{u, w, max v w} J Q) (hp : (p : R) ∈ J)
  (ha : IsDeltaMap p (algebraMap R A)) (hr : IsRegular (p : A))
  (hf : (Ideal.quotientMap (Ideal.span {(p : A)}) (algebraMap R A)
    Ideal.span_natCast_le_comap).Flat)
  (he : J.map (algebraMap R A) = crystallineRelations p I)

local notation "S" => A ⊗[R] B
local notation "C" => AdicCompletion (Ideal.span {(p : S)}) S
local notation "ι" => algebraMap S C
local notation "D" => Completion p I

include he in
omit [DeltaRing p R] in
private theorem isEnvelope_map :
    IsEnvelope.{v, v, max v w} (J.map (algebraMap R A)) (Completion.prism p I) := by
  rw [he]
  exact Completion.isEnvelope p I

/-- The isomorphism to the completed divided power envelope. -/
def pdComparison : C ≃ₐ[A] D :=
  letI := tensorProduct p ha h.isDeltaMap
  letI := adicCompletion (Ideal.mem_span_singleton_self (p : S))
  (h.completedTensorProduct hp ha hr hf).algEquiv (isEnvelope_map he)

/-- The comparison respects the delta operations. -/
theorem isDeltaMap_pdComparison :
    letI := tensorProduct p ha h.isDeltaMap
    letI := adicCompletion (Ideal.mem_span_singleton_self (p : S))
    IsDeltaMap p (h.pdComparison hp ha hr hf he : C →+* D) :=
  letI := tensorProduct p ha h.isDeltaMap
  letI := adicCompletion (Ideal.mem_span_singleton_self (p : S))
  (h.completedTensorProduct hp ha hr hf).isDeltaMap_algEquiv (isEnvelope_map he)

/-- The map on the original prismatic envelope. -/
def toPDEnvelope : B →+* D :=
  (h.pdComparison hp ha hr hf he : C →+* D).comp
    ((ι).comp Algebra.TensorProduct.includeRight.toRingHom)

theorem isDeltaMap_toPDEnvelope : IsDeltaMap p (h.toPDEnvelope hp ha hr hf he) := by
  let := tensorProduct p ha h.isDeltaMap
  let := adicCompletion (Ideal.mem_span_singleton_self (p : S))
  rw [toPDEnvelope]
  exact (h.isDeltaMap_pdComparison hp ha hr hf he).comp
    ((isDeltaMap_algebraMap_adicCompletion (Ideal.mem_span_singleton_self (p : S))).comp
      (isDeltaMap_includeRight_tensorProduct ha h.isDeltaMap))

theorem toPDEnvelope_comp_algebraMap :
    (h.toPDEnvelope hp ha hr hf he).comp (algebraMap R B) =
      (algebraMap A D).comp (algebraMap R A) := by
  rw [toPDEnvelope, RingHom.comp_assoc, RingHom.comp_assoc,
    ← Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap, ← RingHom.comp_assoc _ _ (ι)]
  have hl : (ι).comp Algebra.TensorProduct.includeLeftRingHom = algebraMap A C := by
    rw [IsScalarTower.algebraMap_eq A S C, Algebra.TensorProduct.algebraMap_def,
      Algebra.algebraMap_self, RingHom.comp_id]
  rw [hl, ← RingHom.comp_assoc]
  exact congrArg (fun f : A →+* D ↦ f.comp (algebraMap R A))
    (RingHom.ext (h.pdComparison hp ha hr hf he).commutes)

theorem pdComparison_tmul (a : A) (b : B) :
    h.pdComparison hp ha hr hf he ((ι) (a ⊗ₜ[R] b)) =
      algebraMap A D a * h.toPDEnvelope hp ha hr hf he b := by
  have heq : a ⊗ₜ[R] b = algebraMap A S a *
      Algebra.TensorProduct.includeRight.toRingHom b := by
    change _ = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [heq, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  rw [toPDEnvelope, RingHom.comp_apply, RingHom.comp_apply]
  rfl

end TauCeti.Prism.IsEnvelope
