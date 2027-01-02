/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.Comparison
public import TauCeti.RingTheory.TensorProduct.ModNatCast
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Crystalline comparison modulo powers of p

Reduction of the termwise comparison identifies the PD envelope modulo
`p^n` with the ordinary tensor product of the two reduced factors over the
reduced base. We compute the isomorphism on pure tensors.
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
  (he : J.map (algebraMap R A) = crystallineRelations p I) (n : ℕ)

local notation "S" => A ⊗[R] B
local notation "C" => AdicCompletion (Ideal.span {(p : S)}) S
local notation "ι" => algebraMap S C
local notation "D" => Completion p I
local notation "M" X => Ideal.span {((p ^ n : ℕ) : X)}
local notation "L" X => X ⧸ M X
local notation "q" X => Ideal.Quotient.mk (M X)
local notation "r" X => Ideal.quotientMap (M X) (algebraMap R X) Ideal.span_natCast_le_comap

omit [Fact p.Prime] [DeltaRing p R] [DeltaRing p A] [DeltaRing p B] [Algebra ℤ_[p] A] in
private theorem pow_le : Ideal.span {(p : S)} ^ n ≤ M S := by
  rw [Ideal.span_singleton_pow, Nat.cast_pow]

/-- The comparison at finite level. -/
def pdComparisonMod :
    letI := (r A).toAlgebra
    letI := (r B).toAlgebra
    (L A) ⊗[L R] (L B) ≃+* L D := by
  letI := (r A).toAlgebra
  letI := (r B).toAlgebra
  let e := h.pdComparison hp ha hr hf he
  exact (Algebra.TensorProduct.modNatCastEquiv R A B (p ^ n)).toRingEquiv.trans <|
    (RingEquiv.ofBijective _
      (AdicCompletion.quotientMap_algebraMap_bijective_of_pow_le
        (Submodule.fg_span_singleton _) (pow_le (R := R) (A := A) (B := B) (p := p) n))).trans <|
      Ideal.quotientEquiv ((M S).map (ι)) (M D) e.toRingEquiv (by
        rw [Ideal.map_map, Ideal.map_span_natCast])

/-- Formula on the classes of pure tensors. -/
theorem pdComparisonMod_tmul (a : A) (b : B) :
    letI := (r A).toAlgebra
    letI := (r B).toAlgebra
    h.pdComparisonMod hp ha hr hf he n ((q A) a ⊗ₜ[L R] (q B) b) =
      (q D) (algebraMap A D a * h.toPDEnvelope hp ha hr hf he b) := by
  let := (r A).toAlgebra
  let := (r B).toAlgebra
  rw [pdComparisonMod, RingEquiv.trans_apply, RingEquiv.trans_apply,
    AlgEquiv.coe_toRingEquiv,
    Algebra.TensorProduct.modNatCastEquiv_tmul, RingEquiv.ofBijective_apply,
    Ideal.quotientMap_mk, Ideal.quotientEquiv_mk, ← pdComparison_tmul]
  rfl

end TauCeti.Prism.IsEnvelope
