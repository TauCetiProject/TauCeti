/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.TruncatedCompletion
public import TauCeti.RingTheory.Prismatic.NygaardTruncation

/-!
# Quotient of the completed root algebra

A presentation by the completion of a monomial quotient also gives the
presentation in the order used for semiperfectoid rings. Complete the whole
monoid algebra, then quotient by the designated monomial. The equivalence
preserves every root variable.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal AddMonoidAlgebra AdicCompletion

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommMonoid M]
  {φ : A ≃+* A} {d : A} {J : Ideal B} {hJ : algebraMap A B (φ.symm d) ∈ J}
  {I : Ideal A} {p : ℕ} {c : AdicBasis M I B} {x : M}

local notation "R" => A ⧸ span {(d : A)}
local notation "S" => B ⧸ J
local notation "U" => AddMonoidAlgebra R M
local notation "P" => span {(p : U)}
local notation "X" => fun i ↦ AdicCompletion.of P U (of' R M i)

/-- The original twisted coefficient map and all prescribed monomials are preserved
when moving the monomial quotient outside the completion. -/
theorem HasTruncatedPresentation.exists_quotientEquiv
    (h : HasTruncatedPresentation φ J hJ p c x) :
    letI : Algebra R S := (coefficientHom φ J hJ).toAlgebra
    ∃ E : (AdicCompletion P U ⧸ span {(X) x}) ≃ₐ[R] S,
      ∀ i, E (Ideal.Quotient.mk _ ((X) i)) = Ideal.Quotient.mk J (c.b i) := by
  let : Algebra R S := (coefficientHom φ J hJ).toAlgebra
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := Truncated.exists_completionEquiv R x p
  refine ⟨G.trans F, fun i ↦ ?_⟩
  rw [AlgEquiv.trans_apply, hG]
  exact hF i

end TauCeti.Prismatic.Nygaard
