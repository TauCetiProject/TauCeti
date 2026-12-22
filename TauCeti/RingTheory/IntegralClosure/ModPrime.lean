/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Int.Basic

/-!
# Reducing algebraic integers modulo a prime

For a field `k` of characteristic zero and a prime `p`, the ring `integralClosure ℤ k` of algebraic
integers of `k` maps to a field of characteristic `p`
(`TauCeti.exists_ringHom_integralClosure_charP`): it is the residue field of a maximal ideal lying
over `(p)`, which exists because `integralClosure ℤ k` is integral over `ℤ`.
-/

public section

universe u

namespace TauCeti

/-- **Algebraic integers can be reduced modulo every prime**: for a field `k` of characteristic
zero and a prime `p`, the ring of algebraic integers of `k` maps to a field of characteristic
`p`. -/
theorem exists_ringHom_integralClosure_charP (k : Type u) [Field k] [CharZero k] (p : ℕ)
    [hp : Fact p.Prime] :
    ∃ (F : Type u) (_ : Field F) (_ : CharP F p), Nonempty (integralClosure ℤ k →+* F) := by
  let R := integralClosure ℤ k
  have hinj : Function.Injective (algebraMap ℤ R) := FaithfulSMul.algebraMap_injective ℤ R
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.1 hp.out).irreducible
  obtain ⟨M, hM, hMp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R)
    (Ideal.span {(p : ℤ)}) (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hpM : (p : R) ∈ M := by
    have h : (p : ℤ) ∈ M.under ℤ := hMp ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using h
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  refine ⟨R ⧸ M, inferInstance, ?_, ⟨Ideal.Quotient.mk M⟩⟩
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  rw [← map_natCast (Ideal.Quotient.mk M)]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hpM

end TauCeti
