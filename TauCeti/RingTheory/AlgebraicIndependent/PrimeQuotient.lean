/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.KrullDimension.FiniteType
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

/-!
# Prime ideals of domains of transcendence degree one

No finite generation is needed for the following: in a domain of transcendence degree at most one
over a field `k`, the quotient by every nonzero ideal is algebraic over `k`. If `k` is
algebraically closed, the quotient by every nonzero prime ideal is `k`. Over any field,
a unique factorisation domain of transcendence degree at most one is a principal ideal domain.

These facts are used to determine the exponential maps on factorial domains of transcendence
degree two.
-/

public section

open Polynomial

namespace TauCeti

universe u v

section Residue

variable {k : Type u} {B : Type v} [Field k] [CommRing B] [IsDomain B] [Algebra k B]

/-- Let `B` be a domain of transcendence degree at most one over a field `k`. For every nonzero
ideal `P` of `B`, every element of `B / P` is algebraic over `k`. -/
theorem isAlgebraic_quotient_of_trdeg_le_one (hB : Algebra.trdeg k B ≤ 1)
    (P : Ideal B) (hP : P ≠ ⊥) (x : B ⧸ P) : IsAlgebraic k x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  by_cases hx : IsAlgebraic k x
  · exact hx.algHom (Ideal.Quotient.mkₐ k P)
  · have hind : AlgebraicIndependent k ![x] := algebraicIndependent_iff_transcendental.2 hx
    have hcard : Cardinal.lift.{0} (Algebra.trdeg k B) ≤
        Cardinal.lift.{v} (Cardinal.mk (Fin 1)) := by
      simpa using hB
    have htb : IsTranscendenceBasis k ![x] :=
      hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite hcard
    have hp : IsAlgebraic (Algebra.adjoin k (Set.range ![x])) p :=
      htb.isAlgebraic.isAlgebraic p
    obtain ⟨r, hr0, hr⟩ := hp.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hp0)
    have hrange : Set.range ![x] = {x} := by
      ext y
      simp [eq_comm]
    have hrmem : (r : B) ∈ Algebra.adjoin k {x} := hrange ▸ r.property
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hrmem
    obtain ⟨q, hq⟩ := hrmem
    -- Membership in the range means being a value of the homomorphism.
    change aeval x q = (r : B) at hq
    refine ⟨q, ?_, ?_⟩
    · rintro rfl
      apply hr0
      apply Subtype.ext
      simpa using hq.symm
    · have hmem : (r : B) ∈ P := by
        obtain ⟨t, ht⟩ := hr
        -- The structure map of a subalgebra is its inclusion into the ambient ring.
        change (r : B) = p * t at ht
        rw [ht]
        exact P.mul_mem_right t hpP
      have hnat : Ideal.Quotient.mk P (aeval x q) = aeval (Ideal.Quotient.mk P x) q :=
        (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k P) x q).symm
      rw [← hnat, hq]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem

/-- Over an algebraically closed field `k`, the quotient of a domain of transcendence degree at
most one by a nonzero prime ideal consists exactly of the images of `k`. -/
theorem exists_sub_algebraMap_mem_of_trdeg_le_one [IsAlgClosed k] (hB : Algebra.trdeg k B ≤ 1)
    (P : Ideal B) [P.IsPrime] (hP : P ≠ ⊥) (x : B) :
    ∃ c : k, x - algebraMap k B c ∈ P := by
  obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.1
    (isIntegrallyClosedIn_of_isAlgClosed (k := k)) (Ideal.Quotient.mk P x)
    (isAlgebraic_quotient_of_trdeg_le_one hB P hP (Ideal.Quotient.mk P x))
  refine ⟨c, Ideal.Quotient.eq.1 ?_⟩
  exact hc.symm

/-- A unique factorisation domain of transcendence degree at most one over a field
is a principal ideal domain. -/
theorem isPrincipalIdealRing_of_trdeg_le_one [UniqueFactorizationMonoid B]
    (hB : Algebra.trdeg k B ≤ 1) : IsPrincipalIdealRing B :=
  .of_prime_ne_bot fun P hP hP0 ↦ by
    obtain ⟨p, hpP, hp⟩ := hP.exists_mem_prime_of_ne_bot hP0
    have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr
      ((TauCeti.ringKrullDim_le_toENat_trdeg k B).trans
        (WithBot.coe_le_coe.2 (Cardinal.toENat_le_one.2 hB)))
    have hmax := hp.isMaximal_span_singleton
    rw [← hmax.eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).2 hpP)]
    exact ⟨⟨p, rfl⟩⟩

end Residue

end TauCeti

