/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.RingTheory.PrincipalIdealDomain.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.Polynomial.CommonXPower
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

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

private theorem exists_iterated_relation {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (hB : Algebra.trdeg k B ≤ 1) (p x : B) :
    ∃ F : k[X][X], F ≠ 0 ∧ eval₂ (aeval (R := k) x).toRingHom p F = 0 := by
  let Φ : MvPolynomial (Fin 2) k →ₐ[k] B := MvPolynomial.aeval ![p, x]
  have hdep : ¬ Function.Injective Φ := by
    intro hinj
    have h2 := (show AlgebraicIndependent k ![p, x] from hinj).lift_cardinalMk_le_trdeg
    have h3 := h2.trans (Cardinal.lift_le.2 hB)
    simp only [Cardinal.mk_fin, Cardinal.lift_one] at h3
    norm_num at h3
  obtain ⟨m, hm, hm0⟩ : ∃ m, Φ m = 0 ∧ m ≠ 0 := by
    by_contra h
    apply hdep
    intro a b hab
    by_contra hne
    exact h ⟨a - b, by simp [map_sub, hab], sub_ne_zero.2 hne⟩
  -- Rewrite the dependence relation as an iterated polynomial whose outer variable is p.
  let U : MvPolynomial (Fin 2) k →+* k[X][X] :=
    (Polynomial.mapRingHom (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingHom).comp
      (MvPolynomial.finSuccEquiv k 1).toRingHom
  have hU : Function.Injective U :=
    (Polynomial.map_injective _ (MvPolynomial.uniqueAlgEquiv k (Fin 1)).injective).comp
      (MvPolynomial.finSuccEquiv k 1).injective
  let ev : k[X][X] →+* B := eval₂RingHom (aeval (R := k) x).toRingHom p
  have hev : ev.comp U = Φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [U, ev, Φ, MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [U, ev, Φ, MvPolynomial.finSuccEquiv_X_zero]
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        have hx : MvPolynomial.uniqueAlgEquiv k (Fin 1) (MvPolynomial.X 0) = X := by
          rw [MvPolynomial.X, MvPolynomial.uniqueAlgEquiv_monomial]
          simp [← Polynomial.C_mul_X_pow_eq_monomial]
        dsimp only [U, ev, Φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]
        -- Expand the composed ring homomorphisms to their polynomial evaluations.
        change eval₂ (aeval (R := k) x).toRingHom p
          (Polynomial.map (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingHom
            (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X (Fin.succ 0)))) =
          MvPolynomial.aeval ![p, x] (MvPolynomial.X (Fin.succ 0))
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, eval₂_C]
        simp [hx]
  refine ⟨U m, fun h ↦ hm0 (hU (h.trans (map_zero U).symm)), ?_⟩
  have := RingHom.congr_fun hev m
  simpa [ev, hm] using this

section Residue

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B]

/-- Let `B` be a domain of transcendence degree at most one over a field `k`. For every nonzero
ideal `P` of `B`, every element of `B / P` is algebraic over `k`. -/
theorem isAlgebraic_quotient_of_trdeg_le_one (hB : Algebra.trdeg k B ≤ 1)
    (P : Ideal B) (hP : P ≠ ⊥) (x : B ⧸ P) : IsAlgebraic k x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  obtain ⟨F, hF, hF0⟩ := exists_iterated_relation hB p x
  let ev : k[X][X] →+* B := eval₂RingHom (aeval (R := k) x).toRingHom p
  have hev0 : ev F = 0 := hF0
  obtain ⟨n, q, hq, j, hj, hG0⟩ :=
    TauCeti.Polynomial.exists_common_X_pow_factor (Set.univ : Set PUnit.{1}) (fun _ ↦ F)
      ⟨PUnit.unit, Set.mem_univ _, hF⟩
  let G := q j
  have hG : F = X ^ n * G := hq j hj
  have hGev : ev G = 0 := by
    rw [hG, map_mul, map_pow] at hev0
    have : ev X = p := by simp [ev]
    rw [this] at hev0
    exact (mul_eq_zero.1 hev0).resolve_left (pow_ne_zero n hp0)
  refine ⟨G.coeff 0, hG0, ?_⟩
  have hsplit := congrArg ev (X_mul_divX_add G)
  rw [map_add, map_mul, hGev] at hsplit
  have hq := congrArg (Ideal.Quotient.mk P) hsplit
  have hpzero : Ideal.Quotient.mk P p = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hpP
  have hnat : Ideal.Quotient.mk P (aeval x (G.coeff 0)) =
      aeval (Ideal.Quotient.mk P x) (G.coeff 0) := by
    exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k P) x (G.coeff 0)).symm
  simp only [ev, coe_eval₂RingHom, eval₂_X, eval₂_C,
    map_add, map_mul, map_zero, hpzero, zero_mul, zero_add] at hq
  rw [← hnat]
  exact hq

/-- Over an algebraically closed field `k`, the quotient of a domain of transcendence degree at
most one by a nonzero prime ideal consists exactly of the images of `k`. -/
theorem exists_algebraMap_sub_mem_of_trdeg_le_one [IsAlgClosed k] (hB : Algebra.trdeg k B ≤ 1)
    (P : Ideal B) [P.IsPrime] (hP : P ≠ ⊥) (x : B) :
    ∃ c : k, x - algebraMap k B c ∈ P := by
  obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.1
    (isIntegrallyClosedIn_of_isAlgClosed (k := k)) (Ideal.Quotient.mk P x)
    (isAlgebraic_quotient_of_trdeg_le_one hB P hP (Ideal.Quotient.mk P x))
  refine ⟨c, Ideal.Quotient.eq.1 ?_⟩
  exact hc.symm

/-- In a domain of transcendence degree at most one over a field, every
prime element generates a maximal ideal. -/
theorem isMaximal_span_of_prime_of_trdeg_le_one (hB : Algebra.trdeg k B ≤ 1)
    {p : B} (hp : Prime p) : (Ideal.span {p}).IsMaximal := by
  have hprime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  apply Ideal.Quotient.maximal_of_isField
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  have halg := isAlgebraic_quotient_of_trdeg_le_one hB (Ideal.span {p})
    (by simpa using hp.ne_zero) a
  exact (halg.isIntegral.isUnit ha).exists_right_inv

/-- A unique factorisation domain of transcendence degree at most one over a field
is a principal ideal domain. -/
theorem isPrincipalIdealRing_of_trdeg_le_one [UniqueFactorizationMonoid B]
    (hB : Algebra.trdeg k B ≤ 1) : IsPrincipalIdealRing B :=
  isPrincipalIdealRing_of_forall_prime_isMaximal fun _ hp ↦
    isMaximal_span_of_prime_of_trdeg_le_one hB hp

end Residue

end TauCeti

