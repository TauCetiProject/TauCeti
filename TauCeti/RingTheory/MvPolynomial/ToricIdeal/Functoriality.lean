/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

/-!
# Functoriality of toric presentations

Let `a : ι → M` and `b : κ → N` be two families of exponents. To express a homomorphism
`f : M →+ N` in polynomial coordinates, choose for each `i` an exponent vector `u i` expressing
`f (a i)` as a sum of the `b j`. Substitution of `X^(u i)` for `X i` takes relations among the
`a i` to relations among the `b j`. For generating families the induced map on the quotients
is exactly the map of semigroup algebras induced by `f`, independently of the choices of `u`.
-/

public section

open AddMonoidAlgebra MvPolynomial

namespace TauCeti

variable {ι κ M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
  {a : ι → M} {b : κ → N} (f : M →+ N) (u : ι → κ →₀ ℕ)
  (hu : ∀ i, Finsupp.linearCombination ℕ b (u i) = f (a i))

section CommSemiring

variable (R : Type*) [CommSemiring R]

include hu in
/-- Evaluating a monomial substitution at the target exponents is the same as pushing
the original evaluation forward along the exponent homomorphism. -/
theorem aeval_single_comp_aeval_monomial :
    (aeval (fun j ↦ single (b j) (1 : R))).comp (aeval fun i ↦ monomial (u i) (1 : R)) =
      (mapDomainAlgHom R R f).comp (aeval fun i ↦ single (a i) (1 : R)) :=
  MvPolynomial.algHom_ext fun i ↦ by simp [hu]

include hu in
/-- A monomial substitution lifting `f` sends the source toric ideal into the target one. -/
theorem toricIdeal_le_comap_aeval_monomial :
    toricIdeal R a ≤ (toricIdeal R b).comap
      (aeval (R := R) fun i ↦ monomial (u i) (1 : R)) := by
  intro p hp
  rw [Ideal.mem_comap, AlgHom.coe_toRingHom, mem_toricIdeal_iff, ← AlgHom.comp_apply,
    aeval_single_comp_aeval_monomial f u hu, AlgHom.comp_apply, mem_toricIdeal_iff.mp hp, map_zero]

end CommSemiring

variable (R : Type*) [CommRing R]

include hu in
/-- Under the binomial presentations, the map induced by monomial substitution on the
quotient rings agrees with the algebra map induced by `f` on the semigroup algebras. -/
theorem quotientToricIdealAlgEquiv_comp_quotientMapₐ
    (ha : AddSubmonoid.closure (Set.range a) = ⊤)
    (hb : AddSubmonoid.closure (Set.range b) = ⊤) :
    (quotientToricIdealAlgEquiv R hb).toAlgHom.comp
        (Ideal.quotientMapₐ (toricIdeal R b) (aeval fun i ↦ monomial (u i) (1 : R))
          (toricIdeal_le_comap_aeval_monomial f u hu R)) =
      (mapDomainAlgHom R R f).comp (quotientToricIdealAlgEquiv R ha).toAlgHom := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [AlgHom.comp_apply, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
    AlgEquiv.coe_toAlgHom, quotientToricIdealAlgEquiv_mk]
  exact DFunLike.congr_fun (aeval_single_comp_aeval_monomial f u hu R) p

end TauCeti
