/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import TauCeti.RingTheory.FittingIdeal.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.MonicSpan
import TauCeti.GroupTheory.Index.Exact
import TauCeti.RingTheory.FittingIdeal.Projective.Determinant
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.FittingIdeal.ValuationRing
import TauCeti.RingTheory.Norm.IntegralRestrict
import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.RingTheory.RamificationInertia.Inertia

/-!
# Ideal norms and Fitting ideals

Over an infinite Dedekind domain, the absolute norm of the zeroth Fitting ideal of a finitely
generated module equals its cardinality (`TauCeti.absNorm_fittingIdeal_zero_eq_natCard`).

For a finite torsion-free extension of Dedekind domains the relative norm of an ideal is
the zeroth Fitting ideal of its quotient. If the base ring maps onto the quotient,
the norm equals the contraction. For a prime ideal the residue degree determines the
exponent of the contraction even for inseparable extensions of fraction fields.
Over a polynomial ring over a field,
`Ideal.exists_monic_span_under_and_relNorm_eq_span_pow_inertiaDeg` gives monic generators for
the contraction and the norm of a nonzero prime.
-/

public section

open TauCeti Module
open scoped nonZeroDivisors

/-- Over an infinite Dedekind domain, the absolute norm of the zeroth Fitting ideal of a
finitely generated module equals its cardinality, interpreted as zero for an infinite module. -/
theorem TauCeti.absNorm_fittingIdeal_zero_eq_natCard {R M : Type*} [CommRing R]
    [IsDedekindDomain R] [Infinite R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (fittingIdeal R M 0).absNorm = Nat.card M := by
  induction ‹Module.Finite R M› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N =>
    rw [fittingIdeal_zero_eq_top_iff.mpr inferInstance, Ideal.absNorm_top,
      Nat.card_of_subsingleton 0]
  | quotient N p e =>
    rw [fittingIdeal_congr e, fittingIdeal_quotient_zero, Ideal.absNorm_eq_natCard]
    exact Nat.card_congr e.toEquiv.symm
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    rw [fittingIdeal_zero_eq_mul_of_exact_of_isPruferDomain hf hg hfg, map_mul, h₁, h₃]
    refine (AddMonoidHom.card_eq_card_mul_card_of_exact f.toAddMonoidHom g.toAddMonoidHom
      hf ?_ hg).symm
    rw [← LinearMap.range_toAddSubgroup, ← LinearMap.ker_toAddSubgroup, hfg.linearMap_ker_eq]

namespace Ideal

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [IsTorsionFree R S]

/-- The relative norm of an ideal is contained in the zeroth Fitting ideal of its quotient
over the base ring. -/
private theorem relNorm_le_fittingIdeal (J : Ideal S) :
    relNorm R J ≤ fittingIdeal R (S ⧸ J) 0 := by
  have := Module.finitePresentation_of_finite R S
  have : Projective R S := Flat.projective_of_finitePresentation
  rw [relNorm_apply, span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, ← span_singleton_le_iff_mem, Algebra.intNorm_eq_projectiveNorm,
    ← fittingIdeal_quotient_span_singleton_zero_eq_span_projectiveNorm]
  have hx' := (span_singleton_le_iff_mem J).mpr hx
  refine fittingIdeal_le_of_surjective (q := (Quotient.factorₐ R hx').toLinearMap) ?_ 0
  rw [AlgHom.coe_toLinearMap, funext (Quotient.factorₐ_apply R hx')]
  exact Quotient.factor_surjective hx'

/-- The relative norm of an ideal is the zeroth Fitting ideal of the quotient over the
base ring. -/
theorem relNorm_eq_fittingIdeal (I : Ideal S) :
    relNorm R I = fittingIdeal R (S ⧸ I) 0 := by
  have := Module.finitePresentation_of_finite R S
  have : Projective R S := Flat.projective_of_finitePresentation
  rcases eq_or_ne I ⊥ with rfl | hi
  · rw [← span_singleton_zero, relNorm_singleton,
      Algebra.intNorm_eq_projectiveNorm,
      fittingIdeal_quotient_span_singleton_zero_eq_span_projectiveNorm]
  -- A coprime representative of the inverse class gives a principal product.
  have hi₀ : I ∈ (Ideal S)⁰ := by rwa [mem_nonZeroDivisors_iff_ne_zero, zero_eq_bot]
  obtain ⟨J, hj, hc⟩ := (ClassGroup.mk0 ⟨I, hi₀⟩)⁻¹.exists_mk0_eq_and_isCoprime hi
  obtain ⟨x, -, hx⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hj
  rw [Subtype.coe_mk] at hx
  let e : (S ⧸ J.val * I) ≃ₐ[R] (S ⧸ J.val) × (S ⧸ I) :=
    .ofCommutes (quotientMulEquivQuotientProd _ _ hc) fun r ↦ by
      simp only [Prod.algebraMap_apply, Prod.ext_iff, quotientMulEquivQuotientProd_fst,
        quotientMulEquivQuotientProd_snd, ← Quotient.mk_algebraMap, Quotient.factor_mk,
        and_self]
  refine le_antisymm (relNorm_le_fittingIdeal I) ?_
  have hne : relNorm R J.val ≠ 0 := by
    rw [zero_eq_bot]
    exact relNorm_eq_bot_iff.not.mpr ((nonZeroDivisors.coe_ne_zero J).trans_eq zero_eq_bot)
  rw [← dvd_iff_le, ← mul_dvd_mul_iff_left hne, dvd_iff_le]
  refine (mul_le_mul_left (relNorm_le_fittingIdeal J.val) _).trans_eq ?_
  rw [← fittingIdeal_prod_zero, ← fittingIdeal_congr e.toLinearEquiv, ← map_mul, hx,
    fittingIdeal_quotient_span_singleton_zero_eq_span_projectiveNorm, relNorm_singleton,
    Algebra.intNorm_eq_projectiveNorm]

/-- If the base ring maps onto the quotient by an ideal, its norm is its contraction. -/
theorem relNorm_eq_under_of_surjective_algebraMap {I : Ideal S}
    (h : Function.Surjective (algebraMap R (S ⧸ I))) : relNorm R I = I.under R := by
  -- Algebra.ofId bundles the structure map as an algebra homomorphism.
  let e := quotientKerAlgEquivOfSurjective (f := Algebra.ofId R (S ⧸ I)) h
  rw [relNorm_eq_fittingIdeal, ← fittingIdeal_congr e.toLinearEquiv, fittingIdeal_quotient_zero,
    Algebra.toRingHom_ofId, ← Quotient.mk_comp_algebraMap, ← RingHom.comap_ker, mk_ker, under_def]

/-- The norm of a prime ideal is the prime below it raised to the residue degree.
No separability of fraction fields is needed. -/
theorem relNorm_eq_pow_inertiaDeg (P : Ideal S) [hP : P.IsPrime] :
    relNorm R P = P.under R ^ P.inertiaDeg R := by
  rcases eq_or_ne P ⊥ with rfl | hp
  · rw [relNorm_bot, under_bot, bot_pow (inertiaDeg_pos (⊥ : Ideal S) R).ne']
  have : P.IsMaximal := hP.isMaximal hp
  obtain ⟨e⟩ := nonempty_quotient_linearEquiv_pi_inertiaDeg (P.under R) P
  rw [relNorm_eq_fittingIdeal, fittingIdeal_congr e, fittingIdeal_pi_zero]
  simp [fittingIdeal_quotient_zero]

open Polynomial in
/-- In a finite torsion-free Dedekind extension of `K[X]`, a nonzero prime contracts to
an ideal with a monic generator `q`. Its norm is generated by `q` to the residue degree. -/
theorem exists_monic_span_under_and_relNorm_eq_span_pow_inertiaDeg (K : Type*) [Field K]
    [Algebra K[X] S] [Module.Finite K[X] S] [IsTorsionFree K[X] S] {P : Ideal S}
    (hP : P ≠ 0) (hp : P.IsPrime) :
    ∃ q : K[X], q.Monic ∧ P.under K[X] = span {q} ∧
      relNorm K[X] P = span {q ^ P.inertiaDeg K[X]} := by
  obtain ⟨q, hq, he⟩ := exists_monic_span (P.under K[X])
    (under_ne_bot _ (by rwa [← zero_eq_bot]))
  exact ⟨q, hq, he, by rw [relNorm_eq_pow_inertiaDeg, he, span_singleton_pow]⟩

end Ideal
