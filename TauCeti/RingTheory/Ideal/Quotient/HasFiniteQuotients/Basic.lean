/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# Finite quotients pass to quotient rings and localizations

A commutative ring `R` has finite quotients (`Ring.HasFiniteQuotients R`) when `R ⧸ I` is finite
for every nonzero ideal `I`. This property passes along surjective ring homomorphisms `R → S`: a
nonzero ideal `I` of `S` pulls back to an ideal of `R` strictly containing the kernel, hence
nonzero, and `S ⧸ I` is a quotient of `R` by that pullback. In particular it is invariant under
ring isomorphisms, which transports it, for instance, from the power series ring `𝔽_q⟦X⟧` to the
completed group algebra `𝔽_q[[ℤ_p]]`.

It also passes to a localization `S = M⁻¹R`: a nonzero ideal `I` of `S` contracts to a nonzero
ideal `J` of `R`, and the localization map `R ⧸ J → S ⧸ I` is surjective since `R ⧸ J` is finite.

For a finite module `M` over a commutative ring `A` with finite quotients and an `R`-algebra
structure on `A`, the reduction `QuotSMulTop r M` is finite whenever `r : R` has nonzero image
in `A`.

## Main results

* `Ring.HasFiniteQuotients.of_surjective`: finite quotients pass along a surjective ring
  homomorphism.
* `Ring.HasFiniteQuotients.surjective_algebraMap_quotient_of_isLocalization`: the map `R → S ⧸ I`
  is surjective for a nonzero ideal `I` of a localization `S` of `R`.
* `Ring.HasFiniteQuotients.isDomain_of_infinite`: an infinite commutative ring with finite quotients
  is a domain.
* `Ring.HasFiniteQuotients.of_isLocalization`: finite quotients pass to localizations.
* `Ring.HasFiniteQuotients.of_isLocalization_of_isAddFG`: a domain that is a localization of a ring
  finitely generated as an additive group has finite quotients.
* `Ring.HasFiniteQuotients.exists_dvd_pow_sub_one`: in a ring with finite quotients, an element
  coprime to `x ≠ 0` has a positive power congruent to `1` modulo `x`.
* `Ring.HasFiniteQuotients.finite_quotSMulTop_of_algebraMap_ne_zero`: `QuotSMulTop r M` is finite
  for a finite `A`-module `M` when `algebraMap R A r ≠ 0`.
* `Ring.HasFiniteQuotients.finite_quotSMulTop`, `Ring.HasFiniteQuotients.finite_quotSMulTop_int`,
  `Ring.HasFiniteQuotients.finite_quotSMulTop_natCast`: finiteness instances for `QuotSMulTop` over
  rings with finite quotients.
-/

public section

namespace Ring.HasFiniteQuotients

/-- **Finite quotients pass to quotient rings.** If `R` has finite quotients and `f : R →+* S` is
surjective, then `S` has finite quotients. -/
theorem of_surjective {R S : Type*} [CommRing R] [CommRing S] [Ring.HasFiniteQuotients R]
    (f : R →+* S) (hf : Function.Surjective f) : Ring.HasFiniteQuotients S where
  finiteQuotient {I} hI := by
    have hI' : I.comap f ≠ ⊥ := (Ideal.eq_bot_of_comap_eq_bot' hf).mt hI
    have := finiteQuotient hI'
    exact Finite.of_surjective _ (Ideal.quotientMap_surjective (H := le_rfl) hf)

/-- **An infinite commutative ring with finite quotients is a domain.** -/
theorem isDomain_of_infinite (R : Type*) [CommRing R] [Ring.HasFiniteQuotients R] [Infinite R] :
    IsDomain R := by
  -- if `a b = 0` with `a` and `b` nonzero, then the ideal `(a) ≃ R ⧸ ann(a)` is finite, and so is
  -- the quotient by it
  have : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
    by_contra! h
    have hker : LinearMap.ker (LinearMap.toSpanSingleton R R a) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨b, by simp [mul_comm b, hab], h.2⟩
    have := finiteQuotient hker
    have hrange : LinearMap.range (LinearMap.toSpanSingleton R R a) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨a, ⟨1, by simp⟩, h.1⟩
    have := finiteQuotient hrange
    have : Finite (LinearMap.range (LinearMap.toSpanSingleton R R a)) :=
      .of_equiv _ (LinearMap.toSpanSingleton R R a).quotKerEquivRange.toEquiv
    have : Finite R := .of_ideal_quotient (LinearMap.range (LinearMap.toSpanSingleton R R a))
    exact not_finite R⟩
  exact NoZeroDivisors.to_isDomain R

section Localization

variable {R : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Ring.HasFiniteQuotients R] (M : Submonoid R) [IsLocalization M S]
include M

/-- If `R` has finite quotients and `S` is a localization of `R`, then every element of the
quotient of `S` by a nonzero ideal is represented by an element of `R`. -/
theorem surjective_algebraMap_quotient_of_isLocalization {I : Ideal S} (hI : I ≠ ⊥) :
    Function.Surjective (algebraMap R (S ⧸ I)) := by
  obtain ⟨J, rfl⟩ : ∃ J : Ideal R, J.map (algebraMap R S) = I :=
    ⟨_, IsLocalization.map_under M S I⟩
  have := finiteQuotient (R := R) (I := J) (by rintro rfl; exact hI Ideal.map_bot)
  -- `S ⧸ J S` is a localization of the finite ring `R ⧸ J`
  have h := IsArtinianRing.localization_surjective (Algebra.algebraMapSubmonoid (R ⧸ J) M)
    (S ⧸ J.map (algebraMap R S))
  exact h.comp Ideal.Quotient.mk_surjective

/-- **Finite quotients pass to localizations.** -/
theorem of_isLocalization : Ring.HasFiniteQuotients S where
  finiteQuotient {I} hI := by
    have hJ : I.under R ≠ ⊥ := fun h ↦ hI (by
      rw [← IsLocalization.map_under M S I, h, Ideal.map_bot])
    have := finiteQuotient hJ
    refine Finite.of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective (I.under R)
      (f := algebraMap R (S ⧸ I)) (fun x hx ↦ ?_)
      (surjective_algebraMap_quotient_of_isLocalization S M hI))
    rw [← Ideal.Quotient.mk_algebraMap]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx

end Localization

/-- If `R` is finitely generated as an additive group, then every localization of `R` that is a
domain has finite quotients. The ring `R` itself need not be a domain. -/
theorem of_isLocalization_of_isAddFG {R : Type*} (S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsDomain S] [IsAddFG R] (M : Submonoid R) [IsLocalization M S] :
    Ring.HasFiniteQuotients S := by
  -- `S` is also a localization of the image of `R`, a domain that is finite over `ℤ`
  let f := (algebraMap R S).rangeRestrict
  have hf : Function.Surjective f := (algebraMap R S).rangeRestrict_surjective
  have : IsAddFG (algebraMap R S).range := .of_surjective f hf
  have : Ring.HasFiniteQuotients (algebraMap R S).range := .of_module_finite ℤ _
  have hcomp : (RingHom.id S).comp (algebraMap R S) =
      (algebraMap (algebraMap R S).range S).comp f := by
    ext r
    rw [RingHom.id_comp, RingHom.comp_apply, Algebra.algebraMap_ofSubring, Subring.subtype_apply,
      RingHom.coe_rangeRestrict]
  have : IsLocalization (M.map f) S :=
    .of_surjective M S f hf (RingHom.id S) Function.surjective_id hcomp
      (((RingHom.ker_eq_bot_iff_eq_zero _).2 fun _ h ↦ h).trans_le bot_le)
  exact .of_isLocalization S (M.map f)

/-- In a ring with finite quotients, an element `y` coprime to `x ≠ 0` has a power, with positive
exponent, congruent to `1` modulo `x`. -/
theorem exists_dvd_pow_sub_one {R : Type*} [CommRing R] [Ring.HasFiniteQuotients R] {x y : R}
    (hx : x ≠ 0) (h : IsCoprime y x) : ∃ m : ℕ, 0 < m ∧ x ∣ y ^ m - 1 := by
  have : Finite (R ⧸ Ideal.span {x}) := finiteQuotient (by simpa using hx)
  simpa only [Ideal.mem_span_singleton] using
    (Ideal.exists_pow_sub_one_mem_iff_sup_eq_top isMulTorsion_of_finite).2
      (Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff y x).2 h))

section QuotSMulTop

open scoped Pointwise

/-- If `A` has finite quotients, `M` is a finite `A`-module, and `r : R` has nonzero image in `A`,
then the reduction `QuotSMulTop r M` is finite. -/
theorem finite_quotSMulTop_of_algebraMap_ne_zero {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Ring.HasFiniteQuotients A] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Module.Finite A M] {r : R} (hr : algebraMap R A r ≠ 0) :
    Finite (QuotSMulTop r M) := by
  have : Finite (A ⧸ Ideal.span {algebraMap R A r}) :=
    finiteQuotient (Ideal.span_singleton_eq_bot.not.mpr hr)
  have : Module.Finite (A ⧸ Ideal.span {algebraMap R A r})
      (QuotSMulTop (algebraMap R A r) M) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have : Finite (QuotSMulTop (algebraMap R A r) M) :=
    Module.finite_of_finite (A ⧸ Ideal.span {algebraMap R A r})
  have h : r • (⊤ : Submodule R M) =
      ((algebraMap R A r) • (⊤ : Submodule A M)).restrictScalars R := by
    rw [← Submodule.restrictScalars_top (S := R) (R := A), ← element_smul_restrictScalars]
  rw [QuotSMulTop, h]
  exact Finite.of_equiv _ (Submodule.Quotient.restrictScalarsEquiv R _).toEquiv.symm

/-- The reduction of a finite module over a ring with finite quotients modulo a nonzero scalar is
finite. -/
instance finite_quotSMulTop {R M : Type*} [CommRing R] [Ring.HasFiniteQuotients R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (r : R) [NeZero r] :
    Finite (QuotSMulTop r M) :=
  finite_quotSMulTop_of_algebraMap_ne_zero (R := R) (A := R) (NeZero.ne r)

/-- The additive reduction of a ring with finite quotients modulo an integer `n` is finite when `n`
is nonzero in the ring. -/
instance finite_quotSMulTop_int {R : Type*} [CommRing R] [Ring.HasFiniteQuotients R]
    (n : ℤ) [NeZero (n : R)] : Finite (QuotSMulTop n R) :=
  finite_quotSMulTop_of_algebraMap_ne_zero (R := ℤ) (A := R) (NeZero.ne (n : R))

/-- The additive reduction of a ring with finite quotients modulo `n : ℕ` is finite when `n` is
nonzero in the ring. -/
instance finite_quotSMulTop_natCast {R : Type*} [CommRing R] [Ring.HasFiniteQuotients R]
    (n : ℕ) [NeZero (n : R)] : Finite (QuotSMulTop (n : ℤ) R) :=
  finite_quotSMulTop_of_algebraMap_ne_zero (R := ℤ) (A := R)
    (by simpa only [map_natCast] using NeZero.ne (n : R))

end QuotSMulTop

end Ring.HasFiniteQuotients
