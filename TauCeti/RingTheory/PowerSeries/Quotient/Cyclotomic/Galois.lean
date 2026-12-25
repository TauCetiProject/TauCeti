/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import TauCeti.NumberTheory.Cyclotomic.Irreducible
public import TauCeti.RingTheory.PowerSeries.Quotient.Cyclotomic.PadicField
public import TauCeti.RingTheory.PowerSeries.Quotient.Cyclotomic.UnitsAction

import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot

/-!
# The action of `(ℤ/p ^ r)ˣ` on `Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})` is the Galois action

Let `p` be a prime, `O` a commutative ring in which `(p)` is a maximal ideal, with a homomorphism
`O → ℤ_p`, and `S` the localization of `O⟦X⟧` away from `X`. The ring `S ⧸ ((1 + X) ^ p ^ r - 1)` is
isomorphic to `Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})`, and the group `(ℤ/p ^ r)ˣ` acts on it by the
substitutions `X ↦ (1 + X) ^ a - 1`. This file shows that `a` acts on the factor
`ℚ_p(ζ_{p ^ (j + 1)})` by the Galois automorphism `ζ ↦ ζ ^ a`, and computes the invariants: they
are the elements all of whose components lie in `ℚ_p`.

For `r = 1` the invariants are exactly the image of `ℚ_p` under the constants. For `O = ℤ`, up to
the Bott periodicity grading, `S ⧸ ((1 + X) ^ p - 1)` is the coefficient ring of `KU^{tC_p}` and
`(ℤ/p)ˣ` is the Weyl group of `C_p` in the symmetric group `Σ_p`; its order `p - 1` is invertible
here, so the invariants are the coefficients of the homotopy fixed points.

## Main results

* `TauCeti.CyclotomicQuotient.evalZetaSubOne_frobeniusSubst`: if `σ ζ = ζ ^ c`, then substituting
  `X ↦ (1 + X) ^ c - 1` in a power series applies `σ` to its value at `ζ - 1`.
* `TauCeti.CyclotomicQuotient.quotientEquivPiCyclotomicField_unitsRingAut`: the isomorphism
  `S ⧸ ((1 + X) ^ p ^ r - 1) ≃+* Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})` is equivariant for the Galois
  action on the factors.
* `TauCeti.CyclotomicQuotient.forall_unitsRingAut_eq_iff`: an element is invariant exactly when all
  its components lie in `ℚ_p`.
* `TauCeti.CyclotomicQuotient.mem_range_ofPadic_one_iff`: for `r = 1`, the invariants are the image
  of `ℚ_p`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), no. 2,
  203–409, for Tate constructions of periodic K-theory.
* L. C. Washington, *Introduction to cyclotomic fields*, 2nd ed., Graduate Texts in Mathematics
  83, Springer (1997), Chapter 2, for the Galois groups of cyclotomic fields.
-/

public section

noncomputable section

open Polynomial IsCyclotomicExtension

open scoped PowerSeries

namespace TauCeti.CyclotomicQuotient

variable (p : ℕ) [hp : Fact p.Prime] {O : Type*} [CommRing O] [Algebra O ℤ_[p]]

/-- If the automorphism `σ` of `ℚ_p(ζ)` sends `ζ` to `ζ ^ c`, then substituting
`X ↦ (1 + X) ^ c - 1` in a power series applies `σ` to its value at `ζ - 1`. -/
theorem evalZetaSubOne_frobeniusSubst (n : ℕ)
    (σ : Gal(CyclotomicField (p ^ (n + 1)) ℚ_[p]/ℚ_[p])) {c : ℕ}
    (hc : σ (zeta (p ^ (n + 1)) ℚ_[p] (CyclotomicField (p ^ (n + 1)) ℚ_[p])) =
      zeta (p ^ (n + 1)) ℚ_[p] (CyclotomicField (p ^ (n + 1)) ℚ_[p]) ^ c) (f : O⟦X⟧) :
    evalZetaSubOne p O n (PowerSeries.frobeniusSubst O c f) = σ (evalZetaSubOne p O n f) := by
  rw [PowerSeries.frobeniusSubst_apply]
  exact evalZetaSubOne_subst p O n σ.toAlgHom (PowerSeries.hasSubst_one_add_X_pow_sub_one c)
    (by simp [hc]) f

variable (hO : (Ideal.span {(p : O)}).IsMaximal)
  (S : Type*) [CommRing S] [Algebra O⟦X⟧ S] [IsLocalization.Away (PowerSeries.X : O⟦X⟧) S]

/-- **The action of `(ℤ/p ^ r)ˣ` is the Galois action.** Under
`S ⧸ ((1 + X) ^ p ^ r - 1) ≃+* Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})`, the unit `a` acts on the component
at `j` by the automorphism `ζ ↦ ζ ^ a` of `ℚ_p(ζ_{p ^ (j + 1)})`. -/
theorem quotientEquivPiCyclotomicField_unitsRingAut (r : ℕ) (a : (ZMod (p ^ r))ˣ)
    (x : S ⧸ Ideal.span {algebraMap O⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ r - 1)}) (j : Fin r) :
    quotientEquivPiCyclotomicField p hO S r (unitsRingAut S (p ^ r) a x) j =
      (autEquivPow _ (irreducible_cyclotomic_prime_pow_ratPadic p (j + 1))).symm
        (ZMod.unitsMap (pow_dvd_pow p j.isLt) a)
        (quotientEquivPiCyclotomicField p hO S r x j) := by
  set σ := (autEquivPow (CyclotomicField (p ^ ((j : ℕ) + 1)) ℚ_[p])
    (irreducible_cyclotomic_prime_pow_ratPadic p (j + 1))).symm
      (ZMod.unitsMap (pow_dvd_pow p j.isLt) a)
  let ev := (Pi.evalRingHom _ j).comp (quotientEquivPiCyclotomicField p hO S r).toRingHom
  have key : ev.comp (unitsRingAut S (p ^ r) a).toRingHom = σ.toRingEquiv.toRingHom.comp ev := by
    refine Ideal.Quotient.ringHom_ext <|
      IsLocalization.ringHom_ext (.powers (PowerSeries.X : O⟦X⟧)) <| RingHom.ext fun f ↦ ?_
    have hf := evalZetaSubOne_frobeniusSubst p j σ (c := (a : ZMod (p ^ r)).val) (by
      rw [autEquivPow_symm_apply_zeta]
      refine pow_eq_pow_of_modEq ?_ (zeta_pow _ _ _)
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [ZMod.unitsMap_val]) f
    simpa [ev] using hf
  exact RingHom.congr_fun key x

/-- An element of `S ⧸ ((1 + X) ^ p ^ r - 1)` is invariant under `(ℤ/p ^ r)ˣ` exactly when each of
its components in `Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})` lies in `ℚ_p`. -/
theorem forall_unitsRingAut_eq_iff (r : ℕ)
    (x : S ⧸ Ideal.span {algebraMap O⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ r - 1)}) :
    (∀ a, unitsRingAut S (p ^ r) a x = x) ↔
      ∀ j, quotientEquivPiCyclotomicField p hO S r x j ∈ Set.range (algebraMap ℚ_[p] _) := by
  have (n : ℕ) : FiniteDimensional ℚ_[p] (CyclotomicField (p ^ (n + 1)) ℚ_[p]) :=
    IsCyclotomicExtension.finiteDimensional {p ^ (n + 1)} _ _
  have (n : ℕ) : IsGalois ℚ_[p] (CyclotomicField (p ^ (n + 1)) ℚ_[p]) :=
    IsCyclotomicExtension.isGalois {p ^ (n + 1)} _ _
  simp_rw [IsGalois.mem_range_algebraMap_iff_fixed,
    ← (quotientEquivPiCyclotomicField p hO S r).injective.eq_iff, funext_iff,
    quotientEquivPiCyclotomicField_unitsRingAut]
  rw [forall_comm]
  refine forall_congr' fun j ↦ ?_
  have hs : Function.Surjective fun a : (ZMod (p ^ r))ˣ ↦
      (autEquivPow (CyclotomicField (p ^ ((j : ℕ) + 1)) ℚ_[p])
        (irreducible_cyclotomic_prime_pow_ratPadic p (j + 1))).symm
          (ZMod.unitsMap (pow_dvd_pow p j.isLt) a) :=
    (MulEquiv.surjective _).comp (ZMod.unitsMap_surjective _)
  exact (hs.forall (p := fun σ ↦ σ (quotientEquivPiCyclotomicField p hO S r x j) =
    quotientEquivPiCyclotomicField p hO S r x j)).symm

/-- The image of `ℚ_p` in `S ⧸ ((1 + X) ^ p ^ r - 1)` is invariant under `(ℤ/p ^ r)ˣ`. -/
@[simp]
theorem unitsRingAut_ofPadic (r : ℕ) (a : (ZMod (p ^ r))ˣ) (c : ℚ_[p]) :
    unitsRingAut S (p ^ r) a (ofPadic p hO S r c) = ofPadic p hO S r c :=
  (forall_unitsRingAut_eq_iff p hO S r _).2 (fun j ↦ ⟨c, by simp⟩) a

/-- **The invariants of `(ℤ/p)ˣ` on `S ⧸ ((1 + X) ^ p - 1)` are `ℚ_p`**, embedded by `ofPadic`,
which is injective by `ofPadic_injective`. For `r > 1` the invariants are larger: they form a
product of `r` copies of `ℚ_p`. -/
theorem mem_range_ofPadic_one_iff
    (x : S ⧸ Ideal.span {algebraMap O⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ 1 - 1)}) :
    x ∈ (ofPadic p hO S 1).range ↔ ∀ a, unitsRingAut S (p ^ 1) a x = x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨c, rfl⟩ a
    exact unitsRingAut_ofPadic p hO S 1 a c
  · obtain ⟨c, hc⟩ := (forall_unitsRingAut_eq_iff p hO S 1 x).1 h 0
    refine ⟨c, (quotientEquivPiCyclotomicField p hO S 1).injective (funext fun j ↦ ?_)⟩
    obtain rfl := Subsingleton.elim 0 j
    rw [quotientEquivPiCyclotomicField_ofPadic, Pi.algebraMap_apply, hc]

end TauCeti.CyclotomicQuotient
