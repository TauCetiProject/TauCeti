/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Basic

import TauCeti.RingTheory.MvPolynomial.Ideal
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Noetherianity of multivariate polynomial rings

By Hilbert's basis theorem (`MvPolynomial.isNoetherianRing`), `MvPolynomial σ R` is Noetherian
whenever `R` is Noetherian and `σ` is finite. Conversely, over a nontrivial commutative ring `R`,
a polynomial ring in infinitely many variables is never Noetherian
(`MvPolynomial.not_isNoetherianRing`), while surjectivity of `MvPolynomial.constantCoeff` forces
`R` itself to be Noetherian whenever `MvPolynomial σ R` is.

In finitely many variables over a Noetherian ring, a finite subfamily of any
family of polynomials imposes the same equations. A finite subfamily also
separates the same pairs of points.

## Main results

* `MvPolynomial.isNoetherianRing_iff`: over a nontrivial commutative ring `R`, `MvPolynomial σ R`
  is Noetherian if and only if `R` is Noetherian and `σ` is finite.
* `TauCeti.MvPolynomial.exists_finite_vanishing_subfamily` gives the same zero set.
* `TauCeti.MvPolynomial.exists_finite_separating_subfamily` preserves separation of pairs.
-/

public section

namespace MvPolynomial

/-- Over a nontrivial commutative ring `R`, `MvPolynomial σ R` is Noetherian if and only if `R` is
Noetherian and `σ` is finite. -/
theorem isNoetherianRing_iff {R σ : Type*} [CommRing R] [Nontrivial R] :
    IsNoetherianRing (MvPolynomial σ R) ↔ IsNoetherianRing R ∧ Finite σ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · exact isNoetherianRing_of_surjective (MvPolynomial σ R) R MvPolynomial.constantCoeff
      fun r ↦ ⟨MvPolynomial.C r, by simp⟩
  · by_contra hinf
    have : Infinite σ := not_finite_iff_infinite.mp hinf
    exact not_isNoetherianRing σ R h

end MvPolynomial

open Set MvPolynomial

namespace TauCeti.MvPolynomial

variable {ι κ R : Type*} [Finite ι] [CommRing R] [IsNoetherianRing R]

/-- In finitely many variables, a finite subfamily suffices to impose
all the equations in a given family. -/
theorem exists_finite_vanishing_subfamily (f : κ → MvPolynomial ι R) :
    ∃ s : Finset κ, ∀ x : ι → R, (∀ k ∈ s, eval x (f k) = 0) ↔ ∀ k, eval x (f k) = 0 := by
  obtain ⟨s, hs⟩ := Finset.exists_sup_ge fun k ↦ Ideal.span {f k}
  refine ⟨s, fun x ↦ ⟨fun hx i ↦ ?_, fun hx i _ ↦ hx i⟩⟩
  have h : s.sup (fun k ↦ Ideal.span {f k}) ≤ RingHom.ker (eval x) :=
    Finset.sup_le fun k hk ↦ (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hx k hk))
  exact RingHom.mem_ker.mp (h (hs i (Ideal.mem_span_singleton_self _)))

/-- A finite subfamily distinguishes the same pairs of points. -/
theorem exists_finite_separating_subfamily (f : κ → MvPolynomial ι R) :
    ∃ s : Finset κ, ∀ x y : ι → R,
      (∀ k ∈ s, eval x (f k) = eval y (f k)) ↔ ∀ k, eval x (f k) = eval y (f k) := by
  let _ := Fintype.ofFinite ι
  let q : κ → MvPolynomial (ι ⊕ ι) R := fun k ↦
    rename Sum.inl (f k) - rename Sum.inr (f k)
  obtain ⟨s, hs⟩ := exists_finite_vanishing_subfamily q
  refine ⟨s, fun x y ↦ ?_⟩
  simpa only [q, map_sub, eval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    sub_eq_zero] using hs (Sum.elim x y)

end TauCeti.MvPolynomial
