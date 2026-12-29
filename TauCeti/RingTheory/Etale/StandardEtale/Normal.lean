/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Quotients of standard étale algebras over a normal domain

Let `S` be a quotient of a standard étale algebra over an integrally closed ring `A`, with a map to
a domain `V` in which `A` embeds (so `A` is a normal domain). The image in `V` of the generator is
a simple root of the monic defining polynomial, whose minimal polynomial divides it by normality;
inverting the complementary factor kills the kernel of the quotient map, so `S` becomes étale
over `A` after inverting an element whose image in `V` is a unit
(`Algebra.exists_etale_away_of_faithfulSMul`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean` (`New.Variety.exists_etale_away_of_faithful`).
-/

public section

open Polynomial IsLocalization.Away Localization

namespace Algebra

/-- Let `P` be a standard étale presentation of `R` over `A`, `π : R → S` an `A`-algebra map, and
`y` the image of the generator in an `S`-algebra `V`. If `minpoly A y` divides every polynomial
vanishing at `y` and `P.f = minpoly A y * q`, then `q(P.x)` kills the kernel of `π`. -/
private lemma aeval_mul_eq_zero_of_map_eq_zero {A R S V : Type*} [CommRing A]
    [CommRing R] [CommRing S] [CommRing V] [Algebra A R] [Algebra A S] [Algebra A V] [Algebra S V]
    [IsScalarTower A S V] (P : StandardEtalePresentation A R) (π : R →ₐ[A] S) {q : A[X]}
    (root_iff : ∀ a : A[X], a.aeval (algebraMap S V (π P.x)) = 0 ↔
      minpoly A (algebraMap S V (π P.x)) ∣ a)
    (hq : P.f = minpoly A (algebraMap S V (π P.x)) * q) {c : R} (hc : π c = 0) :
    q.aeval P.x * c = 0 := by
  -- up to a unit, `c` is a polynomial `a(P.x)`; here `a(y) = 0`, so `P.f` divides `q * a`
  obtain ⟨a, n, ha⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x c
  obtain ⟨b, rfl⟩ : minpoly A (algebraMap S V (π P.x)) ∣ a := by
    rw [← root_iff, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algHom_apply, ← ha]
    simp [hc]
  rw [← (P.hasMap.2.pow n).mul_left_eq_zero]
  calc
    _ = (P.f * b).aeval P.x := by rw [mul_assoc, ha, hq, ← map_mul, mul_left_comm, mul_assoc]
    _ = 0 := by simp [P.hasMap.1]

/-- Let `S` be a quotient of a standard étale algebra over an integrally closed ring `A`, with a
map to a domain `V` in which `A` embeds (so `A` is a domain). Then `S` is étale over `A` after
inverting some `g` whose image in `V` is a unit. -/
theorem exists_etale_away_of_faithfulSMul {A S V : Type*} [CommRing A] [IsIntegrallyClosed A]
    [CommRing S] [CommRing V] [IsDomain V] [Algebra A S] [Algebra A V]
    [Algebra S V] [IsScalarTower A S V] [FaithfulSMul A V] (C : StandardEtalePair A)
    (π : C.Ring →ₐ[A] S) (hπ : Function.Surjective π) :
    ∃ g : S, IsUnit (algebraMap S V g) ∧ Algebra.Etale A (Away g) := by
  -- The image `y` in `V` of the generator `P.x` is a simple root of the monic `P.f`. By normality
  -- `P.f = minpoly A y * q`, and inverting `q(P.x)` kills the kernel of `π`.
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A V).isDomain _
  obtain ⟨⟨P⟩⟩ : IsStandardEtale A C.Ring := inferInstance
  set y : V := algebraMap S V (π P.x)
  have hy : P.HasMap y := (P.hasMap.map π).map (IsScalarTower.toAlgHom A S V)
  have root_iff (a : A[X]) : a.aeval y = 0 ↔ minpoly A y ∣ a :=
    minpoly.isIntegrallyClosed_dvd_iff ⟨P.f, P.monic_f, hy.1⟩ a
  obtain ⟨q, hq⟩ : minpoly A y ∣ P.f := (root_iff P.f).mp hy.1
  obtain ⟨-, q_unit⟩ : IsUnit ((minpoly A y).derivative.aeval y) ∧ IsUnit (q.aeval y) := by
    simpa [hq] using hy.isUnit_derivative_f
  have bij : Function.Bijective (awayMapₐ π (q.aeval P.x)) :=
    ⟨awayMap_injective_iff.mpr fun c hc ↦
        ⟨1, by simpa using aeval_mul_eq_zero_of_map_eq_zero P π root_iff hq hc⟩,
      mapₐ_surjective_of_surjective _ hπ⟩
  -- the image of `π (q.aeval P.x)` in `V` is `q(y)`, a unit
  refine ⟨π (q.aeval P.x), ?_, .of_equiv (.ofBijective _ bij)⟩
  rwa [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algHom_apply] at q_unit

end Algebra
