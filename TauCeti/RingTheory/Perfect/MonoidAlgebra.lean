/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.MonoidAlgebra.Frobenius
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Perfect monoid algebras

Let `R` be a commutative semiring of exponential characteristic `p` and `M` a commutative monoid
(resp. commutative additive monoid). The monoid algebra `R[M]` is a perfect ring of characteristic
`p` whenever `R` is perfect and the `p`-th power map `m ↦ m ^ p` (resp. scalar multiplication
`m ↦ p • m`) on `M` is bijective; when `R` is nontrivial, the converse holds as well.

In particular, for an additive commutative monoid `M` that is a module over a semiring `K` in
which `p` is a unit (such as `ℚ≥0` or `ℚ`), `AddMonoidAlgebra R M` is perfect whenever `R` is
perfect.

## Main declarations

* `MonoidAlgebra.perfectRing_of_bijective`, `AddMonoidAlgebra.perfectRing_of_bijective`: `R[M]` is
  perfect when `R` is perfect and `m ↦ m ^ p` (resp. `m ↦ p • m`) is bijective on `M`.
* `MonoidAlgebra.perfectRing`: instance of `PerfectRing R[M] p` when `[PerfectRing R p]` and
  `[PerfectRing M p]`.
* `MonoidAlgebra.perfectRing_iff`, `AddMonoidAlgebra.perfectRing_iff`: for nontrivial `R`, `R[M]`
  is perfect if and only if `R` is perfect and `m ↦ m ^ p` (resp. `m ↦ p • m`) is bijective on `M`.
* `AddMonoidAlgebra.perfectRing_of_isUnit_natCast`: `AddMonoidAlgebra R M` is perfect when `R` is
  perfect and `M` is a module over a semiring `K` in which `(p : K)` is a unit.
* `MonoidAlgebra.frobeniusEquiv_single`, `AddMonoidAlgebra.frobeniusEquiv_single`,
  `MonoidAlgebra.frobeniusEquiv_symm_single`, `AddMonoidAlgebra.frobeniusEquiv_symm_single`:
  action of `frobeniusEquiv R[M] p` and its inverse on monomials.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/General/Algebra/PerfectAlgebras.lean` (`New.Variety.perfectRing_monoidAlgebra`) and
`src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean`
(`New.Variety.PerfectLine.perfectRing_monoidAlg_nnrat`,
`New.Variety.PerfectLine.perfectRing_pointOrTorus`).
-/

public section

namespace MonoidAlgebra

open scoped MonoidAlgebra

variable {R M : Type*} [CommSemiring R] [CommMonoid M] (p : ℕ) [ExpChar R p]

/-- A commutative monoid algebra `R[M]` in exponential characteristic `p` is perfect when `R` is
perfect and the `p`-th power map on `M` is bijective. -/
@[to_additive (dont_translate := R)
/-- A commutative additive monoid algebra `R[M]` in exponential characteristic `p` is perfect when
`R` is perfect and multiplication by `p` on `M` is bijective. -/]
theorem perfectRing_of_bijective [PerfectRing R p] (hM : Function.Bijective fun m : M ↦ m ^ p) :
    PerfectRing R[M] p := by
  refine ⟨?_⟩
  have hEq : (fun x : R[M] ↦ x ^ p) =
      ⇑(mapRingHom M (frobenius R p)) ∘ ⇑(mapDomainRingHom R (powMonoidHom p)) :=
    funext fun x ↦ (mapRingHom_frobenius_mapDomainRingHom_powMonoidHom p x).symm
  rw [hEq]
  refine Function.Bijective.comp ?_ ?_
  · have hf : Function.Bijective (frobenius R p) := PerfectRing.bijective_frobenius
    rw [coe_mapRingHom]
    exact ⟨map_injective _ hf.injective, map_surjective _ hf.surjective⟩
  · have hpow : ⇑(powMonoidHom p : M →* M) = fun m : M ↦ m ^ p := funext (powMonoidHom_apply p)
    have hdom : ⇑(mapDomainRingHom R (powMonoidHom p)) = mapDomain (fun m : M ↦ m ^ p) :=
      funext fun x ↦ by rw [mapDomainRingHom_apply, hpow]
    rw [hdom]
    refine ⟨mapDomain_injective hM.injective, fun y ↦ ?_⟩
    let e := Equiv.ofBijective _ hM
    refine ⟨mapDomain e.symm y, coeff_injective ?_⟩
    have hcomp : (fun m : M ↦ m ^ p) ∘ e.symm = id := funext e.apply_symm_apply
    rw [coeff_mapDomain, coeff_mapDomain, ← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id]

/-- A commutative monoid algebra `R[M]` of a perfect monoid over a perfect semiring of exponential
characteristic `p` is perfect. -/
instance perfectRing [PerfectRing R p] [PerfectRing M p] : PerfectRing R[M] p :=
  perfectRing_of_bijective p PerfectRing.bijective_frobenius

/-- For a nontrivial commutative semiring `R` of exponential characteristic `p`, `R[M]` is perfect
if and only if `R` is perfect and the `p`-th power map on `M` is bijective. -/
@[to_additive (dont_translate := R)
/-- For a nontrivial commutative semiring `R` of exponential characteristic `p`, the additive monoid
algebra `R[M]` is perfect if and only if `R` is perfect and multiplication by `p` on `M` is
bijective. -/]
theorem perfectRing_iff [Nontrivial R] :
    PerfectRing R[M] p ↔ PerfectRing R p ∧ Function.Bijective fun m : M ↦ m ^ p := by
  refine ⟨fun hRM ↦ ⟨⟨⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩, fun ⟨hR, hM⟩ ↦ perfectRing_of_bijective p hM⟩
  · intro r₁ r₂ hr
    apply single_right_injective (m := (1 : M))
    apply hRM.bijective_frobenius.injective
    simpa only [single_pow, one_pow] using congrArg (single (1 : M)) hr
  · intro r
    obtain ⟨x, hx⟩ := hRM.bijective_frobenius.surjective (single (1 : M) r)
    refine ⟨(mapDomainRingHom R (powMonoidHom p) x).coeff 1, ?_⟩
    have h1 := congrArg (fun f : R[M] ↦ f.coeff 1)
      ((mapRingHom_frobenius_mapDomainRingHom_powMonoidHom p x).trans hx)
    simpa [coe_mapRingHom, coeff_map, frobenius_def] using h1
  · intro m₁ m₂ hm
    apply single_left_injective (one_ne_zero (α := R))
    apply hRM.bijective_frobenius.injective
    simpa only [single_pow, one_pow] using congrArg (fun m ↦ single m (1 : R)) hm
  · intro m
    classical
    obtain ⟨x, hx⟩ := hRM.bijective_frobenius.surjective (single m (1 : R))
    have hpow : ⇑(powMonoidHom p : M →* M) = fun k : M ↦ k ^ p := funext (powMonoidHom_apply p)
    have hm_ne : (mapDomain (fun k : M ↦ k ^ p) x).coeff m ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f : R[M] ↦ f.coeff m)
        ((mapRingHom_frobenius_mapDomainRingHom_powMonoidHom p x).trans hx)
      rw [coe_mapRingHom, mapDomainRingHom_apply, hpow, coeff_map, Finsupp.mapRange_apply, h0,
        map_zero, coeff_single, Finsupp.single_eq_same] at h1
      exact zero_ne_one h1
    have hmem : m ∈ (Finsupp.mapDomain (fun k : M ↦ k ^ p) x.coeff).support := by
      rw [← coeff_mapDomain]
      exact Finsupp.mem_support_iff.mpr hm_ne
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    exact ⟨k, hk⟩

/-- The Frobenius equivalence of a perfect monoid algebra acts on monomials by raising both the
exponent and the coefficient to the `p`-th power. -/
@[to_additive (dont_translate := R)
/-- The Frobenius equivalence of a perfect additive monoid algebra acts on monomials by multiplying
the exponent by `p` and raising the coefficient to the `p`-th power. -/, simp]
theorem frobeniusEquiv_single [PerfectRing R[M] p] (m : M) (r : R) :
    frobeniusEquiv R[M] p (single m r) = single (m ^ p) (r ^ p) := by
  simp [frobenius_def, single_pow]

/-- The inverse Frobenius equivalence of a perfect monoid algebra on a monomial whose exponent is a
`p`-th power. -/
@[to_additive (dont_translate := R)
/-- The inverse Frobenius equivalence of a perfect additive monoid algebra on a monomial whose
exponent is a multiple of `p`. -/, simp]
theorem frobeniusEquiv_symm_single [PerfectRing R p] [PerfectRing R[M] p] (m : M) (r : R) :
    (frobeniusEquiv R[M] p).symm (single (m ^ p) r) = single m ((frobeniusEquiv R p).symm r) := by
  apply (frobeniusEquiv R[M] p).injective
  rw [RingEquiv.apply_symm_apply, frobeniusEquiv_single, frobeniusEquiv_symm_pow_p]

end MonoidAlgebra

namespace AddMonoidAlgebra

/-- An additive monoid algebra `AddMonoidAlgebra R M` over a perfect semiring `R` of exponential
characteristic `p` is perfect when `M` is a module over a semiring `K` in which `p` is a unit
(for example `K = ℚ≥0` or `K = ℚ`). -/
theorem perfectRing_of_isUnit_natCast {R M : Type*} (K : Type*) [CommSemiring R] [AddCommMonoid M]
    [Semiring K] [Module K M] (p : ℕ) [ExpChar R p] [PerfectRing R p] (hp : IsUnit (p : K)) :
    PerfectRing (AddMonoidAlgebra R M) p := by
  refine perfectRing_of_bijective p ?_
  have hEq : (fun m : M ↦ p • m) = ⇑(DistribMulAction.toAddEquiv M hp.unit) := by
    ext m
    exact (Nat.cast_smul_eq_nsmul K p m).symm
  rw [hEq]
  exact (DistribMulAction.toAddEquiv M hp.unit).bijective

end AddMonoidAlgebra
