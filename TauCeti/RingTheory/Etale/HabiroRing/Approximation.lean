/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.AdicCompletion.AdjoinRoot
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Approximation

/-!
# Approximation in the arithmetic Habiro ring

Let `R` be étale over `ℤ`. The gluing equations of the arithmetic Habiro ring `H_R` hold over the
`p`-adic completions `R̂_p`, one prime at a time, so an element of `H_R` is not easy to write down
from its components. This file shows that to finite precision there is no obstruction besides the
local ones. Let `P_{R,N}` be the ideal of the families `(f_m)` whose coefficients of weight
`m (k + 1) < N` vanish, where `k` is the degree in the variable `x = q - ζ_m`. A family over `R` is
congruent modulo `P_{R,N}` to an element of `H_R` exactly when, for every prime `p`, its image over
`R̂_p` is congruent modulo `P_{R̂_p,N}` to a family glued along the Frobenius `φ_p`
(`TauCeti.exists_mem_arithmeticHabiroRing_sub_mem_weightIdeal_iff`).

After untwisting, the families over `R̂_p` glued along `φ_p` are the Taylor families of the elements
of the completion of `R̂_p[q]` at all cyclotomic polynomials. So this is a case of the approximation
theorem for locally glued Taylor families
(`TauCeti.CycloCompletion.exists_sub_mem_weightIdeal_forall_taylorAt_eq`), in which the places are
the primes, and every place sees all orders. By the Chinese remainder theorem, elements over the
completions `R̂_p` can be approximated modulo a nonzero integer by one element over `R`.

## Main results

* `TauCeti.exists_mem_arithmeticHabiroRing_sub_mem_weightIdeal_iff`: a family over `R` is congruent
  to an element of `H_R` at precision `N` exactly when it is so locally at every prime.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), Proposition 5.3, p. 65, for the untwisted gluing equations. The
  approximation argument is not taken from there.
-/

public section

open Polynomial Ideal

namespace TauCeti

open CycloCompletion DeltaRing TaylorProduct

variable {R : Type*} [CommRing R] [Algebra.Etale ℤ R]

/-- Let `n` be a nonzero integer, and for every prime `p` take an element of `R̂_p[X]/(Φ_m)`. Some
element of `R[X]/(Φ_m)` is congruent to all of these modulo `n`, after applying `φ_p ^ v_p(m)` to
its coefficients over `R̂_p`. -/
private theorem exists_forall_natCast_dvd_sub_map_completedEtaleFrobenius_pow (m : ℕ+) {n : ℕ}
    (hn : n ≠ 0) (z : ∀ p : Nat.Primes,
      AdjoinRoot (cyclotomic (m : ℕ) (AdicCompletion (span {((p : ℕ) : R)}) R))) :
    ∃ a : AdjoinRoot (cyclotomic (m : ℕ) R), ∀ p : Nat.Primes,
      haveI : Fact (p : ℕ).Prime := ⟨p.property⟩
      (n : AdjoinRoot _) ∣ z p - AdjoinRoot.map
        ((isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R ^ (m : ℕ).factorization p).comp
          (algebraMap R _)) _ _ (map_cyclotomic (m : ℕ) _).symm.dvd a := by
  have (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩
  refine AdjoinRoot.exists_forall_natCast_dvd_sub_map (fun p ↦ ?_)
    (fun p ↦ (map_cyclotomic (m : ℕ) _).symm) hn z
  rw [RingHom.coe_pow]
  exact (IsFrobeniusLift.completedEtaleFrobenius_bijective_of_etale_int
    (p : ℕ) R).surjective.iterate _

/-- **Approximation in the arithmetic Habiro ring.** Let `R` be étale over `ℤ`. A family `f` over
`R` is congruent modulo `P_{R,N}` to an element of the arithmetic Habiro ring exactly when, for
every prime `p`, its image over the `p`-adic completion of `R` is congruent modulo `P_{R̂_p,N}` to a
family glued along the Frobenius of that completion. -/
theorem exists_mem_arithmeticHabiroRing_sub_mem_weightIdeal_iff {N : ℕ} {f : TaylorProduct R} :
    (∃ g ∈ arithmeticHabiroRing R, g - f ∈ weightIdeal R N) ↔ ∀ (p : ℕ) [Fact p.Prime],
      ∃ g ∈ padicHabiroRing p (isFrobeniusLift_id_int.completedEtaleFrobenius R),
        g - TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f ∈
          weightIdeal _ N := by
  refine ⟨fun ⟨g, hg, h⟩ p _ ↦
    ⟨_, mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing.1 hg p, ?_⟩, fun h ↦ ?_⟩
  · rw [← map_sub]
    exact map_mem_weightIdeal _ h
  -- At `p`, untwisting applies `φ_p ^ v_p(m)` to the image of the component of order `m`.
  let φ (p : ℕ) [Fact p.Prime] := isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R
  let u (p : Nat.Primes) (m : ℕ+) (_ : m ∈ (Set.univ : Set ℕ+)) :
      AdjoinRoot (cyclotomic (m : ℕ) R) →+*
        AdjoinRoot (cyclotomic (m : ℕ) (AdicCompletion (span {((p : ℕ) : R)}) R)) :=
    haveI : Fact (p : ℕ).Prime := ⟨p.property⟩
    AdjoinRoot.map ((φ p ^ (m : ℕ).factorization p).comp (algebraMap R _)) _ _
      (map_cyclotomic (m : ℕ) _).symm.dvd
  have hu (p : ℕ) [hp : Fact p.Prime] (g : TaylorProduct R) (m : ℕ+) :
      PowerSeries.map (u ⟨p, hp.out⟩ m trivial) (g m) =
        padicTwist p (φ p) (TaylorProduct.map (algebraMap R _) g) m := by
    rw [padicTwist_apply, TaylorProduct.map_map, TaylorProduct.map_apply]
  have (p : Nat.Primes) :
      Module.IsTorsionFree ℤ (AdicCompletion (span {((p : ℕ) : R)}) R) :=
    have : Module.IsTorsionFree ℤ R := inferInstance
    AdicCompletion.isTorsionFree_int_span_natCast (M := R) (p : ℕ) (R := R)
  have hf (p : Nat.Primes) : ∃ x : CycloCompletion (AdicCompletion (span {((p : ℕ) : R)}) R)
      {n | 0 < n}, ∀ (m : ℕ+) (h : m ∈ Set.univ) (k : ℕ), (m : ℕ) * (k + 1) < N →
        u p m h (PowerSeries.coeff k (f m)) =
          PowerSeries.coeff k (taylorAt m.pos _ (aeval_root_cyclotomic _ _ m) x) := by
    have : Fact (p : ℕ).Prime := ⟨p.property⟩
    obtain ⟨g, hg, hgf⟩ := h p
    obtain ⟨x, hx⟩ :=
      mem_padicHabiroRing_id_iff_exists_taylorAt.1 (padicTwist_mem_padicHabiroRing hg)
    refine ⟨x, fun m hm k hk ↦ ?_⟩
    have := PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1
      (padicTwist_mem_weightIdeal (p := p) (φ p) hgf) m k hk
    rw [map_sub, Pi.sub_apply, map_sub, sub_eq_zero] at this
    rw [hx, this, ← hu p f m, PowerSeries.coeff_map]
  obtain ⟨g, hgf, hg⟩ := exists_sub_mem_weightIdeal_forall_taylorAt_eq u
    (fun p ↦ ⟨1, fun m ↦ ⟨fun _ ↦ map_one _, fun h ↦ absurd (Set.mem_univ m) h⟩⟩)
    (fun m n hn z ↦ (exists_forall_natCast_dvd_sub_map_completedEtaleFrobenius_pow m hn z).imp
      fun _ ha p _ ↦ ha p) hf
  refine ⟨g, mem_arithmeticHabiroRing_iff_padicTwist_mem_padicHabiroRing.2 fun p hp ↦
    mem_padicHabiroRing_id_iff_exists_taylorAt.2 ?_, PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.2
      (PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1 hgf)⟩
  obtain ⟨x, hx⟩ := hg ⟨p, hp.out⟩
  exact ⟨x, fun m ↦ (hx m trivial).trans (hu p g m)⟩

end TauCeti
