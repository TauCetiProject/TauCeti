/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
public import TauCeti.RingTheory.Etale.SimultaneousRoots
import TauCeti.Algebra.Polynomial.Monic

/-!
# Simultaneous Artin–Schreier equations

A finite family of equations `xᵢ ^ q - xᵢ = bᵢ` with `q` zero in the base ring has
a solution over a single faithfully flat finite étale algebra. In particular one can solve
an additive Frobenius equation on all entries of a matrix on the same cover.

Over a ring without nonsplit finite étale covers every such equation already has a solution in the
ring itself.

## Main results

* `TauCeti.exists_faithfullyFlat_finite_etale_forall_pow_sub_self_eq`: solving a finite family of
  equations over one cover.
* `TauCeti.IsFiniteEtaleSplit.exists_pow_sub_self_eq`: solving an equation in a ring without
  nonsplit finite étale covers.
-/

public section

open Polynomial

universe u

namespace TauCeti

/-- Simultaneously solve finitely many Artin–Schreier equations over a faithfully flat
finite étale algebra. The exponent can be any natural number vanishing in `R`. -/
theorem exists_faithfullyFlat_finite_etale_forall_pow_sub_self_eq {R : Type u} [CommRing R]
    {ι : Type*} [Finite ι] {q : ℕ} (hc : (q : R) = 0) (b : ι → R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Module.Finite R S) (_ : Algebra.Etale R S), ∃ x : ι → S,
        ∀ i, x i ^ q - x i = algebraMap R S (b i) := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      b, fun _ ↦ Subsingleton.elim _ _⟩
  by_cases hq0 : q = 0
  · subst q
    exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun i ↦ 1 - b i, fun i ↦ by simp⟩
  have hq1 : q ≠ 1 := by
    rintro rfl
    simp at hc
  have hq : 1 < q := by omega
  let f := fun i ↦ X ^ q - X - C (b i)
  have hm (i : ι) : (f i).Monic := monic_X_pow_sub_X_sub_C (b i) hq
  have hs (i : ι) : (f i).Separable := by
    simpa [f, sub_eq_add_neg] using
      separable_C_mul_X_pow_add_C_mul_X_add_C (1 : R) (-1) (-b i) hc isUnit_one.neg
  have hd (i : ι) : 0 < (f i).natDegree := by
    rw [natDegree_sub_C, natDegree_X_pow_sub_X hq]
    exact Nat.zero_lt_of_lt hq
  obtain ⟨S, _, _, _, _, _, x, hx⟩ :=
    exists_faithfullyFlat_finite_etale_forall_aeval_eq_zero f hm hs hd
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, x,
    fun i ↦ sub_eq_zero.mp ?_⟩
  simpa [f] using hx i

/-- **Artin–Schreier equations over a ring without nonsplit finite étale covers.** If `R` has no
nonsplit finite étale covers and `q` vanishes in `R`, then `x ^ q - x = b` has a solution in `R` for
every `b`. -/
theorem IsFiniteEtaleSplit.exists_pow_sub_self_eq {R : Type u} [CommRing R] [IsFiniteEtaleSplit R]
    {q : ℕ} (hc : (q : R) = 0) (b : R) : ∃ x : R, x ^ q - x = b := by
  obtain ⟨S, _, _, _, _, _, x, hx⟩ :=
    exists_faithfullyFlat_finite_etale_forall_pow_sub_self_eq hc fun _ : Unit ↦ b
  -- the cover has a section, which carries the solution over the cover to one in `R`
  obtain ⟨s⟩ := isFiniteEtaleSplit_iff_exists_section.1 ‹IsFiniteEtaleSplit R› S
  exact ⟨s (x ()), by rw [← map_pow, ← map_sub, hx, AlgHom.commutes, Algebra.algebraMap_self_apply]⟩

end TauCeti
