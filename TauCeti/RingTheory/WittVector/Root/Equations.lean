/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.WittVector.Identities
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Equations adjoining Teichmüller representatives

Write `[y]` for the Teichmüller lift. To make `a` into a Teichmüller representative modulo
`ξ = p + [P]v`, solve `[y] = a + ξz` in Witt vectors. Setting `b = a + [P]vz` determines
`y = b₀`, so it suffices to equate the positive coordinates of `pz` and `[b₀] - b`.
Modulo `P` these equations have the form `zₙ^p = ([a₀] - a)ₙ₊₁`. Translating the variables
by constants makes their reductions pure powers.

Over a perfect solution ring this gives compatible roots modulo `ξ` by taking the
Teichmüller lifts of the successive roots of `y`. The equations give a direct approach
to the root-adjoining step in the proof of Bhatt and Scholze, *Prisms and prismatic
cohomology*, Theorem 7.4. Compare the perfect prismatic envelope for the linear polynomial
`t - a` in L. Navarro Chafloque, *On perfectoid ideals*, Lemma 4.10.
-/

public section

namespace WittVector

open MvPolynomial

universe u v

variable (p : ℕ) [Fact p.Prime] {k ι : Type u} [CommRing k] [CharP k p]

/-- A system of polynomial equations reducing to the `p`-th powers of the variables modulo
`P`, whose solutions give Teichmüller representatives for an arbitrary family of Witt vectors
modulo `p + [P]v`. -/
theorem exists_rootEquations (P : k) (v : WittVector p k) (a : ι → WittVector p k)
    (hF : Function.Surjective (_root_.frobenius k p)) :
    ∃ (σ : Type u) (e : σ → MvPolynomial σ k),
      (∀ i, C P ∣ e i - X i ^ p) ∧
      ∀ (T : Type v) [CommRing T] (f : MvPolynomial σ k →+* T), (∀ i, f (e i) = 0) →
        ∀ j, ∃ y : T, map (f.comp C) ((p : WittVector p k) + teichmuller p P * v) ∣
          teichmuller p y - map (f.comp C) (a j) := by
  choose r hr using (show ∀ x : k, ∃ y : k, y ^ p = x from hF)
  let R := MvPolynomial (ι × ℕ) k
  let c (j : ι) (n : ℕ) := (teichmuller p ((a j).coeff 0) - a j).coeff (n + 1)
  let z (j : ι) : WittVector p R := mk p fun n ↦
    X (j, n) + C (r (c j n))
  let b (j : ι) : WittVector p R := map C (a j) + map C (teichmuller p P * v) * z j
  let d (j : ι) := teichmuller p ((b j).coeff 0) - b j
  let e (i : ι × ℕ) := (z i.1 * p).coeff (i.2 + 1) - (d i.1).coeff (i.2 + 1)
  refine ⟨ι × ℕ, e, ?_, ?_⟩
  · rintro ⟨j, n⟩
    let q := Ideal.Quotient.mk (Ideal.span {(C P : R)})
    have hq : q (C P) = 0 := Ideal.Quotient.mk_singleton_self _
    have hb : map q (b j) = map (q.comp C) (a j) := by
      simp only [b, map_add, map_mul, map_teichmuller, hq, teichmuller_zero,
        zero_mul, add_zero, WittVector.map_comp, RingHom.comp_apply]
    have hd : q ((d j).coeff (n + 1)) = q (C (c j n)) := by
      rw [← map_coeff, ← RingHom.comp_apply q C]
      unfold d c
      rw [← map_coeff, map_sub, map_teichmuller, ← map_coeff, hb, map_sub,
        map_teichmuller, map_coeff]
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    dsimp only [e]
    rw [map_sub, hd, mul_charP_coeff_succ]
    unfold z
    rw [coeff_mk, add_pow_char, ← map_pow, hr, map_add, add_sub_cancel_right]
  · intro T _ f hf j
    have he : map f (z j * (p : WittVector p R)) = map f (d j) := by
      refine ext fun n ↦ ?_
      rw [map_coeff, map_coeff]
      cases n with
      | zero =>
        rw [mul_charP_coeff_zero, show (d j).coeff 0 = 0 by
          unfold d
          rw [← constantCoeff_apply, map_sub, constantCoeff_apply, teichmuller_coeff_zero,
            constantCoeff_apply, sub_self]]
      | succ n => exact sub_eq_zero.mp ((map_sub f _ _).symm.trans (hf (j, n)))
    refine ⟨f ((b j).coeff 0), map f (z j), ?_⟩
    unfold d at he
    rw [map_sub, map_teichmuller, eq_sub_iff_add_eq] at he
    rw [← he, map_add (map (f.comp C)), map_natCast, add_mul, map_mul, map_natCast,
      mul_comm (map f (z j))]
    unfold b
    rw [sub_eq_iff_eq_add, map_add, map_mul, ← add_assoc, add_right_comm]
    simp only [WittVector.map_comp, RingHom.comp_apply]

end WittVector
