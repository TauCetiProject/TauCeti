/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Walls
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing
import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant

/-!
# Antisymmetric polynomials vanishing on relatively open wall pieces

Over a domain with a perfect T1 topology, vanishing on a nonempty relatively open piece of the
wall `x i = x j` implies divisibility by `X i - X j`. In particular, an antisymmetric homogeneous
polynomial of the required degree factors as the labelwise Vandermonde product times a Levi block
form if it vanishes on such a piece of one non-compact wall per label whenever both blocks are
nonempty. The factorization also implies vanishing on every within-label wall.
-/

public section

namespace TauCeti

open Equiv MvPolynomial

open scoped Classical in
/-- A homogeneous polynomial of degree `|Φ| · N (N - 1) / 2 + 1`, antisymmetric under the Levi
Weyl group, is a Vandermonde product times a block form if, whenever both blocks are nonempty,
it vanishes on a nonempty relatively open piece of a non-compact wall for each label. -/
theorem exists_eq_prod_vandermonde_mul_leviBlockForm_of_vanishesOn {R Φ : Type*}
    [CommRing R] [IsDomain R] [TopologicalSpace R] [T1Space R] [PerfectSpace R]
    [Fintype Φ] {N p : ℕ} (h2 : (2 : R) ≠ 0) {P : MvPolynomial (Φ × Fin N) R}
    (hP : P.IsHomogeneous (Fintype.card Φ * (N * (N - 1) / 2) + 1))
    (hanti : ∀ w ∈ leviWeylGroup Φ N p, rename w P = Perm.sign w • P)
    (hwall : ∀ τ, 0 < p → p < N → ∃ a b : Fin N, (a : ℕ) < p ∧ p ≤ (b : ℕ) ∧
      ∃ U : Set {x : (Φ × Fin N) → R // x (τ, b) = x (τ, a)},
        IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, eval x.val P = 0) :
    ∃ α β : Φ → R,
      P = prodVandermonde Φ N R * leviBlockForm N p α β := by
  refine exists_eq_prod_vandermonde_mul_leviBlockForm (IsRegular.of_ne_zero h2).left hP hanti
    fun τ hp hpN ↦ ?_
  obtain ⟨a, b, ha, hb, U, hU, hne, hzero⟩ := hwall τ hp hpN
  exact ⟨a, b, ha, hb, P.X_sub_X_dvd_of_vanishesOn hU hne hzero⟩

open scoped Classical in
/-- Among antisymmetric homogeneous polynomials of degree `|Φ| · N (N - 1) / 2 + 1`, the
polynomials vanishing on the prescribed nonempty relatively open pieces of one non-compact wall
per label are exactly the labelwise Vandermonde product times a Levi block form. -/
theorem vanishesOn_iff_exists_eq_prod_vandermonde_mul_leviBlockForm {R Φ : Type*}
    [CommRing R] [IsDomain R] [TopologicalSpace R] [T1Space R] [PerfectSpace R]
    [Fintype Φ] {N p : ℕ} (h2 : (2 : R) ≠ 0) {P : MvPolynomial (Φ × Fin N) R}
    (hP : P.IsHomogeneous (Fintype.card Φ * (N * (N - 1) / 2) + 1))
    (hanti : ∀ w ∈ leviWeylGroup Φ N p, rename w P = Perm.sign w • P)
    {a b : Φ → Fin N} (ha : ∀ τ, (a τ : ℕ) < p) (hb : ∀ τ, p ≤ (b τ : ℕ))
    {U : ∀ τ, Set {x : (Φ × Fin N) → R // x (τ, b τ) = x (τ, a τ)}}
    (hU : ∀ τ, IsOpen (U τ)) (hne : ∀ τ, (U τ).Nonempty) :
    (∀ τ, ∀ x ∈ U τ, eval x.val P = 0) ↔
      ∃ α β : Φ → R, P = prodVandermonde Φ N R * leviBlockForm N p α β := by
  constructor
  · intro h
    exact exists_eq_prod_vandermonde_mul_leviBlockForm_of_vanishesOn h2 hP hanti
      fun τ _ _ ↦ ⟨a τ, b τ, ha τ, hb τ, U τ, hU τ, hne τ, h τ⟩
  · rintro ⟨α, β, rfl⟩ τ x _
    have hab : a τ < b τ := Fin.lt_def.2 (lt_of_lt_of_le (ha τ) (hb τ))
    obtain ⟨q, hq⟩ := X_sub_X_dvd_prodVandermonde (R := R) τ hab.ne
    simp [hq, x.property]

end TauCeti
