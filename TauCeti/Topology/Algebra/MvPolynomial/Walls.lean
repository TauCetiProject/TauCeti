/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Walls
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Antisymmetric polynomials vanishing on relatively open wall pieces

Over a domain with a perfect T1 topology, vanishing on a nonempty relatively open piece of the
wall `x i = x j` implies divisibility by `X i - X j`. In particular, an antisymmetric homogeneous
polynomial of the required degree that vanishes on such a piece of one non-compact wall for each
label factors as the product of the labelwise Vandermonde products and a Levi block form.
-/

public section

namespace TauCeti

open Equiv MvPolynomial

open scoped Classical in
/-- A homogeneous polynomial of degree `|Φ| · N (N - 1) / 2 + 1`, antisymmetric under the Levi
Weyl group, is a Vandermonde product times a block form if for each label it vanishes on a
nonempty relatively open subset of a non-compact wall, for example the simple wall at `p`. -/
theorem exists_eq_prod_vandermonde_mul_leviBlockForm_of_vanishesOn {R Φ : Type*}
    [CommRing R] [IsDomain R] [TopologicalSpace R] [T1Space R] [PerfectSpace R]
    [Fintype Φ] {N p : ℕ} (h2 : (2 : R) ≠ 0) {P : MvPolynomial (Φ × Fin N) R}
    (hP : P.IsHomogeneous (Fintype.card Φ * (N * (N - 1) / 2) + 1))
    (hanti : ∀ w ∈ leviWeylGroup Φ N p, rename w P = Perm.sign w • P)
    (hwall : ∀ τ, ∃ a b : Fin N, (a : ℕ) < p ∧ p ≤ (b : ℕ) ∧
      ∃ U : Set {x : (Φ × Fin N) → R // x (τ, b) = x (τ, a)},
        IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, eval x.val P = 0) :
    ∃ α β : Φ → R,
      P = prodVandermonde Φ N R * leviBlockForm N p α β := by
  refine exists_eq_prod_vandermonde_mul_leviBlockForm h2 hP hanti fun τ ↦ ?_
  obtain ⟨a, b, ha, hb, U, hU, hne, hzero⟩ := hwall τ
  exact ⟨a, b, ha, hb, P.X_sub_X_dvd_of_vanishesOn hU hne hzero⟩

end TauCeti
