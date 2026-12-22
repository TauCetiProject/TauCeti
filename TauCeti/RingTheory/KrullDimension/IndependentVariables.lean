/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.MvPolynomial.Quotient.Variables
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Krull dimension by independent variables

For a proper ideal `I` of a polynomial ring over a field, the dimension of the quotient is the
largest size of a set `T` of variables such that no nonzero polynomial in `I` uses only variables
in `T`. The criterion applies whenever the quotient is of finite type, in particular for any
ideal in finitely many variables. It gives polynomial subrings whose forms can be counted to
bound the Hilbert function from below.

The key point is that `TauCeti.exists_algebraicIndependent_of_le_ringKrullDim` chooses the
independent elements among the given generators, even for quotients that are not domains.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., §9.5,
  Corollary 4, p. 509 (for vanishing ideals).
* B. Braams, `lean-POLY`, `POLY/Groebner/KrullDimension.lean`, for a related formalization.
-/

public section

namespace Ideal

open MvPolynomial

variable {σ k : Type*} [Field k] (I : Ideal (MvPolynomial σ k))
  [Algebra.FiniteType k (MvPolynomial σ k ⧸ I)]

/-- The quotient has dimension at least `n` if and only if some `n` variables support no
nonzero member of `I`. For `n = 0` this tests whether `I` is proper. -/
theorem natCast_le_ringKrullDim_mvPolynomial_quotient_iff {n : ℕ} :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ k ⧸ I) ↔
      ∃ T : Set σ, T.ncard = n ∧ ∀ p ∈ I, (p.vars : Set σ) ⊆ T → p = 0 := by
  constructor
  · intro hn
    obtain ⟨x, hx, hind⟩ := TauCeti.exists_algebraicIndependent_of_le_ringKrullDim k
      I.adjoin_range_quotient_mk_X_eq_top hn
    -- Lift the chosen classes to distinct variable indices.
    choose f hf using hx
    have hinj : Function.Injective f := fun i j hij ↦ hind.injective <| by
      rw [← hf i, ← hf j, hij]
    refine ⟨Set.range f, by rw [Set.ncard_range_of_injective hinj, Nat.card_fin],
      I.algebraicIndepOn_quotient_mk_X_iff.mp ?_⟩
    refine (algebraicIndependent_equiv' (Equiv.ofInjective f hinj) (g := x) ?_).mp hind
    exact funext hf
  · rintro ⟨T, rfl, hT⟩
    rw [← Nat.card_coe_set_eq]
    exact (I.algebraicIndepOn_quotient_mk_X_iff.mpr hT).natCard_le_ringKrullDim

/-- The Krull dimension of a nonzero polynomial quotient of finite type is the **maximum**
number of variables supporting no nonzero member of the ideal. -/
theorem isGreatest_ncard_independentVariables (hI : I ≠ ⊤) :
    IsGreatest {d : WithBot ℕ∞ | ∃ T : Set σ, (T.ncard : WithBot ℕ∞) = d ∧
      ∀ p ∈ I, (p.vars : Set σ) ⊆ T → p = 0} (ringKrullDim (MvPolynomial σ k ⧸ I)) := by
  have hnt := Quotient.nontrivial_iff.mpr hI
  have hfin := TauCeti.finiteRingKrullDim_of_finiteType k (MvPolynomial σ k ⧸ I)
  constructor
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim (MvPolynomial σ k ⧸ I) = n :=
      ⟨_, Order.krullDim_eq_length_of_finiteDimensionalOrder⟩
    obtain ⟨T, hcard, hT⟩ := I.natCast_le_ringKrullDim_mvPolynomial_quotient_iff.mp hn.ge
    exact ⟨T, by rw [hcard, hn], hT⟩
  · rintro _ ⟨T, rfl, hT⟩
    exact I.natCast_le_ringKrullDim_mvPolynomial_quotient_iff.mpr ⟨T, rfl, hT⟩

end Ideal
