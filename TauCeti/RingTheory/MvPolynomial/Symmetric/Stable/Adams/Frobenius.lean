/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
import TauCeti.RingTheory.MvPolynomial.Expand

/-!
# The Adams operations lift Frobenius

Over `ℤ`, the Adams operation `ψ_p` of `TauCeti.SymmetricFunction.adams` for a prime `p` lifts the
Frobenius of `Λ / p Λ`: `ψ_p f ≡ f^p` modulo `p Λ`. Every monomial coordinate of `ψ_p f - f^p` is
a coefficient of `expand p g - g^p` for the specialization `g` of `f` to a finite alphabet, and
these are divisible by `p`.

## Main results

* `TauCeti.SymmetricFunction.natCast_dvd_adams_sub_pow`: over `ℤ`, `ψ_p f - f^p` lies in `p Λ`
  for a prime `p`.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Exercises 2.9.9
  and 2.9.10: the congruence `ψ_p f ≡ f^p` modulo `p`.
-/

public section

namespace TauCeti

open _root_.MvPolynomial

namespace SymmetricFunction

/-- A symmetric function over `ℤ` whose coordinates in a basis are all divisible by `p` is
divisible by `p`. -/
private theorem natCast_dvd_of_forall_dvd_repr {ι : Type*}
    (b : Module.Basis ι ℤ (SymmetricFunction ℤ)) (p : ℕ) {y : SymmetricFunction ℤ}
    (h : ∀ i, (p : ℤ) ∣ b.repr y i) : (p : SymmetricFunction ℤ) ∣ y := by
  obtain ⟨c, hc⟩ : b.repr y ∈ Set.range (Finsupp.mapRange ((p : ℤ) * ·) (mul_zero _)) := by
    rw [Finsupp.range_mapRange]
    exact fun i => (h i).imp fun _ hi => hi.symm
  have hpc : Finsupp.mapRange ((p : ℤ) * ·) (mul_zero _) c = (p : ℤ) • c :=
    Finsupp.ext fun _ => by simp
  refine ⟨b.repr.symm c, ?_⟩
  rw [← b.repr.symm_apply_apply y, ← hc, hpc, map_smul, natCast_zsmul, nsmul_eq_mul]

/-- **The Adams operation lifts Frobenius**: over `ℤ`, `ψ_p f - f^p` lies in `p Λ` for every prime
`p` and every symmetric function `f`. -/
theorem natCast_dvd_adams_sub_pow (p : ℕ) [Fact p.Prime] (x : SymmetricFunction ℤ) :
    (p : SymmetricFunction ℤ) ∣ adams ℤ p x - x ^ p := by
  refine natCast_dvd_of_forall_dvd_repr (monomialBasis ℤ) p fun μ => ?_
  -- the monomial coordinate at `μ` is a coefficient of `expand p g - g ^ p` in some alphabet
  set g := specialization ℤ μ.2.parts.card x
  have hg : specialization ℤ μ.2.parts.card (adams ℤ p x - x ^ p) = expand p g - g ^ p := by
    simp [g]
  obtain ⟨q, hq⟩ := MvPolynomial.natCast_dvd_expand_sub_pow p g
  rw [monomialBasis_repr_eq_coeff_specialization _ μ le_rfl, hg, hq, ← C_eq_natCast, coeff_C_mul]
  exact dvd_mul_right _ _

end SymmetricFunction

end TauCeti
