/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Ideal.Pointwise
import TauCeti.Algebra.Polynomial.Module.Regular
import TauCeti.RingTheory.Invariant.Basic

/-!
# Derivations over the invariants vanish at a prime with trivial inertia

Let a finite group `G` act on a commutative ring `B`, and let `φ : B → L` be a ring map to a
domain whose kernel lies in an ideal `Q` of `B` with trivial inertia group: every nonidentity
`γ : G` moves some element of `B` off itself modulo `Q`. Then every derivation `δ : B → L` that
vanishes on the invariant elements of `B` is zero (`Derivation.eq_zero_of_inertia_eq_bot`).
The derivation may be taken over any base ring, and no hypothesis on the residue fields or on the
characteristic is needed. For `L` the fraction field of `B ⧸ Q`, with `Q` prime, this is the
vanishing of the derivations of `B` over its invariants into the residue field at `Q`, the
infinitesimal form of the unramifiedness of `B` at `Q` over the invariants.

The proof is the orbit polynomial argument, run over the polynomial ring `B[t]`. If an element
`c` has all its displacements `c - γ • c`, `γ ≠ 1`, outside the kernel of `φ`, then applying `δ`
to the orbit polynomial `p = ∏ γ, (X - γ • c)`, whose coefficients are invariant, gives
`φ (p' (c)) δ c = 0` with `p' (c) = ∏_{γ ≠ 1} (c - γ • c)`, so `δ c = 0`. A single such element
need not exist in `B` when the residue field is small, but one exists in `B[t]`: for `b₀ : B` and
elements `b γ` moved off themselves modulo `Q` by `γ`, the polynomial
`c = b₀ + ∑ γ, b γ t ^ (k γ)` with distinct exponents `k γ ≥ 1` has the displacement
`b γ - γ • b γ` as its coefficient of `t ^ (k γ)`. The derivation extends coefficientwise to `B[t]`
(Mathlib's `Derivation.mapCoeffs`), and polynomials with coefficients in a domain act injectively
on polynomials (McCoy's theorem, `PolynomialModule.isSMulRegular_iff`). The constant coefficient
of `δ c = 0` is `δ b₀ = 0`.

## Main results

* `Derivation.eq_zero_of_inertia_eq_bot`: a derivation into a domain, vanishing on the invariant
  elements, is zero when the kernel of `B → L` lies in an ideal with trivial inertia group.

## References

* D. J. Benson, *Polynomial Invariants of Finite Groups*, Cambridge University Press (1993),
  § 5.4 and the second proof of Theorem 7.2.1, where the triviality of the inertia groups at the
  primes of height one makes the different trivial.
* [Stacks Project, Group actions and integral closure](https://stacks.math.columbia.edu/tag/0BRE)
  for the orbit polynomial.
-/

public section

open Polynomial

namespace Derivation

variable {R B L G : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommRing L] [Algebra B L]
  [Module R L] [Group G] [MulSemiringAction G B]

/-- A derivation that vanishes on the invariant elements, extended coefficientwise to polynomials,
vanishes on the invariant polynomials. -/
private theorem mapCoeffs_eq_zero_of_forall_smul_eq (δ : Derivation R B L)
    (hδ : ∀ b : B, (∀ g : G, g • b = b) → δ b = 0) {y : B[X]} (hy : ∀ g : G, g • y = y) :
    δ.mapCoeffs y = 0 := by
  ext n
  rw [mapCoeffs_apply]
  exact hδ _ fun g ↦ by rw [← AddMonoidAlgebra.coeff_smul_apply, hy g]

/-- If every displacement `c - γ • c`, `γ ≠ 1`, of a polynomial `c` has a coefficient outside the
kernel of `B → L`, a derivation vanishing on the invariant elements kills `c` once extended
coefficientwise to polynomials: the orbit polynomial of `c` has invariant coefficients and its
derivative at `c` is the product of the displacements, which acts injectively. -/
private theorem mapCoeffs_eq_zero_of_forall_map_sub_smul_ne_zero [Finite G] [IsDomain L]
    (δ : Derivation R B L) (hδ : ∀ b : B, (∀ g : G, g • b = b) → δ b = 0) {c : B[X]}
    (hc : ∀ γ : G, γ ≠ 1 → (c - γ • c).map (algebraMap B L) ≠ 0) : δ.mapCoeffs c = 0 := by
  classical
  cases nonempty_fintype G
  set D := δ.mapCoeffs
  have h := D.apply_eval_eq c (MulSemiringAction.charpoly G c)
  have hcoeff : D.mapCoeffs (MulSemiringAction.charpoly G c) = 0 := by
    refine PolynomialModule.ext (Finsupp.ext fun n ↦ ?_)
    simpa using mapCoeffs_eq_zero_of_forall_smul_eq δ hδ (MulSemiringAction.smul_coeff_charpoly c n)
  rw [MulSemiringAction.eval_charpoly, map_zero, hcoeff, map_zero, zero_add,
    TauCeti.MulSemiringAction.eval_derivative_charpoly] at h
  -- The product of the displacements has a coefficient outside the kernel, so it is regular.
  have hprod : (∏ γ ∈ Finset.univ.erase (1 : G), (c - γ • c)).map (algebraMap B L) ≠ 0 := by
    rw [Polynomial.map_prod, Finset.prod_ne_zero_iff]
    exact fun γ hγ ↦ hc γ (Finset.ne_of_mem_erase hγ)
  obtain ⟨i, hi⟩ :
      ∃ i, algebraMap B L ((∏ γ ∈ Finset.univ.erase (1 : G), (c - γ • c)).coeff i) ≠ 0 := by
    by_contra! h
    exact hprod (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ by simpa using h i))
  have hreg : IsSMulRegular (PolynomialModule B L) (∏ γ ∈ Finset.univ.erase (1 : G), (c - γ • c)) :=
    PolynomialModule.isSMulRegular_iff.2 fun m hm ↦ by simpa [Algebra.smul_def, hi] using hm i
  exact hreg (h.symm.trans (smul_zero _).symm)

/-- **Derivations over the invariants vanish at a prime with trivial inertia.** Let a finite group
`G` act on `B`, let `B → L` be a ring map to a domain whose kernel lies in an ideal `Q` with trivial
inertia group, and let `δ : B → L` be a derivation, over any base, vanishing on the invariant
elements of `B`. Then `δ = 0`. No hypothesis on the residue fields is needed. -/
theorem eq_zero_of_inertia_eq_bot [IsDomain L] [Finite G] (Q : Ideal B) (hQ : Q.inertia G = ⊥)
    (hL : ∀ x, algebraMap B L x = 0 → x ∈ Q) (δ : Derivation R B L)
    (hδ : ∀ b : B, (∀ g : G, g • b = b) → δ b = 0) : δ = 0 := by
  classical
  cases nonempty_fintype G
  -- Every nonidentity `γ` moves some `b γ` off itself modulo the kernel of `B → L`.
  have hmove (γ : G) (hγ : γ ≠ 1) : ∃ b : B, algebraMap B L (b - γ • b) ≠ 0 := by
    by_contra! h
    refine hγ (Subgroup.mem_bot.1 (hQ ▸ Ideal.mem_inertia.2 fun x ↦ ?_))
    rw [← neg_sub]
    exact Q.neg_mem_iff.2 (hL _ (h x))
  choose! b hb using hmove
  ext b₀
  -- The polynomial `b₀ + ∑ γ, b γ t ^ (k γ)` with distinct exponents `k γ ≥ 1`.
  let k : G → ℕ := fun γ ↦ Fintype.equivFin G γ + 1
  let c : B[X] := C b₀ + ∑ γ, monomial (k γ) (b γ)
  have hck (γ : G) : c.coeff (k γ) = b γ := by
    simp [c, k, coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  have hc (γ : G) (hγ : γ ≠ 1) : (c - γ • c).map (algebraMap B L) ≠ 0 := fun h ↦ hb γ hγ <| by
    simpa [hck] using congr(($h).coeff (k γ))
  have h := congr(($(mapCoeffs_eq_zero_of_forall_map_sub_smul_ne_zero δ hδ hc)).coeff 0)
  simpa [c, coeff_monomial] using h

end Derivation
