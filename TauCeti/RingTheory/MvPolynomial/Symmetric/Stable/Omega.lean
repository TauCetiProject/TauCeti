/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.GeneratingSeries
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Map
import TauCeti.Algebra.Ring.Parity
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The involution `ω` and the free generation of the symmetric functions by the `h_r`

The generating functions `H(t) = ∑ hₙ tⁿ` and `E(t) = ∑ eₙ tⁿ` of the complete homogeneous and
elementary symmetric functions satisfy `H(t) E(-t) = 1`, that is
`∑_{i + j = m} (-1)ʲ hᵢ eⱼ = 0` for `m > 0`
(`TauCeti.SymmetricFunction.sum_antidiagonal_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm`).
This relation is symmetric in `e` and `h`.

Since the `e_r` are free polynomial generators of the ring `Λ_R` of symmetric functions, there is a
unique algebra endomorphism `ω` of `Λ_R` sending each `e_r` to `h_r`. Applying `ω` to the relation
above and comparing with the relation itself shows by induction that `ω` also sends each `h_r` to
`e_r`. Hence `ω` is an involution, and in particular an algebra automorphism of `Λ_R`. It follows
that the complete homogeneous symmetric functions `h₁, h₂, …` are free polynomial generators of
`Λ_R` as well.

On the power sums, `ω(pₙ) = (-1)ⁿ⁺¹ pₙ` for `n ≥ 1`. For the generating function
`P(t) = ∑_{n ≥ 1} pₙ tⁿ⁻¹` of the power sums, Newton's identities say `H'(t) = P(t) H(t)` and
`E'(t) = P(-t) E(t)` (`TauCeti.SymmetricFunction.derivative_hsymmSeries`,
`TauCeti.SymmetricFunction.derivative_esymmSeries`). Applying `ω` to the first gives
`E'(t) = ω(P)(t) E(t)`. Since `E(t)` is invertible, `ω(P)(t) = P(-t)`. No division is needed, so
this holds over every commutative ring.

## Main definitions

* `TauCeti.SymmetricFunction.hsymmAlgHom R`: the algebra homomorphism `R[X₀, X₁, …] → Λ_R` sending
  `X r` to `h_(r + 1)`.
* `TauCeti.SymmetricFunction.omega R`: the involution `ω` of `Λ_R`, an algebra automorphism
  exchanging `e_r` and `h_r`.
* `TauCeti.SymmetricFunction.hsymmAlgEquiv R`: the free generation of `Λ_R` by the `h_r`, as an
  algebra equivalence.

## Main results

* `TauCeti.SymmetricFunction.omega_of_stableEsymm`,
  `TauCeti.SymmetricFunction.omega_of_stableHsymm`: `ω(e_r) = h_r` and `ω(h_r) = e_r`.
* `TauCeti.SymmetricFunction.omega_omega`, `TauCeti.SymmetricFunction.omega_symm`: `ω² = id`.
* `TauCeti.SymmetricFunction.map_omega_hsymmSeries`,
  `TauCeti.SymmetricFunction.map_omega_esymmSeries`,
  `TauCeti.SymmetricFunction.map_omega_psumSeries`: on generating series, `ω(H(t)) = E(t)`,
  `ω(E(t)) = H(t)` and `ω(P(t)) = P(-t)`.
* `TauCeti.SymmetricFunction.omega_of_stablePsum`: `ω(pₙ) = (-1)ⁿ⁺¹ pₙ` for `n ≠ 0`.
* `TauCeti.SymmetricFunction.omega_pow_of_stablePsum`: `ωᵈ(pₙ) = ((-1)ⁿ⁺¹)ᵈ pₙ` for `n ≠ 0`.
* `TauCeti.SymmetricFunction.omega_of_stablePsumPart`: `ω(p_μ) = (-1)^(|μ| - ℓ(μ)) p_μ` for the
  power-sum product `p_μ` of a partition `μ`.
* `TauCeti.SymmetricFunction.hsymmAlgHom_injective`,
  `TauCeti.SymmetricFunction.hsymmAlgHom_surjective`: the `h_r` are algebraically independent
  generators of `Λ_R`.
* `TauCeti.SymmetricFunction.esymmAlgEquiv_trans_omega`,
  `TauCeti.SymmetricFunction.hsymmAlgEquiv_trans_omega`: `ω` carries the free generation by the
  `e_r` to the free generation by the `h_r`, and back.
* `TauCeti.SymmetricFunction.ringHom_ext_of_stableHsymm`,
  `TauCeti.SymmetricFunction.algHom_ext_of_stableHsymm`: ring homomorphisms out of `Λ_R` agree once
  they agree on the scalars and the `h_r`, and algebra homomorphisms out of `Λ_R` agree
  once they agree on the `h_r`.
* `TauCeti.SymmetricFunction.map_hsymmAlgHom`, `TauCeti.SymmetricFunction.hsymmAlgEquiv_symm_map`,
  `TauCeti.SymmetricFunction.map_omega`: the change of coefficients
  `TauCeti.SymmetricFunction.map` commutes with polynomial evaluation at the `h_r`, with the
  inverse of the free generation by the `h_r`, and with `ω`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: the relation `H(t) E(-t) = 1`, the involution `ω` and the free generation of `Λ` by
  the `h_r`, and the action of `ω` on the power sums.
-/

public section

namespace TauCeti

open MvPolynomial DirectSum Finset

namespace SymmetricFunction

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The algebra homomorphism from polynomials in countably many variables to the symmetric functions
sending the variable `X r` to the complete homogeneous symmetric function `h_(r + 1)`. -/
noncomputable def hsymmAlgHom : MvPolynomial ℕ R →ₐ[R] SymmetricFunction R :=
  aeval fun r => DirectSum.of _ (r + 1) (stableHsymm R (r + 1))

/-- The variable `X r` is sent to the complete homogeneous symmetric function `h_(r + 1)`. -/
@[simp]
theorem hsymmAlgHom_X (r : ℕ) :
    hsymmAlgHom R (X r) = DirectSum.of _ (r + 1) (stableHsymm R (r + 1)) :=
  aeval_X _ _

/-- In `d` variables, `TauCeti.SymmetricFunction.hsymmAlgHom` substitutes the complete homogeneous
symmetric polynomials. -/
theorem specialization_hsymmAlgHom (d : ℕ) (p : MvPolynomial ℕ R) :
    specialization R d (hsymmAlgHom R p) = aeval (fun r => hsymm (Fin d) R (r + 1)) p := by
  have h : (specialization R d).comp (hsymmAlgHom R) = aeval fun r => hsymm (Fin d) R (r + 1) :=
    MvPolynomial.algHom_ext fun r => by simp
  exact DFunLike.congr_fun h p

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- The algebra endomorphism of the symmetric functions sending `e_r` to `h_r`, before it is known
to be an involution. -/
private noncomputable def omegaAlgHom : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  (hsymmAlgHom R).comp (esymmAlgEquiv R).symm.toAlgHom

private theorem omegaAlgHom_of_stableEsymm (n : ℕ) :
    omegaAlgHom R (DirectSum.of _ n (stableEsymm R n)) = DirectSum.of _ n (stableHsymm R n) := by
  cases n with
  | zero => simp
  | succ r => simp [omegaAlgHom]

private theorem omegaAlgHom_of_stableHsymm (n : ℕ) :
    omegaAlgHom R (DirectSum.of _ n (stableHsymm R n)) = DirectSum.of _ n (stableEsymm R n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain _ | k := n
  · simp
  -- Apply `ω` to `∑ hᵢ (-1)ʲ eⱼ = 0` and compare with `∑ eᵢ (-1)ʲ hⱼ = 0`: the two sums agree
  -- term by term for `i ≤ k`, by induction, so their last terms `ω(h_(k + 1))` and `e_(k + 1)`
  -- agree.
  have h1 := congrArg (omegaAlgHom R)
    (sum_antidiagonal_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R (k + 1))
  have h2 := sum_antidiagonal_of_stableEsymm_mul_neg_one_pow_mul_of_stableHsymm R (k + 1)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, map_zero, map_add, map_sum, map_mul, map_pow,
    map_neg, map_one, omegaAlgHom_of_stableEsymm, Nat.sum_antidiagonal_succ', pow_zero,
    stableEsymm_zero, stableHsymm_zero, of_stableSymmetricOne, mul_one] at h1 h2
  rw [← h2] at h1
  refine add_right_cancel (h1.trans ?_)
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [ih p.1 (by omega)]

private theorem omegaAlgHom_comp_omegaAlgHom :
    (omegaAlgHom R).comp (omegaAlgHom R) = AlgHom.id R (SymmetricFunction R) :=
  algHom_ext fun r => by simp [omegaAlgHom_of_stableEsymm, omegaAlgHom_of_stableHsymm]

/-- **The involution `ω` of the symmetric functions**: the algebra automorphism of `Λ_R` sending
each elementary symmetric function `e_r` to the complete homogeneous symmetric function `h_r`
(`TauCeti.SymmetricFunction.omega_of_stableEsymm`). It is its own inverse
(`TauCeti.SymmetricFunction.omega_symm`), so it also sends `h_r` to `e_r`. -/
noncomputable def omega : SymmetricFunction R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofAlgHom (omegaAlgHom R) (omegaAlgHom R) (omegaAlgHom_comp_omegaAlgHom R)
    (omegaAlgHom_comp_omegaAlgHom R)

/-- **`ω(e_r) = h_r`.** -/
@[simp]
theorem omega_of_stableEsymm (n : ℕ) :
    omega R (DirectSum.of _ n (stableEsymm R n)) = DirectSum.of _ n (stableHsymm R n) :=
  omegaAlgHom_of_stableEsymm R n

/-- **`ω(h_r) = e_r`.** -/
@[simp]
theorem omega_of_stableHsymm (n : ℕ) :
    omega R (DirectSum.of _ n (stableHsymm R n)) = DirectSum.of _ n (stableEsymm R n) :=
  omegaAlgHom_of_stableHsymm R n

/-- **`ω` is an involution.** -/
@[simp]
theorem omega_omega (x : SymmetricFunction R) : omega R (omega R x) = x :=
  DFunLike.congr_fun (omegaAlgHom_comp_omegaAlgHom R) x

/-- `ω` is its own inverse. -/
@[simp]
theorem omega_symm : (omega R).symm = omega R :=
  AlgEquiv.ext fun x => (AlgEquiv.symm_apply_eq _).mpr (omega_omega R x).symm

/-- `ω ∘ ω = id`, as algebra equivalences. -/
@[simp]
theorem omega_trans_omega : (omega R).trans (omega R) = AlgEquiv.refl :=
  AlgEquiv.ext (omega_omega R)

/-- `ω ∘ ω = id`, as algebra homomorphisms. -/
@[simp]
theorem omega_comp_omega :
    (omega R : SymmetricFunction R →ₐ[R] SymmetricFunction R).comp (omega R) =
      AlgHom.id R (SymmetricFunction R) :=
  AlgHom.ext (omega_omega R)

/-- `ω` turns a polynomial in the elementary symmetric functions into the same polynomial in the
complete homogeneous symmetric functions. -/
@[simp]
theorem omega_esymmAlgHom (p : MvPolynomial ℕ R) : omega R (esymmAlgHom R p) = hsymmAlgHom R p := by
  have h : (omega R).toAlgHom.comp (esymmAlgHom R) = hsymmAlgHom R :=
    MvPolynomial.algHom_ext fun r => by simp
  exact DFunLike.congr_fun h p

/-- `ω` turns a polynomial in the complete homogeneous symmetric functions into the same polynomial
in the elementary symmetric functions. -/
@[simp]
theorem omega_hsymmAlgHom (p : MvPolynomial ℕ R) : omega R (hsymmAlgHom R p) = esymmAlgHom R p := by
  rw [← omega_esymmAlgHom, omega_omega]

/-- **The complete homogeneous symmetric functions are algebraically independent.** -/
theorem hsymmAlgHom_injective : Function.Injective (hsymmAlgHom R) := by
  intro p q h
  rw [← omega_esymmAlgHom, ← omega_esymmAlgHom] at h
  exact esymmAlgHom_injective R ((omega R).injective h)

/-- **The complete homogeneous symmetric functions generate the symmetric functions.** -/
theorem hsymmAlgHom_surjective : Function.Surjective (hsymmAlgHom R) := by
  intro x
  obtain ⟨p, hp⟩ := esymmAlgHom_surjective R (omega R x)
  exact ⟨p, by rw [← omega_esymmAlgHom, hp, omega_omega]⟩

/-- **The free generation of the symmetric functions by the `h_r`**: the ring of symmetric
functions over a commutative ring `R` is the polynomial ring over `R` on the complete homogeneous
symmetric functions `h₁, h₂, …`, the variable `X r` representing `h_(r + 1)`. -/
noncomputable def hsymmAlgEquiv : MvPolynomial ℕ R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofBijective (hsymmAlgHom R) ⟨hsymmAlgHom_injective R, hsymmAlgHom_surjective R⟩

/-- The free generation by the `h_r` is `TauCeti.SymmetricFunction.hsymmAlgHom`. -/
@[simp]
theorem hsymmAlgEquiv_apply (p : MvPolynomial ℕ R) : hsymmAlgEquiv R p = hsymmAlgHom R p :=
  (rfl)

/-- The complete homogeneous symmetric function `h_(r + 1)` corresponds to the variable `X r`. -/
@[simp]
theorem hsymmAlgEquiv_symm_of_stableHsymm (r : ℕ) :
    (hsymmAlgEquiv R).symm (DirectSum.of _ (r + 1) (stableHsymm R (r + 1))) = X r := by
  rw [AlgEquiv.symm_apply_eq, hsymmAlgEquiv_apply, hsymmAlgHom_X]

/-- Every symmetric function is the polynomial in the `h_r` that
`(TauCeti.SymmetricFunction.hsymmAlgEquiv R).symm` assigns to it. -/
@[simp]
theorem hsymmAlgHom_hsymmAlgEquiv_symm (x : SymmetricFunction R) :
    hsymmAlgHom R ((hsymmAlgEquiv R).symm x) = x :=
  (hsymmAlgEquiv R).apply_symm_apply x

/-- A polynomial in the `h_r` is recovered from the symmetric function it defines. -/
@[simp]
theorem hsymmAlgEquiv_symm_hsymmAlgHom (p : MvPolynomial ℕ R) :
    (hsymmAlgEquiv R).symm (hsymmAlgHom R p) = p :=
  (hsymmAlgEquiv R).symm_apply_apply p

/-- The free generation by the `h_r` is the free generation by the `e_r` followed by `ω`. -/
theorem esymmAlgEquiv_trans_omega : (esymmAlgEquiv R).trans (omega R) = hsymmAlgEquiv R :=
  AlgEquiv.ext fun p => by
    rw [AlgEquiv.trans_apply, esymmAlgEquiv_apply, hsymmAlgEquiv_apply, omega_esymmAlgHom]

/-- The free generation by the `e_r` is the free generation by the `h_r` followed by `ω`. -/
theorem hsymmAlgEquiv_trans_omega : (hsymmAlgEquiv R).trans (omega R) = esymmAlgEquiv R :=
  AlgEquiv.ext fun p => by
    rw [AlgEquiv.trans_apply, esymmAlgEquiv_apply, hsymmAlgEquiv_apply, omega_hsymmAlgHom]

variable {R} in
/-- **Ring homomorphisms out of the symmetric functions are determined on the scalars and the
complete homogeneous symmetric functions** `h_(n + 1)`. -/
theorem ringHom_ext_of_stableHsymm {A : Type*} [Semiring A] {f g : SymmetricFunction R →+* A}
    (hC : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (h : ∀ n, f (DirectSum.of _ (n + 1) (stableHsymm R (n + 1))) =
      g (DirectSum.of _ (n + 1) (stableHsymm R (n + 1)))) : f = g := by
  have hfg : f.comp (hsymmAlgHom R).toRingHom = g.comp (hsymmAlgHom R).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simpa [← algebraMap_eq] using hC r)
      fun n => by simpa using h n
  refine RingHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := (hsymmAlgEquiv R).surjective x
  exact DFunLike.congr_fun hfg p

variable {R} in
/-- **Algebra homomorphisms out of the symmetric functions are determined by their values on the
complete homogeneous symmetric functions** `h₁, h₂, …`. -/
theorem algHom_ext_of_stableHsymm {A : Type*} [Semiring A] [Algebra R A]
    {f g : SymmetricFunction R →ₐ[R] A}
    (h : ∀ n, f (DirectSum.of _ (n + 1) (stableHsymm R (n + 1))) =
      g (DirectSum.of _ (n + 1) (stableHsymm R (n + 1)))) : f = g := by
  have hfg : f.toRingHom = g.toRingHom := ringHom_ext_of_stableHsymm (fun r => by simp) h
  exact AlgHom.ext fun x => DFunLike.congr_fun hfg x

/-! ### `ω` on the power sums -/

open scoped PowerSeries

/-- **`ω` sends `H(t)` to `E(t)`**: applied to the coefficients of the generating series of the
complete homogeneous symmetric functions, `ω` gives that of the elementary ones. -/
@[simp]
theorem map_omega_hsymmSeries :
    PowerSeries.map (omega R : SymmetricFunction R →+* SymmetricFunction R) (hsymmSeries R) =
      esymmSeries R := by
  ext k : 1
  simp

/-- **`ω` sends `E(t)` to `H(t)`**: applied to the coefficients of the generating series of the
elementary symmetric functions, `ω` gives that of the complete homogeneous ones. -/
@[simp]
theorem map_omega_esymmSeries :
    PowerSeries.map (omega R : SymmetricFunction R →+* SymmetricFunction R) (esymmSeries R) =
      hsymmSeries R := by
  ext k : 1
  simp

/-- **`ω` sends `P(t)` to `P(-t)`**: applied to the coefficients of the generating series of the
power sums, `ω` rescales it by `-1`. -/
theorem map_omega_psumSeries :
    PowerSeries.map (omega R : SymmetricFunction R →+* SymmetricFunction R) (psumSeries R) =
      PowerSeries.rescale (-1) (psumSeries R) := by
  -- Applying `ω` to `H'(t) = P(t) H(t)` gives `E'(t) = ω(P)(t) E(t)`, while `E'(t) = P(-t) E(t)`;
  -- cancel `E(t)`, whose inverse is `H(-t)`.
  have h := congrArg (PowerSeries.map (omega R : SymmetricFunction R →+* SymmetricFunction R))
    (derivative_hsymmSeries (R := R))
  rw [← PowerSeries.derivative_map, map_mul, map_omega_hsymmSeries, derivative_esymmSeries] at h
  have hE : IsUnit (esymmSeries R) :=
    .of_mul_eq_one_right _ (rescale_hsymmSeries_mul_esymmSeries (R := R))
  exact (hE.mul_right_cancel h).symm

/-- **`ω(p_n) = (-1)^(n + 1) p_n`**, for `n ≠ 0`. -/
@[simp]
theorem omega_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    omega R (DirectSum.of _ n (stablePsum R hn)) =
      (-1) ^ (n + 1) * DirectSum.of _ n (stablePsum R hn) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := congrArg (PowerSeries.coeff k) (map_omega_psumSeries R)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, coeff_psumSeries, RingHom.coe_coe] at h
  rw [h, pow_succ, pow_succ]
  ring

/-- **`ωᵈ(p_n) = ((-1)^(n + 1))ᵈ p_n`**, for `n ≠ 0`, iterating `ω(p_n) = (-1)^(n + 1) p_n`. -/
theorem omega_pow_of_stablePsum {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    (omega R ^ d) (DirectSum.of _ n (stablePsum R hn)) =
      ((-1) ^ (n + 1)) ^ d * DirectSum.of _ n (stablePsum R hn) := by
  have h : (omega R).toLinearMap (DirectSum.of _ n (stablePsum R hn)) =
      ((-1 : R) ^ (n + 1)) • DirectSum.of _ n (stablePsum R hn) := by
    simp [Algebra.smul_def]
  rw [← AlgEquiv.toLinearMap_apply, AlgEquiv.pow_toLinearMap, Module.End.pow_apply_of_eq_smul h]
  simp [Algebra.smul_def]

/-- **`ω(p_μ) = ε_μ p_μ`**: the involution `ω` multiplies the power-sum product of a partition `μ`
of `n` by the sign `(-1)^(n - ℓ(μ))` of a permutation of cycle type `μ`, over every commutative
ring. -/
@[simp]
theorem omega_of_stablePsumPart (μ : n.Partition) :
    omega R (of _ n (stablePsumPart R μ)) =
      (-1) ^ (n - μ.parts.card) * of _ n (stablePsumPart R μ) := by
  have hsign (s : Multiset ℕ) : (s.map fun i => (-1 : SymmetricFunction R) ^ (i + 1)).prod =
      (-1) ^ (s.sum + Multiset.card s) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, Multiset.card_cons,
        ← pow_add]
      congr 1
      ring
  rw [of_stablePsumPart, map_multiset_prod, Multiset.map_pmap]
  simp only [omega_of_stablePsum, Multiset.pmap_eq_map_attach, Multiset.prod_map_mul,
    Multiset.attach_map_val' _ fun i => (-1 : SymmetricFunction R) ^ (i + 1)]
  rw [hsign, μ.parts_sum, add_comm, neg_one_pow_add_eq_sub μ.card_parts_le]

end CommRing

/-! ### Change of coefficients -/

section Map

variable {R S : Type*}

/-- **Changing coefficients commutes with polynomial evaluation at the complete homogeneous
symmetric functions**: it changes the coefficients of the polynomial. -/
@[simp]
theorem map_hsymmAlgHom [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial ℕ R) :
    map f (hsymmAlgHom R p) = hsymmAlgHom S (MvPolynomial.map f p) := by
  rw [aeval_unique (hsymmAlgHom R), aeval_unique (hsymmAlgHom S), SymmetricFunction.map_aeval]
  congr 2
  funext r
  simp

variable [CommRing R] [CommRing S] (f : R →+* S)

/-- **Changing coefficients commutes with the inverse of the free generation by the complete
homogeneous symmetric functions**: the polynomial in the `h_r` representing the image of `x` is the
image of the polynomial representing `x`. -/
@[simp]
theorem hsymmAlgEquiv_symm_map (x : SymmetricFunction R) :
    (hsymmAlgEquiv S).symm (map f x) = MvPolynomial.map f ((hsymmAlgEquiv R).symm x) := by
  rw [AlgEquiv.symm_apply_eq, hsymmAlgEquiv_apply, ← map_hsymmAlgHom, ← hsymmAlgEquiv_apply,
    AlgEquiv.apply_symm_apply]

/-- **Changing coefficients commutes with the involution `ω`.** -/
@[simp]
theorem map_omega (x : SymmetricFunction R) : map f (omega R x) = omega S (map f x) := by
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective R x
  rw [omega_esymmAlgHom, map_hsymmAlgHom, map_esymmAlgHom, omega_esymmAlgHom]

end Map

end SymmetricFunction

end TauCeti
