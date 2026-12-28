/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
public import TauCeti.RingTheory.QWitt.Basic
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.AdjoinRoot.RegularSequence
import TauCeti.RingTheory.Ideal.Quotient.EquivOfEqKer
import TauCeti.RingTheory.Polynomial.QInteger

/-!
# The ghost maps of the `q`-Witt rings

For a divisor `d` of `m`, the ghost map of the `q`-Witt ring `qW_m(R)` at `d` is the ring
homomorphism

`gh_{m/d} : qW_m(R) → R[X]/(Φ_d)`

which sends `q` to the root of the cyclotomic polynomial `Φ_d` and restricts to the ghost map
`w_{m/d}` on the big Witt vectors `W_{Div(m)}(R)`. It is `gh_1 ∘ F_{m/d}`. The top ghost map `gh_1`,
at `d = m`, is the quotient of `qW_m(R)` by the images of the Verschiebung maps `V_p` for the primes
`p` dividing `m`.

If every prime divisor of `m` is regular in `R`, then the ghost maps are jointly injective. The
hypothesis cannot be dropped: `V_2(1) ∈ qW_2(𝔽₂)` is nonzero although its ghosts vanish, see
`TauCeti.Examples.RingTheory.QWitt.Ghost`.

## Main definitions

* `TauCeti.QWittVector.ghost`: the ghost map `gh_{m/d} : qW_m(R) → R[X]/(Φ_d)`.
* `TauCeti.QWittVector.ghostQuotientEquiv`: the isomorphism from the quotient of `qW_m(R)` by the
  images of the `V_p` to `R[X]/(Φ_m)`.

## Main results

* `TauCeti.QWittVector.ghost_frobenius`, `TauCeti.QWittVector.ghost_verschiebung`,
  `TauCeti.QWittVector.ghost_verschiebung_of_not_dvd`: the ghosts of `F_{m/d}(x)` and `V_{m/c}(x)`.
* `TauCeti.QWittVector.ghost_map`: the ghost maps are natural in `R`.
* `TauCeti.QWittVector.ker_ghost_self`: the kernel of `gh_1` is the sum of the images of the `V_p`.
* `TauCeti.QWittVector.eq_of_forall_ghost_eq`: joint injectivity of the ghost maps.

## Implementation notes

The ghost map is indexed by the divisor `d`, as are `QWittVector.frobenius` and
`QWittVector.verschiebung`, rather than by the quotient `m / d` in the notation `gh_{m/d}`.

The proof of joint injectivity follows the source. If the ghosts of `x` vanish, then `x` is a sum of
elements `V_{m/d}(y_d)`, and the ghost map at the largest `d` which occurs sends `x` to
`(m / d) gh_1(y_d)`. So `gh_1(y_d) = 0`, and `y_d` is a sum of images of Verschiebung maps from
smaller divisors.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, §2.13 for the ghost maps
  and Lemma 2.23 for their joint injectivity.
-/

public section

noncomputable section

namespace TauCeti

open BigWitt TruncationSet QCrys Polynomial

variable {c d e m : ℕ} {R R' : Type*} [CommRing R] [CommRing R']

namespace QWittVector

/-- The ghost component `w_{m/d}` and the root `ζ` of `Φ_d` satisfy the relation
`(q ^ c - 1) V_{m/c}(x) = 0` of `qW_m(R)`. -/
private theorem root_pow_sub_one_mul_divisorsVerschiebung (hd : d ∈ divisors m)
    (hc : c ∈ divisors m) (x : BigWittVector (divisors c) R) :
    (AdjoinRoot.root (cyclotomic d R) ^ c - 1) * AdjoinRoot.of _
      (BigWittVector.divisorsGhostComponent hd (BigWittVector.divisorsVerschiebung hc x)) = 0 := by
  by_cases hdc : d ∣ c
  · obtain ⟨k, rfl⟩ := hdc
    rw [root_adjoinRoot_cyclotomic_pow_mul_eq_one, sub_self, zero_mul]
  · simp [hdc]

/-- The ghost component `w_{m/d}` and the root `ζ` of `Φ_d` satisfy the relation
`[c/e]_{q ^ e} V_{m/c}(x) = V_{m/e}(F_{c/e}(x))` of `qW_m(R)`. -/
private theorem qInteger_root_mul_divisorsVerschiebung (hd : d ∈ divisors m)
    (hc : c ∈ divisors m) (he : e ∈ divisors c) (x : BigWittVector (divisors c) R) :
    qInteger (AdjoinRoot.root (cyclotomic d R) ^ e) (c / e) * AdjoinRoot.of _
        (BigWittVector.divisorsGhostComponent hd (BigWittVector.divisorsVerschiebung hc x)) =
      AdjoinRoot.of _ (BigWittVector.divisorsGhostComponent hd
        (BigWittVector.divisorsVerschiebung (mem_divisors_trans he hc)
          (BigWittVector.divisorsFrobenius he x))) := by
  have hec := (mem_divisors.1 he).1
  by_cases hde : d ∣ e
  · -- Both sides are `(m / e) w_{c/d}(x)`, as `ζ ^ e = 1`.
    rw [BigWittVector.divisorsGhostComponent_divisorsVerschiebung hc hd (hde.trans hec),
      BigWittVector.divisorsGhostComponent_divisorsVerschiebung _ hd hde,
      BigWittVector.divisorsGhostComponent_divisorsFrobenius]
    obtain ⟨k, rfl⟩ := hde
    rw [root_adjoinRoot_cyclotomic_pow_mul_eq_one, qInteger_one_left,
      ← Nat.div_mul_div (mem_divisors.1 hc).1 hec]
    simp only [map_mul, map_natCast, Nat.cast_mul]
    ring
  · -- The right side vanishes. On the left `[c/e]_{ζ ^ e} = 0` if `d ∣ c`, and otherwise
    -- `w_{m/d} V_{m/c} = 0`.
    by_cases hdc : d ∣ c
    · simp [hde, qInteger_root_cyclotomic_pow_eq_zero hec hdc hde]
    · simp [hde, hdc]

/-- The ghost map `gh_{m/d} : qW_m(R) → R[X]/(Φ_d)`: it sends `q` to the root of `Φ_d` and is the
ghost map `w_{m/d}` on big Witt vectors. -/
def ghost (h : d ∈ divisors m) : QWittVector m R →+* AdjoinRoot (cyclotomic d R) :=
  lift ((AdjoinRoot.of _).comp (BigWittVector.divisorsGhostComponent h)) (AdjoinRoot.root _)
    (fun _ hc x ↦ root_pow_sub_one_mul_divisorsVerschiebung h hc x)
    (fun _ _ hc he x ↦ qInteger_root_mul_divisorsVerschiebung h hc he x)

@[simp]
theorem ghost_ofWitt (h : d ∈ divisors m) (x : BigWittVector (divisors m) R) :
    ghost h (ofWitt m R x) = AdjoinRoot.of _ (BigWittVector.divisorsGhostComponent h x) :=
  lift_ofWitt ..

@[simp]
theorem ghost_q (h : d ∈ divisors m) : ghost h (q m R) = AdjoinRoot.root _ :=
  lift_q ..

/-- `gh_{m/d}(τ_m(r)) = r ^ (m / d)`. -/
@[simp]
theorem ghost_teichmuller (h : d ∈ divisors m) (r : R) :
    ghost h (teichmuller m r) = AdjoinRoot.of _ (r ^ (m / d)) := by
  rw [← ofWitt_teichmuller, ghost_ofWitt, BigWittVector.divisorsGhostComponent_teichmuller]

/-- `gh_{d/e} F_{m/d} = gh_{m/e}` for `e ∣ d ∣ m`. For `e = d` this is `gh_{m/d} = gh_1 F_{m/d}`. -/
@[simp]
theorem ghost_frobenius (he : e ∈ divisors d) (hd : d ∈ divisors m) (x : QWittVector m R) :
    ghost he (frobenius hd x) = ghost (mem_divisors_trans he hd) x := by
  induction x using induction_on with
  | q_pow_mul n a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `gh_{m/d} V_{m/c} = (m / c) gh_{c/d}` for `d ∣ c ∣ m`. -/
@[simp]
theorem ghost_verschiebung (hc : c ∈ divisors m) (hd : d ∈ divisors m) (h : d ∣ c)
    (x : QWittVector c R) :
    ghost hd (verschiebung hc x) =
      (m / c : ℕ) * ghost (mem_divisors.2 ⟨h, ne_zero_of_mem hc⟩) x := by
  rw [← ghost_frobenius (mem_divisors.2 ⟨h, ne_zero_of_mem hc⟩) hc, frobenius_verschiebung,
    map_mul, map_natCast]

/-- `gh_{m/d} V_{m/c} = 0` if `d` does not divide `c`. -/
@[simp]
theorem ghost_verschiebung_of_not_dvd (hc : c ∈ divisors m) (hd : d ∈ divisors m) (h : ¬d ∣ c)
    (x : QWittVector c R) : ghost hd (verschiebung hc x) = 0 := by
  induction x using induction_on with
  | q_pow_mul n a =>
    simp [h]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The ghost map at `d` kills the image of `V_{m/c}` if `d` does not divide `c`. -/
theorem verschiebungIdeal_le_ker_ghost (hc : c ∈ divisors m) (hd : d ∈ divisors m) (h : ¬d ∣ c) :
    verschiebungIdeal R hc ≤ RingHom.ker (ghost hd) := fun x hx ↦ by
  obtain ⟨y, rfl⟩ := mem_verschiebungIdeal.1 hx
  exact ghost_verschiebung_of_not_dvd hc hd h y

/-- The ghost maps are natural in the coefficient ring. -/
@[simp]
theorem ghost_map (h : d ∈ divisors m) (f : R →+* R') (x : QWittVector m R) :
    ghost h (map m f x) =
      AdjoinRoot.map f (cyclotomic d R) (cyclotomic d R') (map_cyclotomic d f).symm.dvd
        (ghost h x) := by
  induction x using induction_on with
  | q_pow_mul n a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For `m = 1` the only ghost map is the isomorphism `qW_1(R) ≃ R`, under `R[X]/(Φ_1) ≃ R`. -/
@[simp]
theorem adjoinRootCyclotomicOneEquiv_ghost (h : 1 ∈ divisors 1) (x : QWittVector 1 R) :
    adjoinRootCyclotomicOneEquiv R rfl (ghost h x) = oneEquiv R x := by
  induction x using induction_on with
  | q_pow_mul n a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The top ghost map `gh_1 : qW_m(R) → R[X]/(Φ_m)` is surjective. -/
theorem ghost_self_surjective (h : m ∈ divisors m) :
    Function.Surjective (ghost (R := R) h) := fun y ↦ by
  induction y using AdjoinRoot.induction_on with | ih p => ?_
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨x', hx'⟩ := hp'
    exact ⟨x + x', by rw [map_add, map_add, hx, hx']⟩
  | monomial n r =>
    refine ⟨teichmuller m r * q m R ^ n, ?_⟩
    simp [← C_mul_X_pow_eq_monomial, Nat.div_self (pos_of_mem h)]

/-! ### The kernel of the top ghost map -/

/-- If the first coordinate of `x ∈ W_{Div(m)}(R)` vanishes, then the image of `x` in `qW_m(R)` lies
in the sum of the images of the `V_p`. -/
private theorem ofWitt_mem_iSup {x : BigWittVector (divisors m) R} (hx : x.coeff 1 = 0) :
    ofWitt m R x ∈ ⨆ (p : ℕ) (hp : p ∈ divisors m) (_ : p.Prime),
      verschiebungIdeal R (div_mem_divisors hp) := by
  have hfin : ((divisors m : TruncationSet) : Set ℕ).Finite := by
    rw [coe_divisors]
    exact m.divisors.finite_toSet
  rw [BigWittVector.coeff_one_eq_zero_iff_mem_iSup (hfin.subset fun _ h ↦ h.1)] at hx
  rw [← Ideal.mem_comap]
  refine (iSup₂_le fun p hp y hy ↦ ?_ : _ ≤ Ideal.comap _ _) hx
  rw [← Nat.div_div_self (mem_divisors.1 hp.1).1 (mem_divisors.1 hp.1).2,
    BigWittVector.mem_verschiebungIdeal_div_iff (div_mem_divisors hp.1)] at hy
  obtain ⟨z, rfl⟩ := hy
  rw [Ideal.mem_comap, ← verschiebung_ofWitt]
  exact Ideal.mem_iSup_of_mem p (Ideal.mem_iSup_of_mem hp.1 (Ideal.mem_iSup_of_mem hp.2
    (verschiebung_mem_verschiebungIdeal _ _)))

/-- The kernel of the top ghost map `gh_1 : qW_m(R) → R[X]/(Φ_m)` is the sum of the images of the
Verschiebung maps `V_p` for the primes `p` dividing `m`. -/
theorem ker_ghost_self (h : m ∈ divisors m) :
    RingHom.ker (ghost (R := R) h) =
      ⨆ (p : ℕ) (hp : p ∈ divisors m) (_ : p.Prime),
        verschiebungIdeal R (div_mem_divisors hp) := by
  set J := ⨆ (p : ℕ) (hp : p ∈ divisors m) (_ : p.Prime),
    verschiebungIdeal R (div_mem_divisors hp)
  have hle {p : ℕ} (hp : p ∈ divisors m) (hp' : p.Prime) :
      verschiebungIdeal R (div_mem_divisors hp) ≤ J :=
    le_iSup_of_le p (le_iSup₂_of_le hp hp' le_rfl)
  refine le_antisymm ?_ (iSup_le fun p ↦ iSup₂_le fun hp hp' ↦ ?_)
  · -- Construct an inverse `R[X]/(Φ_m) → qW_m(R)/J` of the induced map, by `r ↦ τ_m(r)`, `X ↦ q`.
    let π := Ideal.Quotient.mk J
    let ρ : R →+* QWittVector m R ⧸ J :=
      (BigWittVector.divisorsGhostComponent h).liftOfRightInverse (BigWittVector.teichmuller _)
        (fun r ↦ by simp [BigWittVector.coeff_one_teichmuller (one_mem_of_mem h)])
        ⟨π.comp (ofWitt m R), fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2
          (ofWitt_mem_iSup (by simpa using hx))⟩
    have hρ (x : BigWittVector (divisors m) R) :
        ρ (BigWittVector.divisorsGhostComponent h x) = π (ofWitt m R x) :=
      RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨π.comp (ofWitt m R), _⟩ x
    have hroot : (cyclotomic m R).eval₂ ρ (π (q m R)) = 0 := by
      obtain rfl | hm := (Nat.one_le_iff_ne_zero.2 (pos_of_mem h).ne').eq_or_lt'
      · simp
      · refine eval₂_cyclotomic_eq_zero_of_qInteger_pow_eq_zero hm ρ fun p hp ↦ ?_
        have hpm : p ∈ divisors m := mem_divisors.2 ⟨Nat.dvd_of_mem_primeFactors hp, by lia⟩
        rw [← map_pow, ← map_qInteger, Ideal.Quotient.eq_zero_iff_mem]
        exact hle hpm (Nat.prime_of_mem_primeFactors hp) (qInteger_mem_verschiebungIdeal_div hpm)
    have hσ : (AdjoinRoot.lift ρ (π (q m R)) hroot).comp (ghost h) = π := by
      ext x
      · simp only [RingHom.comp_apply, ghost_ofWitt, AdjoinRoot.lift_of, hρ]
      · simp
    intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.congr_fun hσ x, RingHom.comp_apply,
      RingHom.mem_ker.1 hx, map_zero]
  · exact verschiebungIdeal_le_ker_ghost _ h (Nat.not_dvd_of_pos_of_lt
      (pos_of_mem (div_mem_divisors hp)) (Nat.div_lt_self (pos_of_mem h) hp'.one_lt))

/-- The kernel of the top ghost map `gh_1 : qW_m(R) → R[X]/(Φ_m)` is the sum of the images of
`V_{m/d}` over all proper divisors `d` of `m`. -/
theorem ker_ghost_self_eq_iSup_ne (h : m ∈ divisors m) :
    RingHom.ker (ghost (R := R) h) =
      ⨆ (d : ℕ) (hd : d ∈ divisors m) (_ : d ≠ m), verschiebungIdeal R hd := by
  refine le_antisymm ?_ (iSup_le fun d ↦ iSup₂_le fun hd hdm ↦ ?_)
  · rw [ker_ghost_self]
    exact iSup_le fun p ↦ iSup₂_le fun hp hp' ↦ le_iSup_of_le (m / p) (le_iSup₂_of_le
      (div_mem_divisors hp) (Nat.div_lt_self (pos_of_mem h) hp'.one_lt).ne le_rfl)
  · exact verschiebungIdeal_le_ker_ghost hd h
      fun hmd ↦ hdm (Nat.dvd_antisymm (mem_divisors.1 hd).1 hmd)

variable (R) in
/-- The isomorphism from the quotient of `qW_m(R)` by the images of the `V_p`, for the primes `p`
dividing `m`, to `R[X]/(Φ_m)` which is induced by the top ghost map. -/
def ghostQuotientEquiv (h : m ∈ divisors m) :
    (QWittVector m R ⧸ ⨆ (p : ℕ) (hp : p ∈ divisors m) (_ : p.Prime),
      verschiebungIdeal R (div_mem_divisors hp)) ≃+* AdjoinRoot (cyclotomic m R) :=
  RingHom.quotientEquivOfEqKer (ghost_self_surjective h) (ker_ghost_self h).symm

@[simp]
theorem ghostQuotientEquiv_mk (h : m ∈ divisors m) (x : QWittVector m R) :
    ghostQuotientEquiv R h (Ideal.Quotient.mk _ x) = ghost h x :=
  RingHom.quotientEquivOfEqKer_mk ..

@[simp]
theorem ghostQuotientEquiv_symm_ghost (h : m ∈ divisors m) (x : QWittVector m R) :
    (ghostQuotientEquiv R h).symm (ghost h x) = Ideal.Quotient.mk _ x :=
  RingHom.quotientEquivOfEqKer_symm_apply ..

@[simp]
theorem ghostQuotientEquiv_symm_root (h : m ∈ divisors m) :
    (ghostQuotientEquiv R h).symm (AdjoinRoot.root _) = Ideal.Quotient.mk _ (q m R) := by
  rw [← ghost_q h, ghostQuotientEquiv_symm_ghost]

/-- The inverse of `ghostQuotientEquiv` sends `r ∈ R` to the class of `τ_m(r)`. -/
@[simp]
theorem ghostQuotientEquiv_symm_of (h : m ∈ divisors m) (r : R) :
    (ghostQuotientEquiv R h).symm (AdjoinRoot.of _ r) = Ideal.Quotient.mk _ (teichmuller m r) := by
  rw [← ghostQuotientEquiv_symm_ghost, ghost_teichmuller, Nat.div_self (pos_of_mem h), pow_one]

/-! ### Joint injectivity -/

/-- If the top ghost of `y ∈ qW_d(R)` vanishes, then `V_{m/d}(y)` lies in the sum of the images of
the `V_{m/e}` with `e < d`. -/
private theorem verschiebung_mem_iSup_lt (hd : d ∈ divisors m) (hdd : d ∈ divisors d)
    {y : QWittVector d R} (hy : ghost hdd y = 0) :
    verschiebung hd y ∈
      ⨆ (e : ℕ) (he : e ∈ divisors m) (_ : e < d), verschiebungIdeal R he := by
  rw [← RingHom.mem_ker, ker_ghost_self_eq_iSup_ne, ← Submodule.mem_toAddSubmonoid] at hy
  simp only [Submodule.iSup_toAddSubmonoid] at hy
  rw [← Submodule.mem_toAddSubmonoid, ← AddSubmonoid.mem_comap]
  refine (iSup_le fun e ↦ iSup₂_le fun he hed z hz ↦ ?_ : _ ≤ AddSubmonoid.comap _ _) hy
  obtain ⟨w, rfl⟩ := mem_verschiebungIdeal.1 hz
  rw [AddSubmonoid.mem_comap, verschiebung_verschiebung, Submodule.mem_toAddSubmonoid]
  exact Ideal.mem_iSup_of_mem e (Ideal.mem_iSup_of_mem (mem_divisors_trans he hd)
    (Ideal.mem_iSup_of_mem ((Nat.le_of_dvd (pos_of_mem hd) (mem_divisors.1 he).1).lt_of_ne hed)
      (verschiebung_mem_verschiebungIdeal _ w)))

/-- If every prime divisor of `m` is regular in `R`, an element of `qW_m(R)` whose ghosts all vanish
is zero. -/
theorem eq_zero_of_forall_ghost_eq_zero (hR : ∀ p ∈ m.primeFactors, IsSMulRegular R (p : R))
    {x : QWittVector m R} (hx : ∀ (d : ℕ) (hd : d ∈ divisors m), ghost hd x = 0) : x = 0 := by
  obtain rfl | hm := eq_or_ne m 0
  · exact Subsingleton.elim _ _
  -- By descending induction, `x` lies in the sum `J n` of the images of the `V_{m/d}` with `d < n`.
  let J (n : ℕ) : Ideal (QWittVector m R) :=
    ⨆ (d : ℕ) (hd : d ∈ divisors m) (_ : d < n), verschiebungIdeal R hd
  suffices h : ∀ n ≤ m + 1, x ∈ J n by simpa [J] using h 0 (Nat.zero_le _)
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    exact Ideal.mem_iSup_of_mem m (Ideal.mem_iSup_of_mem (mem_divisors_self hm)
      (Ideal.mem_iSup_of_mem m.lt_succ_self (by simp)))
  | of_succ d _ ih =>
    by_cases hd : d ∈ divisors m
    · -- Write `x = V_{m/d}(y) + z` with `z ∈ J d`.
      have hle : J (d + 1) ≤ verschiebungIdeal R hd ⊔ J d := by
        refine iSup_le fun e ↦ iSup₂_le fun he hed ↦ ?_
        obtain rfl | hed := (Nat.le_of_lt_succ hed).eq_or_lt
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup_of_le e (le_iSup₂_of_le he hed le_rfl))
      obtain ⟨_, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hle ih)
      obtain ⟨y, rfl⟩ := mem_verschiebungIdeal.1 hy
      -- The ghost map at `d` kills `z`, so it sends `x` to `(m / d) gh_1(y)`. Hence `gh_1(y) = 0`.
      have hgz : ghost hd z = 0 := by
        suffices h : J d ≤ RingHom.ker (ghost hd) from h hz
        exact iSup_le fun e ↦ iSup₂_le fun he hed ↦ verschiebungIdeal_le_ker_ghost he hd
          (Nat.not_dvd_of_pos_of_lt (pos_of_mem he) hed)
      have hdd := mem_divisors_self (pos_of_mem hd).ne'
      have hreg : IsRegular ((m / d : ℕ) : AdjoinRoot (cyclotomic d R)) := by
        have hdvd := (mem_divisors.1 hd).1
        have h := (isSMulRegular_natCast_iff_forall_mem_primeFactors (R := R) (M := R)
          (pos_of_mem (div_mem_divisors hd)).ne').2
            fun p hp ↦ hR p (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hm hp)
        simpa using (cyclotomic.monic d R).isRegular_adjoinRoot_of
          (isLeftRegular_iff_isRegular.1 (isLeftRegular_iff.2 h))
      have hy₀ : ghost hdd y = 0 := hreg.left <| by
        simpa [hgz, ghost_verschiebung hd hd dvd_rfl] using hx d hd
      exact add_mem (verschiebung_mem_iSup_lt hd hdd hy₀) hz
    · refine (iSup_le fun e ↦ iSup₂_le fun he hed ↦ ?_ : J (d + 1) ≤ J d) ih
      exact le_iSup_of_le e (le_iSup₂_of_le he
        ((Nat.le_of_lt_succ hed).lt_of_ne (ne_of_mem_of_not_mem he hd)) le_rfl)

/-- If every prime divisor of `m` is regular in `R`, the ghost maps of `qW_m(R)` are jointly
injective. -/
theorem eq_of_forall_ghost_eq (hR : ∀ p ∈ m.primeFactors, IsSMulRegular R (p : R))
    {x y : QWittVector m R}
    (h : ∀ (d : ℕ) (hd : d ∈ divisors m), ghost hd x = ghost hd y) : x = y :=
  sub_eq_zero.1 <| eq_zero_of_forall_ghost_eq_zero hR fun d hd ↦ by rw [map_sub, h, sub_self]

end QWittVector

end TauCeti
