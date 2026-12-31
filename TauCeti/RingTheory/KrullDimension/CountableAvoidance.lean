/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RingTheory.Ideal.CountablePrimeAvoidance
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Primes of a given dimension avoiding countably many ideals

Let `R` be a Noetherian local ring, complete for its maximal ideal, of dimension `d ≥ 1`, and let
`I₁, I₂, …` be countably many ideals with `dim (R ⧸ Iᵢ) < d`. Then for every `1 ≤ e ≤ d` there is a
prime `p` with `dim (R ⧸ p) = e` containing none of the `Iᵢ`
(`PrimeSpectrum.exists_ringKrullDim_quotient_eq_and_forall_not_le`). For `e = 1` this is
Thorne's lemma: a complete local ring has a prime of dimension one outside countably many closed
subsets of smaller dimension. It is how generic primes are found on a deformation ring, the
countably many ideals cutting out the reducible locus and the loci where the representation fails
to be generic. More generally, the primes `p` may be required to contain a given ideal `J`, the
ideals `Iᵢ` then cutting out subsets of `V(J)` of smaller dimension
(`PrimeSpectrum.exists_le_and_ringKrullDim_quotient_eq_and_forall_not_le`).

Completeness is needed: the localization of `ℚ[x, y]` at `(x, y)` has only countably many primes,
and taking for the `Iᵢ` its primes of dimension one, no prime of dimension one avoids them. So is
`e ≥ 1`: the only prime of dimension zero is the maximal ideal, which contains every proper ideal.

The proof descends one dimension at a time. Given a prime `q` of dimension `n + 1` containing no
`Iᵢ`, only countably many primes of dimension `n` above `q` contain some `Iᵢ`: they are minimal
over the ideals `q ⊔ Iᵢ`. By countable prime avoidance (`Ideal.subset_union_prime_countable`) some
`x` in the maximal ideal lies outside `q` and all of them. Krull's principal ideal theorem, in the
form `dim (R ⧸ q) ≤ dim (R ⧸ (q ⊔ (x))) + 1`
(`TauCeti.ringKrullDim_quotient_le_ringKrullDim_quotient_sup_add_one`), gives a prime of dimension
`n` above `q ⊔ (x)`, and it contains no `Iᵢ`.

## References

* J. A. Thorne, *Automorphy of some residually dihedral Galois representations*, Mathematische
  Annalen **364** (2016), 589–648, Lemma 1.9.
-/

public section

open IsLocalRing Ideal

namespace TauCeti

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- **Krull's principal ideal theorem modulo an ideal.** In a Noetherian local ring, adding an
element `x` of the maximal ideal to an ideal `q` lowers the dimension of the quotient by at most
one: `dim (R ⧸ q) ≤ dim (R ⧸ (q ⊔ (x))) + 1`. -/
theorem ringKrullDim_quotient_le_ringKrullDim_quotient_sup_add_one (q : Ideal R) {x : R}
    (hx : x ∈ maximalIdeal R) :
    ringKrullDim (R ⧸ q) ≤ ringKrullDim (R ⧸ q ⊔ span {x}) + 1 := by
  rcases eq_or_ne q ⊤ with rfl | hq
  · simp [ringKrullDim_eq_bot_of_subsingleton]
  have : Nontrivial (R ⧸ q) := Quotient.nontrivial_iff.mpr hq
  have : IsLocalRing (R ⧸ q) := .of_surjective' (Ideal.Quotient.mk q) Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk q) := isLocalHom_of_le_jacobson
    ((le_maximalIdeal hq).trans (ringJacobson_eq_maximalIdeal R).ge)
  have hx' : Ideal.Quotient.mk q x ∈ maximalIdeal (R ⧸ q) := fun h ↦
    hx (isUnit_of_map_unit (Ideal.Quotient.mk q) x h)
  have h := height_le_ringKrullDim_quotient_add_one hx'
  rwa [maximalIdeal_height_eq_ringKrullDim, ← Set.image_singleton, ← map_span,
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup q (span {x}))] at h

end TauCeti

namespace PrimeSpectrum

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

variable [IsPrecomplete (maximalIdeal R) R]

/-- The descent of `PrimeSpectrum.exists_le_and_ringKrullDim_quotient_eq_and_forall_not_le` from a
prime `q` of dimension `e + k` containing no member of `s`. -/
private lemma exists_le_and_ringKrullDim_quotient_eq_and_forall_not_le_of_isPrime
    {s : Set (Ideal R)} (hs : s.Countable) {e : ℕ} (he : 1 ≤ e) (k : ℕ) :
    ∀ q : Ideal R, q.IsPrime → ringKrullDim (R ⧸ q) = (e + k : ℕ) → (∀ I ∈ s, ¬I ≤ q) →
      ∃ p : PrimeSpectrum R, q ≤ p.asIdeal ∧ ringKrullDim (R ⧸ p.asIdeal) = e ∧
        ∀ I ∈ s, ¬I ≤ p.asIdeal := by
  induction k with
  | zero => exact fun q hq hqd hqs ↦ ⟨⟨q, hq⟩, le_rfl, by simpa using hqd, hqs⟩
  | succ k ih =>
  intro q hq hqd hqs
  -- The primes of dimension `e + k` above `q` containing some `I ∈ s` are minimal over `q ⊔ I`.
  let B : Set (Ideal R) :=
    {P | P.IsPrime ∧ ringKrullDim (R ⧸ P) = (e + k : ℕ) ∧ ∃ I ∈ s, q ⊔ I ≤ P}
  have hB : B.Countable := by
    refine (hs.biUnion fun I _ ↦ (q ⊔ I).finite_minimalPrimes_of_isNoetherianRing.countable).mono
      fun P ⟨hP, hPd, I, hIs, hIP⟩ ↦ Set.mem_biUnion hIs ?_
    refine mem_minimalPrimes_of_forall_ringKrullDim_quotient_le hIP
      ((ringKrullDim_quotient_le P).trans_lt ringKrullDim_lt_top).ne fun Q _ hqQ _ ↦ ?_
    have hlt : q < Q := lt_of_le_of_ne (le_sup_left.trans hqQ)
      fun h ↦ hqs I hIs (h ▸ le_sup_right.trans hqQ)
    have := (TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt).trans hqd.le
    rw [hPd]
    exact ENat.WithBot.add_le_add_one_right_iff.mp (by simpa [add_assoc] using this)
  -- No member of `insert q B` contains the maximal ideal, since their dimensions are positive.
  have hmax : ¬((maximalIdeal R : Set R) ⊆ ⋃ P ∈ insert q B, P) := fun h ↦ by
    obtain ⟨P, hP, hmP⟩ := (subset_union_prime_countable (hB.insert q) (f := id)
      fun P hP ↦ hP.elim (· ▸ hq) fun hP ↦ hP.1).mp h
    simp only [id] at hmP
    -- Such a `P` would be the maximal ideal, of dimension zero.
    have hPm : P.IsMaximal := (maximalIdeal.isMaximal R).eq_of_le
      (hP.elim (· ▸ hq.ne_top) fun hP ↦ hP.1.ne_top) hmP ▸ maximalIdeal.isMaximal R
    have h0 : ringKrullDim (R ⧸ P) = 0 := ringKrullDim_eq_zero_of_isField
      ((Quotient.maximal_ideal_iff_isField_quotient P).mp hPm)
    rcases hP with rfl | ⟨-, hPd, -⟩
    · rw [hqd] at h0
      exact absurd h0 (by exact_mod_cast (by omega : e + (k + 1) ≠ 0))
    · rw [hPd] at h0
      exact absurd h0 (by exact_mod_cast (by omega : e + k ≠ 0))
  obtain ⟨x, hxm, hx⟩ := Set.not_subset.mp hmax
  simp only [Set.mem_iUnion, Set.mem_insert_iff, exists_prop, not_exists, not_and,
    SetLike.mem_coe] at hx
  -- A prime of dimension `e + k` above `q + (x)` contains no member of `s`.
  have hdim := TauCeti.ringKrullDim_quotient_le_ringKrullDim_quotient_sup_add_one q hxm
  rw [hqd] at hdim
  obtain ⟨Q, hqxQ, hQd⟩ := exists_le_and_ringKrullDim_quotient_eq (n := e + k)
    (ENat.WithBot.add_le_add_one_right_iff.mp (by simpa [add_assoc] using hdim))
  have hxQ : x ∈ Q.asIdeal := le_sup_right.trans hqxQ (mem_span_singleton_self x)
  obtain ⟨p, hQp, hpd, hps⟩ := ih Q.asIdeal Q.isPrime hQd fun I hIs hIQ ↦
    hx Q.asIdeal (Or.inr ⟨Q.isPrime, hQd, I, hIs, sup_le (le_sup_left.trans hqxQ) hIQ⟩) hxQ
  exact ⟨p, (le_sup_left.trans hqxQ).trans hQp, hpd, hps⟩

/-- **Primes of a given dimension avoiding countably many ideals**, relative form. Let `R` be a
Noetherian local ring, complete for its maximal ideal, `J` an ideal, and `s` a countable set of
ideals `I` with `dim (R ⧸ (J ⊔ I)) < dim (R ⧸ J)`. Then for every `1 ≤ e ≤ dim (R ⧸ J)` there is a
prime `p ⊇ J` with `dim (R ⧸ p) = e` containing no member of `s`. -/
theorem exists_le_and_ringKrullDim_quotient_eq_and_forall_not_le
    {J : Ideal R} {s : Set (Ideal R)} (hs : s.Countable)
    (hsJ : ∀ I ∈ s, ringKrullDim (R ⧸ J ⊔ I) < ringKrullDim (R ⧸ J)) {e : ℕ} (he : 1 ≤ e)
    (heJ : (e : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J)) :
    ∃ p : PrimeSpectrum R, J ≤ p.asIdeal ∧ ringKrullDim (R ⧸ p.asIdeal) = e ∧
      ∀ I ∈ s, ¬I ≤ p.asIdeal := by
  -- `dim (R ⧸ J)` is a natural number `d ≥ e`.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (R ⧸ J) = d := by
    have hlt : ringKrullDim (R ⧸ J) < ⊤ := (ringKrullDim_quotient_le J).trans_lt
      (ringKrullDim_lt_top (R := R))
    induction h : ringKrullDim (R ⧸ J) using WithBot.recBotCoe with
    | bot => rw [h] at heJ; exact absurd heJ (by simp)
    | coe n =>
      induction n using ENat.recTopCoe with
      | top => rw [h] at hlt; exact absurd hlt (by simp)
      | coe d => exact ⟨d, rfl⟩
  rw [hd] at hsJ heJ
  have hed : e ≤ d := by exact_mod_cast heJ
  -- A prime `q ⊇ J` of dimension `d` contains no member of `s`.
  obtain ⟨q, hJq, hqd⟩ := exists_le_and_ringKrullDim_quotient_eq hd.ge
  have hqs : ∀ I ∈ s, ¬I ≤ q.asIdeal := fun I hIs hIq ↦ (hsJ I hIs).not_ge <| hqd ▸
    ringKrullDim_le_of_surjective _ (Quotient.factor_surjective (sup_le hJq hIq))
  obtain ⟨p, hqp, hpd, hps⟩ := exists_le_and_ringKrullDim_quotient_eq_and_forall_not_le_of_isPrime
    hs he (d - e) q.asIdeal q.isPrime (by rw [hqd, Nat.add_sub_cancel' hed]) hqs
  exact ⟨p, hJq.trans hqp, hpd, hps⟩

/-- **Primes of a given dimension avoiding countably many ideals** (Thorne). Let `R` be a
Noetherian local ring, complete for its maximal ideal, and `s` a countable set of ideals `I` with
`dim (R ⧸ I) < dim R`. Then for every `1 ≤ e ≤ dim R` there is a prime `p` with `dim (R ⧸ p) = e`
containing no member of `s`. For `e = 1` this gives a prime of dimension one outside countably many
closed subsets of `Spec R` of smaller dimension. -/
theorem exists_ringKrullDim_quotient_eq_and_forall_not_le {s : Set (Ideal R)} (hs : s.Countable)
    (hsR : ∀ I ∈ s, ringKrullDim (R ⧸ I) < ringKrullDim R) {e : ℕ} (he : 1 ≤ e)
    (heR : (e : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ p : PrimeSpectrum R, ringKrullDim (R ⧸ p.asIdeal) = e ∧ ∀ I ∈ s, ¬I ≤ p.asIdeal := by
  have hbot := ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)
  obtain ⟨p, -, hp⟩ := exists_le_and_ringKrullDim_quotient_eq_and_forall_not_le (J := ⊥) hs
    (fun I hI ↦ by rw [bot_sup_eq, hbot]; exact hsR I hI) he (hbot ▸ heR)
  exact ⟨p, hp⟩

end PrimeSpectrum
