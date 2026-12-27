/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.KrullDimension.Connectedness
import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Connected
import TauCeti.RingTheory.CohenMacaulay.Height

/-!
# Hartshorne's connectedness theorem

The spectrum of a Cohen–Macaulay local ring `A` of dimension `d` is *connected in codimension
one*: its connectedness dimension `c(A)` (`TauCeti.ringConnectednessDim`) is at least `d - 1`
(`TauCeti.Ring.IsCohenMacaulay.ringKrullDim_le_ringConnectednessDim_add_one`). Equivalently,
whenever the irreducible components of `Spec A` are split into two nonempty families, a component
of one family meets a component of the other in an irreducible closed subset of dimension `d - 1`
(`TauCeti.Ring.IsCohenMacaulay.exists_sup_le_and_ringKrullDim_quotient_eq`).

The proof is by induction on `d`. In dimension at most one there is nothing to prove beyond
`c(A) ≥ 0`, which holds for every local ring. In dimension at least two, `A` has depth `d ≥ 2`, so
its punctured spectrum is connected, that is `c(A) ≥ 1`
(`TauCeti.IsLocalRing.one_le_ringConnectednessDim_of_two_le_depth`). At a prime `p` with
`dim (A ⧸ p) = 1`, the localization `A_p` is Cohen–Macaulay of dimension `d - 1`, since
`ht p + dim (A ⧸ p) = d`; by induction `c(A_p) ≥ d - 2`, and the localization step
`TauCeti.add_one_le_ringConnectednessDim` gives `c(A) ≥ d - 1`.

For the components of `Spec (A ⧸ (f₁, …, f_r))` with `r ≤ d - 2` this is the case `r = 0`; the
same localization step drives the induction on `d - r` for general `r`, starting from the
connectedness of the punctured spectrum of `A ⧸ (f₁, …, f_r)`.

## Main results

* `TauCeti.Ring.IsCohenMacaulay.ringKrullDim_le_ringConnectednessDim_add_one`: a Cohen–Macaulay
  local ring has `dim A ≤ c(A) + 1`.
* `TauCeti.Ring.IsCohenMacaulay.exists_sup_le_and_ringKrullDim_quotient_eq`: the component form,
  with a prime of dimension exactly `d - 1` containing a component from each side.

## References

* R. Hartshorne, *Complete intersections and connectedness*, Amer. J. Math. 84 (1962),
  Proposition 2.1 and Corollary 2.4.
* M. P. Brodmann and R. Y. Sharp, *Local cohomology*, 2nd ed., Cambridge University Press (2013),
  Chapter 19.
* C. Skinner and A. Wiles, *Residually reducible representations and modular forms*,
  Publ. Math. IHÉS 89 (1999), Appendix A, proof of Corollary A.2.
-/

public section

universe u

namespace TauCeti.Ring.IsCohenMacaulay

/-- Cancellation of `+ 1` in `WithBot ℕ∞` against a natural number. -/
private theorem natCast_le_of_add_one_le_add_one {k : ℕ} {x : WithBot ℕ∞}
    (h : (k : WithBot ℕ∞) + 1 ≤ x + 1) : (k : WithBot ℕ∞) ≤ x := by
  induction x using WithBot.recBotCoe with
  | bot => simp at h
  | coe m =>
    have h' : (k : ℕ∞) + 1 ≤ m + 1 := by exact_mod_cast h
    exact_mod_cast (ENat.add_le_add_iff_right ENat.one_ne_top).mp h'

/-- **Hartshorne's connectedness theorem.** The spectrum of a Cohen–Macaulay local ring `A` is
connected in codimension one: its connectedness dimension is at least `dim A - 1`. -/
theorem ringKrullDim_le_ringConnectednessDim_add_one (A : Type u) [CommRing A] [IsLocalRing A]
    [IsCohenMacaulay A] : ringKrullDim A ≤ ringConnectednessDim A + 1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim A = d := by
    have h0 := ringKrullDim_nonneg_of_nontrivial (R := A)
    have htop := ringKrullDim_lt_top (R := A)
    generalize ringKrullDim A = x at h0 htop
    induction x using WithBot.recBotCoe with
    | bot => exact absurd h0 (by simp)
    | coe m =>
      induction m using ENat.recTopCoe with
      | top => exact absurd htop (by simp)
      | coe d => exact ⟨d, rfl⟩
  induction d using Nat.strong_induction_on generalizing A with
  | _ d ih =>
  rw [hd]
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · -- In dimension at most one it suffices that `c(A) ≥ 0`.
    calc (d : WithBot ℕ∞) ≤ 0 + 1 := by exact_mod_cast (by omega : d ≤ 0 + 1)
      _ ≤ ringConnectednessDim A + 1 := add_le_add ringConnectednessDim_nonneg le_rfl
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hCM : Module.IsCohenMacaulay A A := isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
  -- In dimension at least two the depth is at least two, so the punctured spectrum is connected.
  have h₁ : 1 ≤ ringConnectednessDim A := by
    refine TauCeti.IsLocalRing.one_le_ringConnectednessDim_of_two_le_depth A
      (WithBot.coe_le_coe.mp ?_)
    rw [hCM.depth_eq, Module.supportDim_self_eq_ringKrullDim, hd]
    exact WithBot.coe_le_coe.mpr (by norm_cast : (2 : ℕ∞) ≤ ((k + 2 : ℕ) : ℕ∞))
  -- At a prime `p` with `dim (A ⧸ p) = 1`, the localization has dimension `k + 1`.
  have h : ∀ (p : Ideal A) [p.IsPrime], ringKrullDim (A ⧸ p) = 1 →
      (k : WithBot ℕ∞) ≤ ringConnectednessDim (Localization.AtPrime p) := by
    intro p _ hp
    have hdimp : ringKrullDim (Localization.AtPrime p) = (k + 1 : ℕ) := by
      have h := hCM.height_add_ringKrullDim_quotient p
      rw [hp, hd] at h
      have h' : p.height + 1 = ((k + 1 : ℕ) : ℕ∞) + 1 := by
        apply WithBot.coe_injective
        push_cast
        rw [h]
        push_cast
        ring
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,
        WithTop.add_right_cancel ENat.one_ne_top h']
      rfl
    have hk := ih (k + 1) (by omega) (Localization.AtPrime p) hdimp
    rw [hdimp, Nat.cast_add, Nat.cast_one] at hk
    exact natCast_le_of_add_one_le_add_one hk
  calc ((k + 2 : ℕ) : WithBot ℕ∞) = (k : WithBot ℕ∞) + 1 + 1 := by push_cast; ring
    _ ≤ ringConnectednessDim A + 1 := add_le_add (add_one_le_ringConnectednessDim h₁ h) le_rfl

/-- **Hartshorne's connectedness theorem, component form.** Let `A` be a Cohen–Macaulay local ring
of dimension `d`. For every partition of the minimal primes of `A` into two nonempty sets `C` and
`Cᶜ` there are `P ∈ C`, `P' ∈ Cᶜ` and a prime `Q ⊇ P + P'` with `dim (A ⧸ Q) = d - 1`: some
irreducible component of `Spec A` on each side meet in an irreducible closed subset of dimension
`d - 1`. -/
theorem exists_sup_le_and_ringKrullDim_quotient_eq (A : Type u) [CommRing A] [IsLocalRing A]
    [IsCohenMacaulay A] {d : ℕ} (hd : ringKrullDim A = d) {C : Set (Ideal A)}
    (hC : C ⊆ minimalPrimes A) (h₁ : C.Nonempty) (h₂ : (minimalPrimes A \ C).Nonempty) :
    ∃ P ∈ C, ∃ P' ∈ minimalPrimes A \ C, ∃ Q : PrimeSpectrum A,
      P ⊔ P' ≤ Q.asIdeal ∧ ringKrullDim (A ⧸ Q.asIdeal) = (d - 1 : ℕ) := by
  refine TauCeti.exists_sup_le_and_ringKrullDim_quotient_eq ?_ hC h₁ h₂
  have h := ringKrullDim_le_ringConnectednessDim_add_one A
  rw [hd] at h
  rcases d with _ | k
  · exact ringConnectednessDim_nonneg
  · rw [Nat.cast_add, Nat.cast_one] at h
    exact natCast_le_of_add_one_le_add_one h

end TauCeti.Ring.IsCohenMacaulay
