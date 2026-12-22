/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import TauCeti.CategoryTheory.Preadditive.LeftPerfect

/-!
# Commutative semiperfect and perfect rings

Over a commutative ring every idempotent is central, so a decomposition `1 = e₁ + ⋯ + eₙ` into
orthogonal idempotents splits the ring itself as the product of the corners `eᵢR`
(`CompleteOrthogonalIdempotents.ringEquivOfComm`). Combined with Lam's characterization of
semiperfect rings by orthogonal idempotents with local corners
(`TauCeti.isSemiperfectRing_iff_exists_completeOrthogonalIdempotents_isLocalRing_corner`), this
classifies the commutative semiperfect rings: they are exactly the finite products of local rings.
Conversely local rings are semiperfect (`TauCeti.IsSemiperfectRing.of_isLocalRing`) and finite
products of semiperfect rings are semiperfect (`TauCeti.IsSemiperfectRing.pi`).

Since a left perfect ring is semiperfect, and left perfectness passes to quotient rings and to
finite products (`TauCeti.IsLeftPerfectRing.pi`), the same decomposition classifies the commutative
perfect rings: they are the finite products of local rings whose maximal ideals are T-nilpotent.
For a commutative ring, left and right T-nilpotence agree, so these are the rings that are perfect
on either side.

Finally, a commutative Noetherian ring is perfect exactly when it is Artinian. An Artinian ring is
semiprimary, hence perfect. Conversely, the radical of a perfect ring is nil, so it lies in the
nilradical, which is nilpotent in a Noetherian ring; the ring is therefore semiprimary, and a
Noetherian semiprimary ring is Artinian by the Hopkins–Levitzki theorem.

## Main results

* `TauCeti.isSemiperfectRing_iff_exists_ringEquiv_pi`: a commutative ring is semiperfect if and
  only if it is a finite product of local rings.
* `TauCeti.isLeftPerfectRing_iff_isLeftTNilpotent_maximalIdeal`: a commutative local ring is perfect
  if and only if its maximal ideal is T-nilpotent.
* `TauCeti.isLeftPerfectRing_iff_exists_ringEquiv_pi`: a commutative ring is perfect if and only if
  it is a finite product of local rings with T-nilpotent maximal ideals.
* `TauCeti.isLeftPerfectRing_iff_isArtinianRing`: a commutative Noetherian ring is perfect if and
  only if it is Artinian.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 1st ed., Graduate Texts in Mathematics 131,
  Springer (1991): Theorem (23.11), p. 350, for semiperfect rings, and Theorem (23.24), p. 357,
  for perfect rings.
-/

public section

namespace TauCeti

universe u

variable {R : Type u} [CommRing R]

/-- **Commutative semiperfect rings** (Lam (23.11)): a commutative ring is semiperfect if and only
if it is a finite product of local rings. -/
theorem isSemiperfectRing_iff_exists_ringEquiv_pi :
    IsSemiperfectRing R ↔
      ∃ (n : ℕ) (L : Fin n → Type u) (_ : ∀ i, CommRing (L i)) (_ : ∀ i, IsLocalRing (L i)),
        Nonempty (R ≃+* ∀ i, L i) := by
  refine ⟨fun _ ↦ ?_, fun ⟨n, L, _, _, ⟨e⟩⟩ ↦ e.symm.isSemiperfectRing⟩
  obtain ⟨n, f, hf, hloc⟩ :=
    IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := R)
  exact ⟨n, fun i ↦ (hf.idem i).Corner, fun _ ↦ inferInstance, hloc, ⟨hf.ringEquivOfComm⟩⟩

/-- A commutative local ring is perfect if and only if its maximal ideal, which is its Jacobson
radical, is T-nilpotent. -/
theorem isLeftPerfectRing_iff_isLeftTNilpotent_maximalIdeal [IsLocalRing R] :
    IsLeftPerfectRing R ↔ IsLeftTNilpotent (IsLocalRing.maximalIdeal R : Set R) := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact ⟨fun h ↦ h.isLeftTNilpotent, fun h ↦ { isLeftTNilpotent := h }⟩

/-- **Commutative perfect rings** (Lam (23.24)): a commutative ring is perfect if and only if it is
a finite product of local rings whose maximal ideals are T-nilpotent. -/
theorem isLeftPerfectRing_iff_exists_ringEquiv_pi :
    IsLeftPerfectRing R ↔
      ∃ (n : ℕ) (L : Fin n → Type u) (_ : ∀ i, CommRing (L i)) (_ : ∀ i, IsLocalRing (L i)),
        (∀ i, IsLeftTNilpotent (IsLocalRing.maximalIdeal (L i) : Set (L i))) ∧
          Nonempty (R ≃+* ∀ i, L i) := by
  constructor
  · intro _
    obtain ⟨n, L, _, _, ⟨e⟩⟩ := isSemiperfectRing_iff_exists_ringEquiv_pi.mp
      (inferInstance : IsSemiperfectRing R)
    -- Each factor is a quotient of `R`, hence perfect.
    refine ⟨n, L, inferInstance, inferInstance, fun i ↦ ?_, ⟨e⟩⟩
    have := ((Pi.evalRingHom L i).comp e.toRingHom).isLeftPerfectRing_of_surjective
      ((Function.surjective_eval i).comp e.surjective)
    exact isLeftPerfectRing_iff_isLeftTNilpotent_maximalIdeal.mp this
  · rintro ⟨n, L, _, _, hL, ⟨e⟩⟩
    have (i : Fin n) : IsLeftPerfectRing (L i) :=
      isLeftPerfectRing_iff_isLeftTNilpotent_maximalIdeal.mpr (hL i)
    exact e.symm.isLeftPerfectRing

/-- **A commutative Noetherian ring is perfect if and only if it is Artinian.** -/
theorem isLeftPerfectRing_iff_isArtinianRing [IsNoetherianRing R] :
    IsLeftPerfectRing R ↔ IsArtinianRing R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  -- The radical is nil, so it lies in the nilradical, which is nilpotent: `R` is semiprimary.
  have hJ : Ring.jacobson R ≤ nilradical R := fun _ hx ↦
    mem_nilradical.mpr (IsLeftPerfectRing.isNilpotent_of_mem_jacobson hx)
  obtain ⟨k, hk⟩ := IsNoetherianRing.isNilpotent_nilradical R
  have : IsSemiprimaryRing R :=
    ⟨inferInstance, ⟨k, le_bot_iff.mp ((Ideal.pow_right_mono hJ k).trans_eq hk)⟩⟩
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp ‹_›

end TauCeti
