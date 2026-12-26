/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.RingHom.VCover
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Ideals and v-covers

If a finite family of ring homomorphisms `f k : A → B k` is jointly a v-cover, then an ideal of `A`
which generates the unit ideal of every `B k` is the unit ideal. On spectra: a closed subset of
`Spec A` whose preimages in all `Spec (B k)` are empty is empty.

## Main statements

* `RingHom.IsVCover.eq_top_of_forall_map_eq_top`

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1.
-/

public section

universe u

/-- Let `f k : A → B k` be a finite family of ring homomorphisms such that `A → ∏ B k` is a v-cover.
An ideal of `A` which generates the unit ideal of every `B k` is the unit ideal. -/
theorem RingHom.IsVCover.eq_top_of_forall_map_eq_top {κ : Type} [_root_.Finite κ] {A : Type u}
    [CommRing A] {B : κ → Type u} [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k}
    (hf : (RingHom.pi f).IsVCover) {I : Ideal A} (hI : ∀ k, I.map (f k) = ⊤) : I = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal h
  obtain ⟨q, hq⟩ := hf.comap_surjective ⟨m, hm.isPrime⟩
  obtain ⟨i, r, rfl⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq q
  have hi : I ≤ r.asIdeal.comap (f i) :=
    hIm.trans (congrArg PrimeSpectrum.asIdeal hq).ge
  exact r.isPrime.ne_top (top_unique ((hI i).ge.trans (Ideal.map_le_iff_le_comap.mpr hi)))
