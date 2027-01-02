/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.UniversalDvd.Basic
public import TauCeti.RingTheory.Perfect.Completed.Perfection
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Completed perfection of the universal algebra adjoining quotients of Witt vectors

For an ideal of Witt vectors, adjoin quotients of its elements by a fixed Witt vector
`ξ`, perfect the resulting coefficient ring and complete it at the zeroth coordinate of
`ξ`. This construction has the expected universal property for perfect complete targets
in which the image of `ξ` is regular.
-/

public section

open Ideal

namespace WittVector

universe u v

/-- Adjoin quotients by `ξ` universally among perfect rings complete at `ξ₀` in which
the image of `ξ` is regular. -/
theorem exists_completed_universal_dvd_algebra {p : ℕ} [Fact p.Prime] {k : Type u}
    [CommRing k] (hk : (p : k) = 0) (ξ : WittVector p k) (I : Ideal (WittVector p k)) :
    ∃ (S : Type u) (_ : CommRing S) (j : k →+* S), (p : S) = 0 ∧ PerfectRing S p ∧
      IsAdicComplete (span {j (ξ.coeff 0)}) S ∧
      (∀ w ∈ I, map j ξ ∣ map j w) ∧
      ∀ (T : Type v) [CommRing T] [PerfectRing T p] (f : k →+* T),
        IsAdicComplete (span {f (ξ.coeff 0)}) T → IsRegular (map f ξ) →
        (∀ w ∈ I, map f ξ ∣ map f w) → ∃! g : S →+* T, g.comp j = f := by
  obtain ⟨B, _, b, hb, hB⟩ := exists_universal_dvd_algebra ξ (fun w : I ↦ w.val)
  have he : (p : B) = 0 := by rw [← map_natCast b, hk, map_zero]
  obtain ⟨S, _, s, hs, hp, hc, hS⟩ := TauCeti.exists_completed_perfection p he (b (ξ.coeff 0))
  refine ⟨S, _, s.comp b, hs, hp, hc, fun w hw ↦ ?_, fun T _ _ f ht hr hd ↦ ?_⟩
  · simpa only [map_map_apply] using map_dvd (map s) (hb ⟨w, hw⟩)
  obtain ⟨a, ha, hua⟩ := hB T f hr fun w ↦ hd w w.property
  have ht' : IsAdicComplete (span {a (b (ξ.coeff 0))}) T := by
    rw [← RingHom.comp_apply, ha]
    exact ht
  obtain ⟨g, hg, hug⟩ := hS T a ht'
  refine ⟨g, (congrArg (fun r : B →+* T ↦ r.comp b) hg).trans ha, fun g' hg' ↦ ?_⟩
  exact hug g' (hua _ hg')

end WittVector
