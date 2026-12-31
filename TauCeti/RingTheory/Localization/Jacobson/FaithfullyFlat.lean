/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Localization.Jacobson
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Flat.Pi

/-!
# Faithfully flat covers by localizations along a closed subset

Let `J` be an ideal contained in the Jacobson radical of `R`. Localizing at `S.addIdeal J`, which
inverts the submonoid `S` and keeps the extension of `J` in the Jacobson radical, loses only
the maximal ideals that meet `S`. A finite family of such localizations is therefore jointly
faithfully flat as soon as every maximal ideal of `R` is disjoint from one of the submonoids.

## Main results

* `Submonoid.disjoint_addIdeal_iff`: an ideal containing `J` is disjoint from `S.addIdeal J` if and
  only if it is disjoint from `S`.
* `Submonoid.faithfullyFlat_pi_of_addIdeal`: the faithful flatness criterion.
-/

public section

namespace Submonoid

variable {R : Type*} [CommRing R]

/-- An ideal `m` containing `J` is disjoint from the denominators `S.addIdeal J` if and only if it
is disjoint from `S`. -/
theorem disjoint_addIdeal_iff (S : Submonoid R) {J m : Ideal R} (hJ : J ≤ m) :
    Disjoint (S.addIdeal J : Set R) (m : Set R) ↔ Disjoint (S : Set R) (m : Set R) := by
  refine ⟨fun h ↦ h.mono_left (S.le_addIdeal J), fun h ↦ Set.disjoint_left.mpr fun x hx hxm ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := mem_addIdeal.mp hx
  exact Set.disjoint_left.mp h hs (by simpa using m.sub_mem hxm (hJ hxs))

/-- **Faithfully flat covers by localizations along `V(J)`.** Let `J` lie in the Jacobson radical
of `R`, let `S i` be finitely many submonoids such that every maximal ideal is disjoint from some
`S i`, and let `B i` be the localization of `R` at `(S i).addIdeal J`. Then `∏ B i` is faithfully
flat over `R`. -/
theorem faithfullyFlat_pi_of_addIdeal {ι : Type*} [Finite ι] {S : ι → Submonoid R} {J : Ideal R}
    (hJ : J ≤ Ring.jacobson R) (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    [∀ i, IsLocalization ((S i).addIdeal J) (B i)]
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ i, Disjoint (S i : Set R) (m : Set R)) :
    Module.FaithfullyFlat R (∀ i, B i) := by
  have (i : ι) : Module.Flat R (B i) := IsLocalization.flat _ ((S i).addIdeal J)
  refine Module.FaithfullyFlat.pi_of_exists_submodule_ne_top fun m hm ↦ (h m hm).imp fun i hi ↦ ?_
  rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
  exact (IsLocalization.map_algebraMap_ne_top_iff_disjoint ((S i).addIdeal J) (B i) m).mpr
    (((S i).disjoint_addIdeal_iff (hJ.trans (Ring.jacobson_le_of_isMaximal m))).mpr hi)

end Submonoid
