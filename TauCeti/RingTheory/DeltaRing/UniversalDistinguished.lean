/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Free
public import TauCeti.RingTheory.DeltaRing.Localization
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.DeltaRing.Frobenius.Flat

/-!
# The universal `δ`-ring with a distinguished element

Localize the free `δ`-ring on one element `d` at `δ d` and its Frobenius iterates. In the resulting
`δ`-ring `TauCeti.DeltaRing.UniversalDistinguishedRing p` the element `d` is distinguished, and
`δ`-maps from it to a `δ`-ring `B` correspond to distinguished elements of `B`. This is
`ℤ{d, δ(d)⁻¹}` in the notation of Bhatt and Scholze. The pair `(p, d)` is weakly regular, and the
Frobenius lift is flat.

## Main definitions

* `TauCeti.DeltaRing.UniversalDistinguishedRing p`: the universal `δ`-ring with a distinguished
  element.
* `TauCeti.DeltaRing.universalDistinguished p`: its distinguished element `d`.

## Main results

* `TauCeti.DeltaRing.isDistinguished_universalDistinguished`: `d` is distinguished.
* `TauCeti.DeltaRing.existsUnique_universalDistinguishedRing_hom`: the universal property.
* `TauCeti.DeltaRing.isWeaklyRegular_natCast_universalDistinguished`: `(p, d)` is weakly regular.
* `TauCeti.DeltaRing.flat_frobenius_universalDistinguishedRing`: the Frobenius lift is flat.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.21.
-/

public section

noncomputable section

namespace TauCeti.DeltaRing

open RingTheory.Sequence

variable {p : ℕ} [Fact p.Prime]

variable (p)

/-- The free `δ`-ring on one element `d`, localized at `δ d` and its Frobenius iterates: the
universal `δ`-ring with a distinguished element (`existsUnique_universalDistinguishedRing_hom`). -/
abbrev UniversalDistinguishedRing : Type :=
  Localization (deltaFrobeniusSubmonoid p (FreeDeltaRing.X () 0 : FreeDeltaRing p Unit))

/-- The universal distinguished element, the free variable `d`. -/
def universalDistinguished : UniversalDistinguishedRing p :=
  algebraMap (FreeDeltaRing p Unit) _ (FreeDeltaRing.X () 0)

/-- The universal distinguished element is the image of the free variable. -/
theorem universalDistinguished_def : universalDistinguished p =
    algebraMap (FreeDeltaRing p Unit) (UniversalDistinguishedRing p) (FreeDeltaRing.X () 0) :=
  (rfl)

/-- The universal distinguished element is distinguished. -/
theorem isDistinguished_universalDistinguished : IsDistinguished p (universalDistinguished p) :=
  isDistinguished_algebraMap_localization_deltaFrobeniusSubmonoid p _

/-- `(p, d)` is a weakly regular pair for the universal distinguished element `d`. -/
theorem isWeaklyRegular_natCast_universalDistinguished :
    IsWeaklyRegular (UniversalDistinguishedRing p)
      [(p : UniversalDistinguishedRing p), universalDistinguished p] := by
  have h := (FreeDeltaRing.isWeaklyRegular_natCast_X (p := p) () 0).of_isLocalization
    (UniversalDistinguishedRing p) (deltaFrobeniusSubmonoid p (FreeDeltaRing.X () 0))
  rw [List.map_cons, List.map_cons, List.map_nil, map_natCast] at h
  exact h

/-- The Frobenius lift of the universal `δ`-ring with a distinguished element is flat. -/
theorem flat_frobenius_universalDistinguishedRing :
    (frobenius p (UniversalDistinguishedRing p)).Flat :=
  flat_frobenius_of_isLocalization (deltaFrobeniusSubmonoid p (FreeDeltaRing.X () 0))
    (isDeltaMap_algebraMap_localization_deltaFrobeniusSubmonoid p _)
    FreeDeltaRing.faithfullyFlat_frobenius.flat

variable {p}

/-- **The universal property of the universal distinguished element**: for a distinguished element
`e` of a `δ`-ring `B` there is exactly one `δ`-map to `B` sending `d` to `e`. -/
theorem existsUnique_universalDistinguishedRing_hom {B : Type*} [CommRing B] [DeltaRing p B] {e : B}
    (he : IsDistinguished p e) :
    ∃! f : UniversalDistinguishedRing p →+* B,
      IsDeltaMap p f ∧ f (universalDistinguished p) = e := by
  let S := deltaFrobeniusSubmonoid p (FreeDeltaRing.X () 0 : FreeDeltaRing p Unit)
  obtain ⟨f₀, hf₀, hX⟩ : ∃ f : FreeDeltaRing p Unit →+* B,
      IsDeltaMap p f ∧ f (FreeDeltaRing.X () 0) = e :=
    ⟨_, (FreeDeltaRing.lift p Unit B fun _ ↦ e).property, FreeDeltaRing.lift_apply_X _ _ _⟩
  have hφ (n : ℕ) (a : FreeDeltaRing p Unit) (ha : IsUnit (f₀ a)) :
      IsUnit (f₀ ((frobenius p (FreeDeltaRing p Unit))^[n] a)) := by
    induction n generalizing a with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih _ (hf₀.map_frobenius a ▸ ha.map (frobenius p B))
  have hu (s : S) : IsUnit (f₀ s) :=
    (deltaFrobeniusSubmonoid_le_iff p _ (T := (IsUnit.submonoid B).comap f₀)).mpr
      (fun n ↦ hφ n _ (by rwa [hf₀.map_delta, hX, ← isDistinguished_iff])) s.property
  have hi := isDeltaMap_algebraMap_localization_deltaFrobeniusSubmonoid p
    (FreeDeltaRing.X () 0 : FreeDeltaRing p Unit)
  refine ⟨IsLocalization.lift hu, ⟨isDeltaMap_lift hi hf₀ hu,
    (IsLocalization.lift_eq hu _).trans hX⟩, fun f hf ↦ IsLocalization.ringHom_ext S ?_⟩
  rw [IsLocalization.lift_comp]
  exact FreeDeltaRing.isDeltaMap_ext (hf.1.comp hi) hf₀ fun _ ↦ hf.2.trans hX.symm

end TauCeti.DeltaRing
