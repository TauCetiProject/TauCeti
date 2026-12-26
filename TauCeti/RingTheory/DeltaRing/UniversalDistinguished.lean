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
* `TauCeti.DeltaRing.UniversalDistinguishedRing.lift`: the universal property, `δ`-maps to `B`
  correspond to distinguished elements of `B`.
* `TauCeti.DeltaRing.UniversalDistinguishedRing.isDeltaMap_ext`: `δ`-maps agreeing on `d` are
  equal.
* `TauCeti.DeltaRing.existsUnique_universalDistinguishedRing_hom`: the universal property, as unique
  existence.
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
universal `δ`-ring with a distinguished element (`UniversalDistinguishedRing.lift`). -/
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

variable {p} {B : Type*} [CommRing B] [DeltaRing p B]

namespace UniversalDistinguishedRing

/-- `δ`-maps out of `UniversalDistinguishedRing p` that agree on `d` are equal. -/
theorem isDeltaMap_ext {f g : UniversalDistinguishedRing p →+* B} (hf : IsDeltaMap p f)
    (hg : IsDeltaMap p g) (h : f (universalDistinguished p) = g (universalDistinguished p)) :
    f = g := by
  have hi := isDeltaMap_algebraMap_localization_deltaFrobeniusSubmonoid p
    (FreeDeltaRing.X () 0 : FreeDeltaRing p Unit)
  refine IsLocalization.ringHom_ext (deltaFrobeniusSubmonoid p (FreeDeltaRing.X () 0)) <|
    FreeDeltaRing.isDeltaMap_ext (hf.comp hi) (hg.comp hi) fun _ ↦ ?_
  rwa [RingHom.comp_apply, RingHom.comp_apply, ← universalDistinguished_def]

/-- For a distinguished `e`, the `δ`-map from the free `δ`-ring sending `d` to `e` sends `δ d` and
its Frobenius iterates to units. -/
private theorem isUnit_freeLift {e : B} (he : IsDistinguished p e)
    (s : deltaFrobeniusSubmonoid p (FreeDeltaRing.X () 0 : FreeDeltaRing p Unit)) :
    IsUnit ((FreeDeltaRing.lift p Unit B fun _ ↦ e).val s) := by
  set f₀ := (FreeDeltaRing.lift p Unit B fun _ ↦ e).val
  have hf₀ : IsDeltaMap p f₀ := (FreeDeltaRing.lift p Unit B fun _ ↦ e).property
  have hX : f₀ (FreeDeltaRing.X () 0) = e := FreeDeltaRing.lift_apply_X _ _ _
  have hφ (n : ℕ) (a : FreeDeltaRing p Unit) (ha : IsUnit (f₀ a)) :
      IsUnit (f₀ ((frobenius p (FreeDeltaRing p Unit))^[n] a)) := by
    induction n generalizing a with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih _ (hf₀.map_frobenius a ▸ ha.map (frobenius p B))
  exact (deltaFrobeniusSubmonoid_le_iff p _ (T := (IsUnit.submonoid B).comap f₀)).mpr
    (fun n ↦ hφ n _ (by rwa [hf₀.map_delta, hX, ← isDistinguished_iff])) s.property

variable (p B) in
/-- **The universal property of the universal distinguished element** (Bhatt and Scholze, Example
2.21): `δ`-maps `UniversalDistinguishedRing p → B` correspond to distinguished elements of `B`. The
`δ`-map attached to `e` sends `d` to `e` (`lift_apply_universalDistinguished`), and a `δ`-map
corresponds to its value on `d` (`lift_symm_apply`). -/
noncomputable def lift : {e : B // IsDistinguished p e} ≃
    {f : UniversalDistinguishedRing p →+* B // IsDeltaMap p f} where
  toFun e := ⟨IsLocalization.lift (isUnit_freeLift e.property),
    isDeltaMap_lift (isDeltaMap_algebraMap_localization_deltaFrobeniusSubmonoid p _)
      (FreeDeltaRing.lift p Unit B fun _ ↦ e.val).property _⟩
  invFun f := ⟨f.val (universalDistinguished p),
    (isDistinguished_universalDistinguished p).map f.property⟩
  -- `universalDistinguished p` is the image of `X () 0` by definition, and `δ^[0]` is the identity.
  left_inv e := Subtype.ext <|
    (IsLocalization.lift_eq (isUnit_freeLift e.property) _).trans (FreeDeltaRing.lift_apply_X _ _ _)
  right_inv f := Subtype.ext <| isDeltaMap_ext (Subtype.property _) f.property
    (IsLocalization.lift_eq _ _ |>.trans (FreeDeltaRing.lift_apply_X _ _ _))

/-- The `δ`-map attached to a distinguished element `e` sends `d` to `e`. -/
@[simp]
theorem lift_apply_universalDistinguished (e : {e : B // IsDistinguished p e}) :
    (lift p B e).val (universalDistinguished p) = e.val :=
  congrArg Subtype.val ((lift p B).symm_apply_apply e)

/-- The distinguished element attached to a `δ`-map is its value on `d`. -/
@[simp]
theorem lift_symm_apply (f : {f : UniversalDistinguishedRing p →+* B // IsDeltaMap p f}) :
    ((lift p B).symm f).val = f.val (universalDistinguished p) :=
  (rfl)

end UniversalDistinguishedRing

/-- **The universal property of the universal distinguished element**, as unique existence: for a
distinguished element `e` of a `δ`-ring `B` there is exactly one `δ`-map to `B` sending `d` to
`e`. -/
theorem existsUnique_universalDistinguishedRing_hom {e : B} (he : IsDistinguished p e) :
    ∃! f : UniversalDistinguishedRing p →+* B,
      IsDeltaMap p f ∧ f (universalDistinguished p) = e :=
  ⟨_, ⟨(UniversalDistinguishedRing.lift p B ⟨e, he⟩).property,
    UniversalDistinguishedRing.lift_apply_universalDistinguished _⟩, fun _ hf ↦
      UniversalDistinguishedRing.isDeltaMap_ext hf.1 (Subtype.property _)
        (hf.2.trans (UniversalDistinguishedRing.lift_apply_universalDistinguished ⟨e, he⟩).symm)⟩

end TauCeti.DeltaRing
