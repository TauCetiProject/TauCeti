/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The open cone on a topological space

The **open cone** on a topological space `L` (`TauCeti.OpenCone L`) is the space `L × [0, ∞)` with
the base `L × {0}` collapsed to a single point, the apex. It is presented as a quotient of
`(L × ℝ≥0) ⊕ Unit` (`TauCeti.OpenCone.proj`), the extra point `inr ()` being identified with the
base, so that the open cone on the empty space is a single point rather than empty
(`TauCeti.OpenCone.instUniqueOfIsEmpty`). This is the convention under which the cone on the empty
link of an isolated point is that point: in the local models of stratified spaces a point has a
neighbourhood homeomorphic to `ℝᵏ × C(L)` for a compact link `L`, and `L` is empty at points of a
top-dimensional stratum.

Every point of the open cone is the apex or a point `mk x t` at height `t > 0`
(`TauCeti.OpenCone.eq_apex_or_exists_eq_mk`), two points `mk x t` and `mk y s` agree exactly when
`t = s` and either `t = 0` or `x = y` (`TauCeti.OpenCone.mk_eq_mk_iff`), and `mk x t` is the apex
exactly when `t = 0` (`TauCeti.OpenCone.mk_eq_apex_iff`). A property of the apex and of the points
`mk x t` holds everywhere (`TauCeti.OpenCone.induction`), so maps out of the open cone are
determined by these values (`TauCeti.OpenCone.hom_ext`). A map `f : L → ℝ≥0 → Y` taking a
constant value at height zero descends to the open cone (`TauCeti.OpenCone.lift`), uniquely
(`TauCeti.OpenCone.lift_unique`), continuously when `f` is jointly continuous
(`TauCeti.OpenCone.continuous_lift`). A quotient map out of
`(L × ℝ≥0) ⊕ Unit` with the same fibres as `TauCeti.OpenCone.proj` identifies its target with the
open cone (`TauCeti.OpenCone.homeomorphOfIsQuotientMap`). The topology is the quotient topology.

## Main definitions

* `TauCeti.OpenCone L`: the open cone on `L`.
* `TauCeti.OpenCone.mk x t`: the point of height `t` over `x`.
* `TauCeti.OpenCone.apex`: the apex.
* `TauCeti.OpenCone.lift`: the map out of the open cone induced by a map constant at height zero.
* `TauCeti.OpenCone.homeomorphOfIsQuotientMap`: a quotient map with the fibres of the cone
  presents the open cone.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134
  (1991), 375–422, Section 1 (open cones in the definition of a stratified space).
-/

public section

noncomputable section

open scoped NNReal
open Topology

namespace TauCeti

namespace OpenCone

variable (L : Type*)

open Classical in
/-- The normalization presenting the open cone: a point of `L × ℝ≥0` of positive height is
kept, while the points of height zero and the extra point are all sent to `none`. -/
def normalize : (L × ℝ≥0) ⊕ Unit → Option (L × ℝ≥0)
  | .inl p => if p.2 = 0 then none else some p
  | .inr _ => none

/-- The relation presenting the open cone: two points are related when their normalizations
agree. -/
def setoid : Setoid ((L × ℝ≥0) ⊕ Unit) :=
  Setoid.ker (normalize L)

end OpenCone

variable (L : Type*)

/-- The **open cone** `(L × [0, ∞)) / (L × {0})` on a topological space `L`, presented as a
quotient of `(L × ℝ≥0) ⊕ Unit` in which the extra point is identified with the base `L × {0}`.
The open cone on the empty space is a single point, its apex. -/
def OpenCone : Type _ :=
  Quotient (OpenCone.setoid L)

namespace OpenCone

instance [TopologicalSpace L] : TopologicalSpace (OpenCone L) :=
  inferInstanceAs (TopologicalSpace (Quotient (setoid L)))

/-- The quotient map `(L × ℝ≥0) ⊕ Unit → OpenCone L` presenting the open cone. -/
def proj : (L × ℝ≥0) ⊕ Unit → OpenCone L :=
  Quotient.mk (setoid L)

variable {L}

/-- The point of the open cone at height `t` over `x`. -/
def mk (x : L) (t : ℝ≥0) : OpenCone L :=
  proj L (.inl (x, t))

variable (L) in
/-- The apex of the open cone. -/
def apex : OpenCone L :=
  proj L (.inr ())

instance : Inhabited (OpenCone L) :=
  ⟨apex L⟩

@[simp]
theorem proj_inl (p : L × ℝ≥0) : proj L (.inl p) = mk p.1 p.2 :=
  (rfl)

@[simp]
theorem proj_inr (u : Unit) : proj L (.inr u) = apex L :=
  (rfl)

theorem proj_eq_proj_iff {a b : (L × ℝ≥0) ⊕ Unit} :
    proj L a = proj L b ↔ normalize L a = normalize L b :=
  Quotient.eq

variable (L) in
theorem surjective_proj : Function.Surjective (proj L) :=
  Quotient.mk_surjective

/-- Two points of the open cone agree exactly when they have the same height and either this
height is zero or they lie over the same point. -/
@[simp]
theorem mk_eq_mk_iff {x y : L} {t s : ℝ≥0} : mk x t = mk y s ↔ t = s ∧ (t = 0 ∨ x = y) := by
  rw [mk, mk, proj_eq_proj_iff]
  by_cases ht : t = 0 <;> by_cases hs : s = 0
  · simp [normalize, ht, hs]
  · simp [normalize, ht, hs, Ne.symm hs]
  · simp [normalize, ht, hs]
  · simp [normalize, ht, hs, Prod.ext_iff, and_comm]

/-- A point of the open cone is the apex exactly when its height is zero. -/
@[simp]
theorem mk_eq_apex_iff {x : L} {t : ℝ≥0} : mk x t = apex L ↔ t = 0 := by
  rw [mk, apex, proj_eq_proj_iff]
  by_cases ht : t = 0 <;> simp [normalize, ht]

/-- The apex is a point of the open cone exactly when that point has height zero. -/
@[simp]
theorem apex_eq_mk_iff {x : L} {t : ℝ≥0} : apex L = mk x t ↔ t = 0 := by
  rw [eq_comm, mk_eq_apex_iff]

/-- The base `L × {0}` is collapsed to the apex. -/
@[simp]
theorem mk_zero (x : L) : mk x 0 = apex L :=
  mk_eq_apex_iff.2 rfl

/-- Every point of the open cone is the apex or a point of positive height. -/
theorem eq_apex_or_exists_eq_mk (c : OpenCone L) :
    c = apex L ∨ ∃ x t, 0 < t ∧ c = mk x t := by
  obtain ⟨(⟨x, t⟩ | u), rfl⟩ := surjective_proj L c
  · rcases eq_or_ne t 0 with rfl | ht
    · exact .inl (mk_zero x)
    · exact .inr ⟨x, t, pos_iff_ne_zero.2 ht, rfl⟩
  · exact .inl rfl

/-- **Induction on the open cone.** A property of the apex and of every point `mk x t` holds at
every point of the open cone. -/
@[elab_as_elim]
theorem induction {motive : OpenCone L → Prop} (h_apex : motive (apex L))
    (h_mk : ∀ x t, motive (mk x t)) (c : OpenCone L) : motive c := by
  obtain ⟨(⟨x, t⟩ | u), rfl⟩ := surjective_proj L c
  exacts [h_mk x t, h_apex]

/-- Two maps out of the open cone agree when they agree at the apex and at every point
`mk x t`. -/
theorem hom_ext {Y : Type*} {f g : OpenCone L → Y} (h_apex : f (apex L) = g (apex L))
    (h_mk : ∀ x t, f (mk x t) = g (mk x t)) : f = g :=
  funext (induction h_apex h_mk)

/-- The open cone on the empty space is the single point `apex`. -/
instance instUniqueOfIsEmpty [IsEmpty L] : Unique (OpenCone L) where
  uniq c := (eq_apex_or_exists_eq_mk c).resolve_right fun ⟨x, _⟩ ↦ isEmptyElim x

section Lift

variable {Y : Type*}

/-- **The universal property of the open cone.** A map `f : L → ℝ≥0 → Y` taking the constant value
`y₀` at height zero descends to the open cone: `mk x t ↦ f x t`, with the apex going to `y₀`. -/
def lift (f : L → ℝ≥0 → Y) (y₀ : Y) (hf : ∀ x, f x 0 = y₀) : OpenCone L → Y :=
  Quotient.lift (Sum.elim (fun p ↦ f p.1 p.2) fun _ ↦ y₀) fun a b hab ↦ by
    -- The map factors through `normalize`, which presents the cone.
    have key (c : (L × ℝ≥0) ⊕ Unit) :
        Sum.elim (fun p ↦ f p.1 p.2) (fun _ ↦ y₀) c =
          (normalize L c).elim y₀ fun p ↦ f p.1 p.2 := by
      rcases c with ⟨x, t⟩ | u
      · by_cases ht : t = 0
        · simp [normalize, ht, hf]
        · simp [normalize, ht]
      · rfl
    rw [key, key, show normalize L a = normalize L b from hab]

@[simp]
theorem lift_mk (f : L → ℝ≥0 → Y) (y₀ : Y) (hf : ∀ x, f x 0 = y₀) (x : L) (t : ℝ≥0) :
    lift f y₀ hf (mk x t) = f x t :=
  (rfl)

@[simp]
theorem lift_apex (f : L → ℝ≥0 → Y) (y₀ : Y) (hf : ∀ x, f x 0 = y₀) :
    lift f y₀ hf (apex L) = y₀ :=
  (rfl)

/-- The map out of the open cone induced by `f` is the only one sending `mk x t` to `f x t` and
the apex to `y₀`. -/
theorem lift_unique (f : L → ℝ≥0 → Y) (y₀ : Y) (hf : ∀ x, f x 0 = y₀) {g : OpenCone L → Y}
    (h_apex : g (apex L) = y₀) (h_mk : ∀ x t, g (mk x t) = f x t) : g = lift f y₀ hf :=
  hom_ext h_apex h_mk

end Lift

variable [TopologicalSpace L]

variable (L) in
theorem isQuotientMap_proj : IsQuotientMap (proj L) :=
  isQuotientMap_quotient_mk'

variable (L) in
@[fun_prop]
theorem continuous_proj : Continuous (proj L) :=
  continuous_quotient_mk'

/-- The point of height `t` over `x` depends continuously on `(x, t)`. -/
@[fun_prop]
theorem continuous_mk : Continuous fun p : L × ℝ≥0 ↦ mk p.1 p.2 :=
  (continuous_proj L).comp continuous_inl

/-- The map out of the open cone induced by a jointly continuous `f` is continuous. -/
theorem continuous_lift {Y : Type*} [TopologicalSpace Y] {f : L → ℝ≥0 → Y} {y₀ : Y}
    {hf : ∀ x, f x 0 = y₀} (hfc : Continuous fun p : L × ℝ≥0 ↦ f p.1 p.2) :
    Continuous (lift f y₀ hf) :=
  (isQuotientMap_proj L).continuous_iff.2 (continuous_sum_dom.2 ⟨hfc, continuous_const⟩)

section Homeomorph

variable {Y : Type*} [TopologicalSpace Y] {q : (L × ℝ≥0) ⊕ Unit → Y}

/-- **A quotient map with the fibres of the cone presents the open cone.** If a quotient map
`q : (L × ℝ≥0) ⊕ Unit → Y` identifies two points exactly when `TauCeti.OpenCone.proj` does, then
`Y` is homeomorphic to the open cone on `L`, by the map sending `proj p` to `q p`. -/
def homeomorphOfIsQuotientMap (hq : IsQuotientMap q)
    (h : ∀ a b, q a = q b ↔ proj L a = proj L b) : OpenCone L ≃ₜ Y :=
  (Homeomorph.Quotient.congrRight (r' := Setoid.ker q)
    (fun a b ↦ (proj_eq_proj_iff (a := a) (b := b)).symm.trans (h a b).symm)).trans
    (hq.homeomorph (f := ⟨q, hq.continuous⟩))

@[simp]
theorem homeomorphOfIsQuotientMap_proj (hq : IsQuotientMap q)
    (h : ∀ a b, q a = q b ↔ proj L a = proj L b) (p : (L × ℝ≥0) ⊕ Unit) :
    homeomorphOfIsQuotientMap hq h (proj L p) = q p :=
  (rfl)

@[simp]
theorem homeomorphOfIsQuotientMap_mk (hq : IsQuotientMap q)
    (h : ∀ a b, q a = q b ↔ proj L a = proj L b) (x : L) (t : ℝ≥0) :
    homeomorphOfIsQuotientMap hq h (mk x t) = q (.inl (x, t)) :=
  (rfl)

@[simp]
theorem homeomorphOfIsQuotientMap_apex (hq : IsQuotientMap q)
    (h : ∀ a b, q a = q b ↔ proj L a = proj L b) :
    homeomorphOfIsQuotientMap hq h (apex L) = q (.inr ()) :=
  (rfl)

end Homeomorph

end OpenCone

end TauCeti
