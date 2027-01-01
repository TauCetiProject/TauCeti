/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Data.Bundle
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Identifying the fibres over equal points

For a family `E : X → Type*` of topological modules over a semiring `R`, for instance the fibres of
a vector bundle, an equality `a = b` of points of `X` identifies the fibres `E a` and `E b` as
topological modules (`TauCeti.fiberCast`). This identification does not move points of the total
space (`TauCeti.mk_fiberCast`), so a frame along one map can be read as a frame along another map
with the same values. It is the identity for `rfl` and is compatible with inverses and composition
(`TauCeti.fiberCast_rfl`, `TauCeti.fiberCast_symm`, `TauCeti.fiberCast_trans`), and it commutes
with every family of maps between the fibres of two families (`TauCeti.apply_fiberCast`). For
normed fibres it is a linear isometric equivalence (`TauCeti.fiberCastₗᵢ`), with the same laws.

## Main definitions

* `TauCeti.fiberCast`: the identification `E a ≃L[R] E b` of the fibres over two equal points.
* `TauCeti.fiberCastₗᵢ`: the same identification for normed fibres, as a linear isometric
  equivalence `E a ≃ₗᵢ[R] E b`.

## Main results

* `TauCeti.mk_fiberCast`: `TauCeti.fiberCast` does not move points of the total space.
* `TauCeti.fiberCast_apply`: `TauCeti.fiberCast` acts on a vector by transport along the
  equality.
* `TauCeti.fiberCast_apply_section`: `TauCeti.fiberCast` carries the values of a section to each
  other, and `TauCeti.fiberCast_apply_section_comp` is the same for a section along a map.
-/

public section

noncomputable section

open Bundle

namespace TauCeti

variable {R X : Type*} [Semiring R] {E : X → Type*} [∀ x, AddCommMonoid (E x)]
  [∀ x, Module R (E x)] [∀ x, TopologicalSpace (E x)]

/-- The identification of the fibres of `E` over two equal points, which lets a frame along one
map be read as a frame along another map with the same values. -/
def fiberCast {a b : X} (h : a = b) : E a ≃L[R] E b :=
  h ▸ ContinuousLinearEquiv.refl R (E a)

/-- `TauCeti.fiberCast` does not move points of the total space. -/
@[simp]
theorem mk_fiberCast {F : Type*} {a b : X} (h : a = b) (w : E a) :
    TotalSpace.mk' F b (fiberCast (R := R) h w) = TotalSpace.mk' F a w := by
  subst h
  rfl

/-- `TauCeti.fiberCast` acts on a vector by transport along the equality of base points. -/
theorem fiberCast_apply {a b : X} (h : a = b) (v : E a) : fiberCast (R := R) h v = h ▸ v := by
  subst h
  rfl

/-- The identification of the fibres over a point with themselves is the identity. -/
@[simp]
theorem fiberCast_rfl {a : X} :
    fiberCast (E := E) (rfl : a = a) = ContinuousLinearEquiv.refl R (E a) := by
  ext
  rfl

/-- The inverse of the identification of the fibres along `h` is the identification along
`h.symm`. -/
@[simp]
theorem fiberCast_symm {a b : X} (h : a = b) :
    (fiberCast (R := R) (E := E) h).symm = fiberCast h.symm := by
  subst h
  rfl

/-- Identifications of fibres compose along the composite equality. -/
@[simp]
theorem fiberCast_trans {a b c : X} (h : a = b) (h' : b = c) :
    (fiberCast (R := R) (E := E) h).trans (fiberCast h') = fiberCast (h.trans h') := by
  subst h h'
  rfl

/-- Identifications of fibres commute with any family of maps between the fibres of two
families. -/
theorem apply_fiberCast {E' : X → Type*} [∀ x, AddCommMonoid (E' x)] [∀ x, Module R (E' x)]
    [∀ x, TopologicalSpace (E' x)] (φ : ∀ x, E x → E' x) {a b : X} (h : a = b) (w : E a) :
    φ b (fiberCast (R := R) h w) = fiberCast (R := R) h (φ a w) := by
  subst h
  rfl

/-- The identification of the fibres over `f a` and `f b`, for `a = b`, carries the value at `a` of
a section along `f` to its value at `b`. -/
theorem fiberCast_apply_section_comp {Y : Type*} {f : Y → X} {a b : Y} (hab : a = b)
    (h : f a = f b) (t : ∀ y, E (f y)) : fiberCast (R := R) h (t a) = t b := by
  subst hab
  rfl

/-- The identification of the fibres over equal points `a = b` carries the value at `a` of a section
to its value at `b`. -/
theorem fiberCast_apply_section {a b : X} (h : a = b) (t : ∀ x, E x) :
    fiberCast (R := R) h (t a) = t b :=
  fiberCast_apply_section_comp (f := id) h h t

section Normed

variable {E : X → Type*} [∀ x, SeminormedAddCommGroup (E x)] [∀ x, Module R (E x)]

/-- The identification of the fibres over two equal points, for normed fibres, as a linear isometric
equivalence. -/
def fiberCastₗᵢ {a b : X} (h : a = b) : E a ≃ₗᵢ[R] E b where
  toLinearEquiv := (fiberCast h).toLinearEquiv
  norm_map' v := by
    subst h
    rfl

/-- `TauCeti.fiberCastₗᵢ` is `TauCeti.fiberCast` as a map. -/
@[simp]
theorem coe_fiberCastₗᵢ {a b : X} (h : a = b) :
    ⇑(fiberCastₗᵢ (R := R) (E := E) h) = fiberCast (R := R) h :=
  (rfl)

/-- The isometric identification of the fibres over a point with themselves is the identity. -/
@[simp]
theorem fiberCastₗᵢ_rfl {a : X} :
    fiberCastₗᵢ (E := E) (rfl : a = a) = LinearIsometryEquiv.refl R (E a) := by
  ext
  rfl

/-- The inverse of the isometric identification of the fibres along `h` is the one along
`h.symm`. -/
@[simp]
theorem fiberCastₗᵢ_symm {a b : X} (h : a = b) :
    (fiberCastₗᵢ (R := R) (E := E) h).symm = fiberCastₗᵢ h.symm := by
  subst h
  rfl

/-- Isometric identifications of fibres compose along the composite equality. -/
@[simp]
theorem fiberCastₗᵢ_trans {a b c : X} (h : a = b) (h' : b = c) :
    (fiberCastₗᵢ (R := R) (E := E) h).trans (fiberCastₗᵢ h') = fiberCastₗᵢ (h.trans h') := by
  subst h h'
  rfl

end Normed

end TauCeti
