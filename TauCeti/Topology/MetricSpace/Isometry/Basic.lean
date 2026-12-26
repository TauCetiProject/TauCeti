/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Splitting tuples of coordinates is an isometry

For a pseudo-emetric space `α`, the identification `Fin.initLastIsometry α n` of
`Fin (n + 1) → α` with `(Fin n → α) × α`, sending `x` to `(Fin.init x, x (Fin.last n))`, is an
isometry for the sup distances. It is `Fin.appendIsometry n 1` read backwards, with the second
factor `Fin 1 → α` identified with `α`.

So it carries balls, closed balls and spheres around the origin onto the corresponding products: a
ball onto the product of balls, and a sphere onto the union of `sphere ×ˢ closedBall` and
`closedBall ×ˢ sphere`. This is how the characteristic map of a cell of a product with an interval
splits off the interval coordinate.

The same holds for Mathlib's splitting `(Fin.appendIsometryOfEq h).symm` of `Fin n → α` into
`(Fin m → α) × (Fin l → α)` when `m + l = n`, which splits the coordinates of a product cell.

More generally, `Fin.blockIsometryOfEq h` splits `Fin n → α` into consecutive blocks
`Fin (m j) → α`, `j : Fin k`, when `∑ j, m j = n`. It carries the ball around the origin onto the
product of the balls, and the sphere onto the points of the product of the closed balls with one
block on the sphere; this splits the coordinates of a product of `k` cells. It is built from
`IsometryEquiv.piCurry`, currying a family indexed by a sigma type, which is an isometry.

## Main declarations

* `Fin.initLastIsometry`: the isometry `(Fin (n + 1) → α) ≃ᵢ (Fin n → α) × α`.
* `Fin.image_ball_initLastIsometry`, `Fin.image_closedBall_initLastIsometry`,
  `Fin.image_sphere_initLastIsometry`, `Fin.preimage_ball_prod_initLastIsometry`: its images of
  balls, closed balls and spheres around the origin, and its preimage of a product of balls.
* `Fin.image_ball_appendIsometryOfEq_symm`, `Fin.image_closedBall_appendIsometryOfEq_symm`,
  `Fin.image_sphere_appendIsometryOfEq_symm`: the same images for the splitting of `Fin n → α`
  into `(Fin m → α) × (Fin l → α)`, with the membership forms
  `Fin.mem_ball_iff_appendIsometryOfEq_symm`, `Fin.mem_closedBall_iff_appendIsometryOfEq_symm` and
  `Fin.mem_sphere_iff_appendIsometryOfEq_symm`.
* `IsometryEquiv.piCurry`: `Equiv.piCurry` as an isometry.
* `Fin.blockIsometryOfEq`: the isometry `(Fin n → α) ≃ᵢ ∀ j, Fin (m j) → α` splitting coordinates
  into blocks, with its images of balls, closed balls and spheres around the origin
  (`Fin.image_ball_blockIsometryOfEq`, `Fin.image_closedBall_blockIsometryOfEq`,
  `Fin.image_sphere_blockIsometryOfEq`) and the membership forms
  `Fin.mem_ball_iff_blockIsometryOfEq`, `Fin.mem_closedBall_iff_blockIsometryOfEq` and
  `Fin.exists_mem_sphere_blockIsometryOfEq`.
-/

public section

noncomputable section

open Metric Set

namespace IsometryEquiv

/-- Currying a family indexed by a sigma type, `Equiv.piCurry`, as an isometry for the sup
distances. -/
def piCurry {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] (Y : ∀ i, κ i → Type*)
    [∀ i j, PseudoEMetricSpace (Y i j)] : (∀ p : Σ i, κ i, Y p.1 p.2) ≃ᵢ ∀ i j, Y i j where
  toEquiv := Equiv.piCurry Y
  isometry_toFun f g := le_antisymm
    (edist_pi_le_iff.2 fun i ↦ edist_pi_le_iff.2 fun j ↦ edist_le_pi_edist f g ⟨i, j⟩)
    (edist_pi_le_iff.2 fun p ↦
      (edist_le_pi_edist (fun j ↦ f ⟨p.1, j⟩) (fun j ↦ g ⟨p.1, j⟩) p.2).trans
        (edist_le_pi_edist (fun i j ↦ f ⟨i, j⟩) (fun i j ↦ g ⟨i, j⟩) p.1))

@[simp]
theorem piCurry_apply {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (Y : ∀ i, κ i → Type*) [∀ i j, PseudoEMetricSpace (Y i j)] (f : ∀ p : Σ i, κ i, Y p.1 p.2)
    (i : ι) (j : κ i) : piCurry Y f i j = f ⟨i, j⟩ :=
  (rfl)

@[simp]
theorem piCurry_symm_apply {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (Y : ∀ i, κ i → Type*) [∀ i j, PseudoEMetricSpace (Y i j)] (f : ∀ i j, Y i j)
    (p : Σ i, κ i) : (piCurry Y).symm f p = f p.1 p.2 :=
  (rfl)

@[simp]
theorem toEquiv_piCurry {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (Y : ∀ i, κ i → Type*) [∀ i j, PseudoEMetricSpace (Y i j)] :
    (piCurry Y).toEquiv = Equiv.piCurry Y :=
  (rfl)

end IsometryEquiv

namespace Fin

section PseudoEMetricSpace

variable (α : Type*) [PseudoEMetricSpace α]

/-- The identification of `Fin (n + 1) → α` with `(Fin n → α) × α`, splitting off the last
coordinate; it is an isometry for the sup distances. -/
def initLastIsometry (n : ℕ) : (Fin (n + 1) → α) ≃ᵢ (Fin n → α) × α :=
  (Fin.appendIsometry n 1).symm.trans
    { toEquiv := (Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) α)
      isometry_toFun := isometry_id.prodMap (IsometryEquiv.funUnique (Fin 1) α).isometry }

variable {α}

/-- Splitting off the last coordinate sends `x` to `(Fin.init x, x (Fin.last n))`. -/
@[simp]
theorem initLastIsometry_apply {n : ℕ} (x : Fin (n + 1) → α) :
    initLastIsometry α n x = (Fin.init x, x (Fin.last n)) := by
  -- `Fin.appendIsometry` restricts `x` along `Fin.castAdd 1` and `Fin.natAdd n`; the second factor
  -- is a bare `IsometryEquiv` structure, which `simp` evaluates through its `toEquiv`.
  have hinit (i : Fin n) : Fin.castAdd 1 i = i.castSucc := Fin.ext (by simp)
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
  ext i <;> simp [initLastIsometry, ← IsometryEquiv.coe_toEquiv, Fin.init, hinit, hlast]

/-- The inverse of splitting off the last coordinate appends the second component with
`Fin.snoc`. -/
@[simp]
theorem initLastIsometry_symm_apply {n : ℕ} (p : (Fin n → α) × α) :
    (initLastIsometry α n).symm p = Fin.snoc p.1 p.2 := by
  rw [IsometryEquiv.symm_apply_eq, initLastIsometry_apply, Fin.init_snoc, Fin.snoc_last]

/-- Splitting off the last coordinate sends the origin to the origin. -/
theorem initLastIsometry_zero [Zero α] (n : ℕ) : initLastIsometry α n 0 = 0 := by
  ext <;> simp [Fin.init]

/-- Splitting `Fin n → α` into `(Fin m → α) × (Fin l → α)` sends the origin to the origin. -/
theorem appendIsometryOfEq_symm_zero [Zero α] {m l n : ℕ} (h : m + l = n) :
    (appendIsometryOfEq (X := α) h).symm 0 = 0 := by
  ext <;> simp

end PseudoEMetricSpace

section PseudoMetricSpace

variable {α : Type*} [PseudoMetricSpace α] [Zero α]

/-- Splitting off the last coordinate carries the ball of radius `r` around the origin onto the
product of the balls of radius `r` around the origin. -/
theorem image_ball_initLastIsometry (n : ℕ) (r : ℝ) :
    initLastIsometry α n '' ball 0 r = ball 0 r ×ˢ ball 0 r := by
  rw [IsometryEquiv.image_ball, initLastIsometry_zero, ball_prod_same, Prod.zero_eq_mk]

/-- Splitting off the last coordinate carries the closed ball of radius `r` around the origin onto
the product of the closed balls of radius `r` around the origin. -/
theorem image_closedBall_initLastIsometry (n : ℕ) (r : ℝ) :
    initLastIsometry α n '' closedBall 0 r = closedBall 0 r ×ˢ closedBall 0 r := by
  rw [IsometryEquiv.image_closedBall, initLastIsometry_zero, closedBall_prod_same, Prod.zero_eq_mk]

/-- Splitting off the last coordinate carries the sphere of radius `r` around the origin onto the
union of `sphere ×ˢ closedBall` and `closedBall ×ˢ sphere` of radius `r` around the origin. -/
theorem image_sphere_initLastIsometry (n : ℕ) (r : ℝ) :
    initLastIsometry α n '' sphere 0 r =
      sphere 0 r ×ˢ closedBall 0 r ∪ closedBall 0 r ×ˢ sphere 0 r := by
  rw [IsometryEquiv.image_sphere, initLastIsometry_zero, sphere_prod, Prod.fst_zero, Prod.snd_zero]

/-- The preimage under splitting off the last coordinate of the product of the balls of radius `r`
around the origin is the ball of radius `r` around the origin. -/
theorem preimage_ball_prod_initLastIsometry (n : ℕ) (r : ℝ) :
    initLastIsometry α n ⁻¹' (ball 0 r ×ˢ ball 0 r) = ball 0 r :=
  ((initLastIsometry α n).toEquiv.preimage_eq_iff_eq_image _ _).2
    (image_ball_initLastIsometry n r).symm

variable {m l n : ℕ} (h : m + l = n) (r : ℝ)

/-- Splitting `Fin n → α` into `(Fin m → α) × (Fin l → α)` carries the ball of radius `r` around the
origin onto the product of the balls of radius `r` around the origin. -/
theorem image_ball_appendIsometryOfEq_symm :
    (appendIsometryOfEq (X := α) h).symm '' ball 0 r = ball 0 r ×ˢ ball 0 r := by
  rw [IsometryEquiv.image_ball, appendIsometryOfEq_symm_zero, ball_prod_same, Prod.zero_eq_mk]

/-- Splitting `Fin n → α` into `(Fin m → α) × (Fin l → α)` carries the closed ball of radius `r`
around the origin onto the product of the closed balls of radius `r` around the origin. -/
theorem image_closedBall_appendIsometryOfEq_symm :
    (appendIsometryOfEq (X := α) h).symm '' closedBall 0 r = closedBall 0 r ×ˢ closedBall 0 r := by
  rw [IsometryEquiv.image_closedBall, appendIsometryOfEq_symm_zero, closedBall_prod_same,
    Prod.zero_eq_mk]

/-- Splitting `Fin n → α` into `(Fin m → α) × (Fin l → α)` carries the sphere of radius `r` around
the origin onto the union of `sphere ×ˢ closedBall` and `closedBall ×ˢ sphere` of radius `r` around
the origin. -/
theorem image_sphere_appendIsometryOfEq_symm :
    (appendIsometryOfEq (X := α) h).symm '' sphere 0 r =
      sphere 0 r ×ˢ closedBall 0 r ∪ closedBall 0 r ×ˢ sphere 0 r := by
  rw [IsometryEquiv.image_sphere, appendIsometryOfEq_symm_zero, sphere_prod, Prod.fst_zero,
    Prod.snd_zero]

variable {r}

/-- A point lies in the ball of radius `r` around the origin if and only if both parts of its
splitting into `(Fin m → α) × (Fin l → α)` do. -/
theorem mem_ball_iff_appendIsometryOfEq_symm {x : Fin n → α} :
    x ∈ ball 0 r ↔
      ((appendIsometryOfEq h).symm x).1 ∈ ball 0 r ∧
        ((appendIsometryOfEq h).symm x).2 ∈ ball 0 r := by
  rw [← mem_prod, ← image_ball_appendIsometryOfEq_symm h,
    (appendIsometryOfEq h).symm.injective.mem_set_image]

/-- A point lies in the closed ball of radius `r` around the origin if and only if both parts of
its splitting into `(Fin m → α) × (Fin l → α)` do. -/
theorem mem_closedBall_iff_appendIsometryOfEq_symm {x : Fin n → α} :
    x ∈ closedBall 0 r ↔
      ((appendIsometryOfEq h).symm x).1 ∈ closedBall 0 r ∧
        ((appendIsometryOfEq h).symm x).2 ∈ closedBall 0 r := by
  rw [← mem_prod, ← image_closedBall_appendIsometryOfEq_symm h,
    (appendIsometryOfEq h).symm.injective.mem_set_image]

/-- A point lies on the sphere of radius `r` around the origin if and only if one part of its
splitting into `(Fin m → α) × (Fin l → α)` lies on that sphere and the other in the closed ball. -/
theorem mem_sphere_iff_appendIsometryOfEq_symm {x : Fin n → α} :
    x ∈ sphere 0 r ↔
      ((appendIsometryOfEq h).symm x).1 ∈ sphere 0 r ∧
          ((appendIsometryOfEq h).symm x).2 ∈ closedBall 0 r ∨
        ((appendIsometryOfEq h).symm x).1 ∈ closedBall 0 r ∧
          ((appendIsometryOfEq h).symm x).2 ∈ sphere 0 r := by
  rw [← mem_prod, ← mem_prod, ← mem_union, ← image_sphere_appendIsometryOfEq_symm h,
    (appendIsometryOfEq h).symm.injective.mem_set_image]

end PseudoMetricSpace

section Blocks

variable {α : Type*} {k n : ℕ} {m : Fin k → ℕ} (h : ∑ j, m j = n)

section PseudoEMetricSpace

variable [PseudoEMetricSpace α]

/-- Splitting the coordinates of `Fin n → α` into consecutive blocks `Fin (m j) → α`, `j : Fin k`,
of lengths adding up to `n`, in the order of `finSigmaFinEquiv`. It is an isometry for the sup
distances. -/
def blockIsometryOfEq : (Fin n → α) ≃ᵢ ∀ j, Fin (m j) → α :=
  (IsometryEquiv.piCongrLeft (Y := fun _ ↦ α) (finSigmaFinEquiv.trans (finCongr h))).symm.trans
    (IsometryEquiv.piCurry fun _ _ ↦ α)

@[simp]
theorem blockIsometryOfEq_apply (x : Fin n → α) (j : Fin k) (l : Fin (m j)) :
    blockIsometryOfEq h x j l = x (finCongr h (finSigmaFinEquiv ⟨j, l⟩)) :=
  (rfl)

/-- Reassembling blocks: the `i`-th coordinate is read off the block and position of `i`. -/
@[simp]
theorem blockIsometryOfEq_symm_apply (y : ∀ j, Fin (m j) → α) (i : Fin n) :
    (blockIsometryOfEq h).symm y i =
      y (finSigmaFinEquiv.symm (finCongr h.symm i)).1
        (finSigmaFinEquiv.symm (finCongr h.symm i)).2 := by
  obtain ⟨x, rfl⟩ := (blockIsometryOfEq h).surjective y
  simp

/-- Splitting into blocks sends the origin to the origin. -/
@[simp]
theorem blockIsometryOfEq_zero [Zero α] : blockIsometryOfEq h (0 : Fin n → α) = 0 :=
  (rfl)

end PseudoEMetricSpace

section PseudoMetricSpace

variable [PseudoMetricSpace α] [Zero α] {r : ℝ}

/-- Splitting into blocks carries the ball of radius `r > 0` around the origin onto the product of
the balls of radius `r` around the origin. -/
theorem image_ball_blockIsometryOfEq (hr : 0 < r) :
    blockIsometryOfEq h '' ball (0 : Fin n → α) r = univ.pi fun _ ↦ ball 0 r := by
  rw [IsometryEquiv.image_ball, blockIsometryOfEq_zero, ball_pi _ hr]
  simp only [Pi.zero_apply]

/-- Splitting into blocks carries the closed ball of radius `r ≥ 0` around the origin onto the
product of the closed balls of radius `r` around the origin. -/
theorem image_closedBall_blockIsometryOfEq (hr : 0 ≤ r) :
    blockIsometryOfEq h '' closedBall (0 : Fin n → α) r = univ.pi fun _ ↦ closedBall 0 r := by
  rw [IsometryEquiv.image_closedBall, blockIsometryOfEq_zero, closedBall_pi _ hr]
  simp only [Pi.zero_apply]

/-- Splitting into blocks carries the sphere of radius `r > 0` around the origin onto the points of
the product of the closed balls of radius `r` with at least one block on the sphere. -/
theorem image_sphere_blockIsometryOfEq (hr : 0 < r) :
    blockIsometryOfEq h '' sphere (0 : Fin n → α) r =
      (⋃ j, Function.eval j ⁻¹' sphere 0 r) ∩ univ.pi fun _ ↦ closedBall 0 r := by
  rw [IsometryEquiv.image_sphere, blockIsometryOfEq_zero, sphere_pi _ (.inl hr),
    closedBall_pi _ hr.le]
  simp only [Pi.zero_apply]

variable {h}

/-- A point lies in the ball of radius `r > 0` around the origin if and only if all its blocks
do. -/
theorem mem_ball_iff_blockIsometryOfEq (hr : 0 < r) {x : Fin n → α} :
    x ∈ ball 0 r ↔ ∀ j, blockIsometryOfEq h x j ∈ ball 0 r := by
  rw [← (blockIsometryOfEq h).injective.mem_set_image, image_ball_blockIsometryOfEq h hr]
  simp

/-- A point lies in the closed ball of radius `r ≥ 0` around the origin if and only if all its
blocks do. -/
theorem mem_closedBall_iff_blockIsometryOfEq (hr : 0 ≤ r) {x : Fin n → α} :
    x ∈ closedBall 0 r ↔ ∀ j, blockIsometryOfEq h x j ∈ closedBall 0 r := by
  rw [← (blockIsometryOfEq h).injective.mem_set_image, image_closedBall_blockIsometryOfEq h hr]
  simp

/-- A point on the sphere of radius `r > 0` around the origin has a block on that sphere. -/
theorem exists_mem_sphere_blockIsometryOfEq (hr : 0 < r) {x : Fin n → α} (hx : x ∈ sphere 0 r) :
    ∃ j, blockIsometryOfEq h x j ∈ sphere 0 r := by
  have hx' := mem_image_of_mem (blockIsometryOfEq h) hx
  rw [image_sphere_blockIsometryOfEq h hr] at hx'
  simpa using hx'.1

end PseudoMetricSpace

end Blocks

end Fin
