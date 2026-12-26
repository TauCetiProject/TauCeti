/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# Attaching a cell to a sphere

Let `f : Sᵏ → Sⁿ` be a continuous map from the unit sphere of `EuclideanSpace ℝ (Fin (k + 1))` to
the unit sphere of `EuclideanSpace ℝ ι`, for `ι` of cardinality `n + 1`, with `n ≤ k`. Attaching a
`(k + 1)`-cell to `Sⁿ` along `f` gives the mapping cone `Sⁿ ∪_f Dᵏ⁺¹` of `f`. This file realizes it
as a subset of the product `EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))`, and shows that it
is a finite CW complex with one more cell than `Sⁿ`.

More generally, for real normed spaces `E` and `F` and `f : S(E) → S(F)` between their unit
spheres, `TauCeti.sphereMappingCone f ⊆ F × E` is the union of `S(F) × {0}` with the image of the
closed unit ball of `E` under the map (`TauCeti.sphereMappingConeDiskMap f`)

  `x ↦ (‖x‖ • f (‖x‖⁻¹ • x), (1 - ‖x‖) • x)`.

On the unit sphere this map is `x ↦ (f x, 0)` (`TauCeti.sphereMappingConeDiskMap_coe_sphere`), so
the ball is attached along `f`. On the open ball it is injective and misses `S(F) × {0}`: the norm
of the first coordinate is `‖x‖` (`TauCeti.norm_sphereMappingConeDiskMap_fst`), and the second
coordinate then determines `x`. So no quotient space is needed, and the ambient space is Hausdorff.

The CW structure `TauCeti.sphereMappingConeCWComplex h hk f` on `Sⁿ ∪_f Dᵏ⁺¹`, for `hk : n ≤ k`, has
the cells of the CW structure `TauCeti.sphereCWComplex h` on `Sⁿ`, a `0`-cell and an `n`-cell
(`TauCeti.sphereMappingConeSphereCell`), and one `(k + 1)`-cell
(`TauCeti.sphereMappingConeTopCell`).
The characteristic map of the `(k + 1)`-cell (`TauCeti.sphereMappingConeTopCellMap f`) is
`TauCeti.sphereMappingConeDiskMap f` after the radial homeomorphism
`ContinuousLinearEquiv.unitBallHomeomorph` from the closed unit ball of the sup norm on
`Fin (k + 1) → ℝ` to the Euclidean disk; on the boundary sphere it is `f`. The hypothesis `n ≤ k`
makes the cells of `Sⁿ` lower-dimensional than the attached cell, so that its boundary lies in
them.

For `k = n` these are the complexes `Sⁿ ∪_f eⁿ⁺¹` on which cellular boundary formulas are tested.
For `n ≥ 1` the only cellular differential that can be nonzero is the one from the `(n + 1)`-cell
to the `n`-cell, which is multiplication by the degree of `f`; this file supplies the CW structure,
not that computation. For `n ≥ 1` and `f` of degree `m ≠ 0` these spaces are the Moore spaces
`M(ℤ/m, n)`, and for `n = 1` and `f z = z²` the real projective plane. For `k = 2n - 1` they are
the two-cell complexes `Sⁿ ∪_f e²ⁿ` whose cohomology ring defines the Hopf invariant of `f`; for
the Hopf fibration `S³ → S²` this is the complex projective plane.

## Main definitions and results

* `TauCeti.sphereMappingConeDiskMap f`: the map attaching the unit ball along `f`, continuous by
  `TauCeti.continuous_sphereMappingConeDiskMap`.
* `TauCeti.sphereMappingCone f`: the space obtained by attaching the unit ball along `f`.
* `TauCeti.sphereMappingConeCompMap f g`: the map from the space attached along `f ∘ g` to the one
  attached along `f`, the identity on the sphere and the cone over `g` on the ball.
* `TauCeti.sphereMappingConeIncl f`: the inclusion `a ↦ (a, 0)` of the sphere.
* `TauCeti.sphereMappingConeCompLeftMap f g`: for a map `g : S(F) → S(G)` of spheres, the map
  from the space attached along `f` to the one attached along `g ∘ f`, which is `g` on the sphere
  and the identity on the ball.
* `TauCeti.sphereMappingConeTopCellMap f`: the characteristic map of the `(k + 1)`-cell.
* `TauCeti.sphereMappingConeCWComplex h hk f`: the CW structure, which is finite
  (`TauCeti.finite_sphereMappingConeCWComplex`) with cells in dimensions `0`, `n` and `k + 1`
  (`TauCeti.nat_card_cell_sphereMappingConeCWComplex`,
  `TauCeti.isEmpty_cell_sphereMappingConeCWComplex`), each unique for `n ≠ 0`
  (`TauCeti.uniqueCellZeroSphereMappingConeCWComplex`,
  `TauCeti.uniqueCellSphereMappingConeCWComplex`,
  `TauCeti.uniqueTopCellSphereMappingConeCWComplex`).
* `TauCeti.sphereMappingConeSkeletonHomeomorph h hk f`: the identification of the `k`-skeleton with
  `Sⁿ`, by `a ↦ (a, 0)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0 for attaching cells and mapping cones, and Section 2.2 for cellular homology and the
  Moore spaces `Sⁿ ∪_f eⁿ⁺¹` with `f` of degree `m`, and Section 4.B for the Hopf invariant of a
  map `S²ⁿ⁻¹ → Sⁿ`.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

section DiskMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (f : C(sphere (0 : E) 1, sphere (0 : F) 1))

/-- The map from the unit ball of `E` attaching it to the unit sphere of `F` along
`f : S(E) → S(F)`. It sends `x` to `(‖x‖ • f (‖x‖⁻¹ • x), (1 - ‖x‖) • x)` in `F × E`, and `0` to
`0`; its first coordinate is the cone `TauCeti.sphereCone f` over `f`. It is `x ↦ (f x, 0)` on the
unit sphere (`TauCeti.sphereMappingConeDiskMap_coe_sphere`), and on the open unit ball it is
injective and misses `S(F) × {0}`. -/
def sphereMappingConeDiskMap (x : E) : F × E :=
  (sphereCone (fun u ↦ (f u : F)) x, (1 - ‖x‖) • x)

/-- The first coordinate of `TauCeti.sphereMappingConeDiskMap f` is the cone over `f`. -/
theorem sphereMappingConeDiskMap_fst (x : E) :
    (sphereMappingConeDiskMap f x).1 = sphereCone (fun u ↦ (f u : F)) x :=
  (rfl)

@[simp]
theorem sphereMappingConeDiskMap_snd (x : E) :
    (sphereMappingConeDiskMap f x).2 = (1 - ‖x‖) • x :=
  (rfl)

@[simp]
theorem sphereMappingConeDiskMap_zero : sphereMappingConeDiskMap f 0 = 0 := by
  simp [sphereMappingConeDiskMap]

/-- The first coordinate of `TauCeti.sphereMappingConeDiskMap f x` has norm `‖x‖`. -/
@[simp]
theorem norm_sphereMappingConeDiskMap_fst (x : E) :
    ‖(sphereMappingConeDiskMap f x).1‖ = ‖x‖ :=
  norm_sphereCone (fun u ↦ norm_eq_of_mem_sphere (f u)) x

/-- On the unit sphere, `TauCeti.sphereMappingConeDiskMap f` is `x ↦ (f x, 0)`: the ball is
attached along `f`. -/
@[simp]
theorem sphereMappingConeDiskMap_coe_sphere (x : sphere (0 : E) 1) :
    sphereMappingConeDiskMap f x = ((f x : F), 0) := by
  simp [sphereMappingConeDiskMap, norm_eq_of_mem_sphere x]

/-- The map attaching the unit ball along `f` is continuous, including at the origin, where the
direction `‖x‖⁻¹ • x` is undefined. -/
theorem continuous_sphereMappingConeDiskMap : Continuous (sphereMappingConeDiskMap f) :=
  (continuous_sphereCone (by fun_prop) fun u ↦ (norm_eq_of_mem_sphere (f u)).le).prodMk
    ((continuous_const.sub continuous_norm).smul continuous_id)

/-- On the open unit ball, the second coordinate of `TauCeti.sphereMappingConeDiskMap f`, rescaled
by the norm of the first, recovers the point. -/
private theorem inv_smul_sphereMappingConeDiskMap {x : E} (hx : ‖x‖ < 1) :
    (1 - ‖(sphereMappingConeDiskMap f x).1‖)⁻¹ • (sphereMappingConeDiskMap f x).2 = x := by
  rw [norm_sphereMappingConeDiskMap_fst, sphereMappingConeDiskMap_snd, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.2 hx.ne'), one_smul]

/-- On the open unit ball, `TauCeti.sphereMappingConeDiskMap f` misses `S(F) × {0}`. -/
private theorem sphereMappingConeDiskMap_notMem_sphere {x : E} (hx : ‖x‖ < 1) :
    sphereMappingConeDiskMap f x ∉ (fun a ↦ (a, (0 : E))) '' sphere (0 : F) 1 := by
  rintro ⟨a, ha, hax⟩
  have h2 : (1 - ‖x‖) • x = 0 := by rw [← sphereMappingConeDiskMap_snd f, ← hax]
  obtain rfl : x = 0 := (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hx.ne')
  have h1 : ‖a‖ = 0 := by simpa using congrArg (fun p ↦ ‖p.1‖) hax
  simp [mem_sphere_zero_iff_norm.1 ha] at h1

/-- The space obtained from the unit sphere `S(F)` by attaching the closed unit ball of `E` along
`f : S(E) → S(F)`: the union of `S(F) × {0}` with the image of the closed unit ball under
`TauCeti.sphereMappingConeDiskMap f`, inside `F × E`. For `E` of finite dimension this is the
mapping cone of `f`. -/
def sphereMappingCone : Set (F × E) :=
  (fun a ↦ (a, 0)) '' sphere (0 : F) 1 ∪ sphereMappingConeDiskMap f '' closedBall 0 1

@[simp]
theorem mem_sphereMappingCone {p : F × E} :
    p ∈ sphereMappingCone f ↔ (∃ a ∈ sphere (0 : F) 1, (a, 0) = p) ∨
      ∃ x ∈ closedBall (0 : E) 1, sphereMappingConeDiskMap f x = p :=
  Iff.rfl

variable (g : C(sphere (0 : E) 1, sphere (0 : E) 1))

/-- The cone over `g` carries the disk attached along `f ∘ g` to the disk attached along `f`. -/
theorem sphereMappingConeDiskMap_comp {x : E} (hx : ‖x‖ ≤ 1) :
    ((sphereMappingConeDiskMap (f.comp g) x).1,
        g.sphereCone (sphereMappingConeDiskMap (f.comp g) x).2) =
      sphereMappingConeDiskMap f (g.sphereCone x) := by
  refine Prod.ext ?_ ?_
  · rw [sphereMappingConeDiskMap_fst, sphereMappingConeDiskMap_fst, ContinuousMap.coe_sphereCone,
      sphereCone_sphereCone]
    rfl
  · rw [sphereMappingConeDiskMap_snd, sphereMappingConeDiskMap_snd,
      ContinuousMap.norm_sphereCone_apply, ContinuousMap.coe_sphereCone,
      sphereCone_smul (sub_nonneg.2 hx)]

/-- The map `Sⁿ ∪_{f ∘ g} Dᵏ⁺¹ → Sⁿ ∪_f Dᵏ⁺¹`, `(p, e) ↦ (p, C g e)`, which is the identity on `Sⁿ`
and the cone `C g` over `g` on the attached disk
(`TauCeti.sphereMappingConeDiskMap_comp`). -/
def sphereMappingConeCompMap : C(sphereMappingCone (f.comp g), sphereMappingCone f) where
  toFun p := ⟨((p : F × E).1, g.sphereCone (p : F × E).2), by
    obtain ⟨a, ha, hp⟩ | ⟨x, hx, hp⟩ := (mem_sphereMappingCone _).1 p.property <;> rw [← hp]
    -- a point `(a, 0)` of the sphere is fixed, and a point of the disk moves along `C g`
    · exact (mem_sphereMappingCone f).2 (Or.inl ⟨a, ha, by simp⟩)
    · rw [sphereMappingConeDiskMap_comp f g (mem_closedBall_zero_iff.1 hx)]
      exact (mem_sphereMappingCone f).2 (Or.inr ⟨_, by simpa using hx, rfl⟩)⟩
  continuous_toFun := by fun_prop

/-- `TauCeti.sphereMappingConeCompMap f g` keeps the first coordinate and applies the cone over `g`
to the second. -/
@[simp]
theorem coe_sphereMappingConeCompMap_apply (p : sphereMappingCone (f.comp g)) :
    (sphereMappingConeCompMap f g p : F × E) = ((p : F × E).1, g.sphereCone (p : F × E).2) :=
  (rfl)

end DiskMap

section CompLeft

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (f : C(sphere (0 : E) 1, sphere (0 : F) 1))

/-- The inclusion `a ↦ (a, 0)` of the unit sphere `S(F)` into the space
`TauCeti.sphereMappingCone f` obtained by attaching the ball along `f`. -/
def sphereMappingConeIncl : C(sphere (0 : F) 1, sphereMappingCone f) where
  toFun a := ⟨((a : F), 0), (mem_sphereMappingCone f).2 (Or.inl ⟨a, a.property, rfl⟩)⟩
  continuous_toFun := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _

@[simp]
theorem coe_sphereMappingConeIncl_apply (a : sphere (0 : F) 1) :
    (sphereMappingConeIncl f a : F × E) = ((a : F), 0) :=
  (rfl)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  (g : C(sphere (0 : F) 1, sphere (0 : G) 1))

/-- The cone over `g` carries the disk attached along `f` to the disk attached along `g ∘ f`. -/
theorem sphereMappingConeDiskMap_comp_left (x : E) :
    (g.sphereCone (sphereMappingConeDiskMap f x).1, (sphereMappingConeDiskMap f x).2) =
      sphereMappingConeDiskMap (g.comp f) x := by
  refine Prod.ext ?_ rfl
  rw [sphereMappingConeDiskMap_fst, sphereMappingConeDiskMap_fst, ContinuousMap.coe_sphereCone]
  exact sphereCone_sphereCone _ f x

/-- The map `S(F) ∪_f D(E) → S(G) ∪_{g ∘ f} D(E)`, `(p, e) ↦ (C g p, e)`, which is `g` on `S(F)`
(`TauCeti.sphereMappingConeCompLeftMap_comp_sphereMappingConeIncl`) and carries the attached disk
identically onto the attached disk (`TauCeti.sphereMappingConeDiskMap_comp_left`). -/
def sphereMappingConeCompLeftMap : C(sphereMappingCone f, sphereMappingCone (g.comp f)) where
  toFun p := ⟨(g.sphereCone (p : F × E).1, (p : F × E).2), by
    obtain ⟨a, ha, hp⟩ | ⟨x, hx, hp⟩ := (mem_sphereMappingCone _).1 p.property <;> rw [← hp]
    -- a point `(a, 0)` of the sphere moves along `g`, and a point of the disk stays where it is
    · refine (mem_sphereMappingCone _).2 (Or.inl ⟨g ⟨a, ha⟩, (g ⟨a, ha⟩).property, ?_⟩)
      rw [← ContinuousMap.sphereCone_apply_coe g ⟨a, ha⟩]
    · rw [sphereMappingConeDiskMap_comp_left]
      exact (mem_sphereMappingCone _).2 (Or.inr ⟨x, hx, rfl⟩)⟩
  continuous_toFun := by fun_prop

/-- `TauCeti.sphereMappingConeCompLeftMap f g` applies the cone over `g` to the first coordinate
and keeps the second. -/
@[simp]
theorem coe_sphereMappingConeCompLeftMap_apply (p : sphereMappingCone f) :
    (sphereMappingConeCompLeftMap f g p : G × E) = (g.sphereCone (p : F × E).1, (p : F × E).2) :=
  (rfl)

/-- On the sphere, `TauCeti.sphereMappingConeCompLeftMap f g` is `g`: it sends `(a, 0)` to
`(g a, 0)`. -/
@[simp]
theorem sphereMappingConeCompLeftMap_sphereMappingConeIncl_apply (a : sphere (0 : F) 1) :
    sphereMappingConeCompLeftMap f g (sphereMappingConeIncl f a) =
      sphereMappingConeIncl (g.comp f) (g a) := by
  apply Subtype.ext
  simp

/-- On the sphere, `TauCeti.sphereMappingConeCompLeftMap f g` is `g`. -/
theorem sphereMappingConeCompLeftMap_comp_sphereMappingConeIncl :
    (sphereMappingConeCompLeftMap f g).comp (sphereMappingConeIncl f) =
      (sphereMappingConeIncl (g.comp f)).comp g :=
  ContinuousMap.ext (sphereMappingConeCompLeftMap_sphereMappingConeIncl_apply f g)

end CompLeft

variable {ι : Type u} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1) (hk : n ≤ k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

/-- The characteristic map of the `(k + 1)`-cell of `Sⁿ ∪_f Dᵏ⁺¹`: the map
`TauCeti.sphereMappingConeDiskMap f` attaching the disk, after the radial
homeomorphism from the closed unit ball of the sup norm on `Fin (k + 1) → ℝ` to the Euclidean disk.
It maps the open unit ball bijectively onto the image of the open disk. -/
def sphereMappingConeTopCellMap :
    PartialEquiv (Fin (k + 1) → ℝ) (EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) where
  toFun y :=
    sphereMappingConeDiskMap f ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph.symm y)
  invFun p := (EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph ((1 - ‖p.1‖)⁻¹ • p.2)
  source := ball 0 1
  target := sphereMappingConeDiskMap f '' ball 0 1
  map_source' y hy := mem_image_of_mem _ (mem_ball_zero_iff.2
    ((EuclideanSpace.equiv _ ℝ).norm_unitBallHomeomorph_symm_lt_one_iff.2 (mem_ball_zero_iff.1 hy)))
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [inv_smul_sphereMappingConeDiskMap f (mem_ball_zero_iff.1 hx)]
    exact mem_ball_zero_iff.2
      ((EuclideanSpace.equiv _ ℝ).norm_unitBallHomeomorph_lt_one_iff.2 (mem_ball_zero_iff.1 hx))
  left_inv' y hy := by
    rw [inv_smul_sphereMappingConeDiskMap f
      ((EuclideanSpace.equiv _ ℝ).norm_unitBallHomeomorph_symm_lt_one_iff.2
        (mem_ball_zero_iff.1 hy)), Homeomorph.apply_symm_apply]
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [inv_smul_sphereMappingConeDiskMap f (mem_ball_zero_iff.1 hx), Homeomorph.symm_apply_apply]

@[simp]
theorem sphereMappingConeTopCellMap_source : (sphereMappingConeTopCellMap f).source = ball 0 1 :=
  (rfl)

@[simp]
theorem sphereMappingConeTopCellMap_target :
    (sphereMappingConeTopCellMap f).target = sphereMappingConeDiskMap f '' ball 0 1 :=
  (rfl)

theorem sphereMappingConeTopCellMap_apply (y : Fin (k + 1) → ℝ) :
    sphereMappingConeTopCellMap f y =
      sphereMappingConeDiskMap f
        ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph.symm y) :=
  (rfl)

theorem sphereMappingConeTopCellMap_symm_apply
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) :
    (sphereMappingConeTopCellMap f).symm p =
      (EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph ((1 - ‖p.1‖)⁻¹ • p.2) :=
  (rfl)

/-- Read through the radial homeomorphism, the characteristic map of the `(k + 1)`-cell is
`TauCeti.sphereMappingConeDiskMap f`. -/
@[simp]
theorem sphereMappingConeTopCellMap_unitBallHomeomorph (x : EuclideanSpace ℝ (Fin (k + 1))) :
    sphereMappingConeTopCellMap f ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph x) =
      sphereMappingConeDiskMap f x := by
  rw [sphereMappingConeTopCellMap_apply, Homeomorph.symm_apply_apply]

/-- The closed `(k + 1)`-cell is the image of the closed disk under
`TauCeti.sphereMappingConeDiskMap f`. -/
theorem image_sphereMappingConeTopCellMap_closedBall :
    sphereMappingConeTopCellMap f '' closedBall 0 1 =
      sphereMappingConeDiskMap f '' closedBall 0 1 := by
  have : (EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph.symm '' closedBall 0 1 =
      closedBall 0 1 := by
    ext x
    simp [Homeomorph.image_symm, ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff]
  rw [← this, ← image_comp]
  rfl

/-- The inclusion `a ↦ (a, 0)` of `EuclideanSpace ℝ ι` into the product, with inverse the first
projection on its image. -/
private def inlPartialEquiv :
    PartialEquiv (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) where
  toFun a := (a, 0)
  invFun := Prod.fst
  source := univ
  target := {p | p.2 = 0}
  map_source' _ _ := rfl
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' _ hp := Prod.ext rfl hp.symm

/-- The cells of dimension `m` of `Sⁿ ∪_f Dᵏ⁺¹`: the cells of `Sⁿ`, and one cell if `m = k + 1`. -/
private abbrev MappingConeCell (k m : ℕ) : Type u :=
  (letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m) ⊕
    ULift.{u} (PLift (m = k + 1))

include h in
/-- The characteristic maps of `Sⁿ ∪_f Dᵏ⁺¹`: those of `Sⁿ` followed by `a ↦ (a, 0)`, and
`TauCeti.sphereMappingConeTopCellMap f`. -/
private def mappingConeCellMap : (m : ℕ) → MappingConeCell h k m →
    PartialEquiv (Fin m → ℝ) (EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1)))
  | m, .inl i => (letI := sphereCWComplex h; map m i).trans inlPartialEquiv
  | _, .inr ⟨⟨rfl⟩⟩ => sphereMappingConeTopCellMap f

include hk in
private theorem isEmpty_mappingConeCell {m : ℕ} (hm : k + 2 ≤ m) :
    IsEmpty (MappingConeCell h k m) := by
  have := isEmpty_cell_sphereCWComplex h (m := m) (by lia)
  exact ⟨fun i ↦ by rcases i with i | ⟨⟨⟨hm'⟩⟩⟩; exacts [isEmptyElim i, by lia]⟩

/-- The closed cells of `Sⁿ`, viewed in `Sⁿ ∪_f Dᵏ⁺¹`. -/
private theorem image_mappingConeCellMap_inl {m : ℕ}
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m)
    (s : Set (Fin m → ℝ)) :
    mappingConeCellMap h f m (.inl i) '' s =
      (fun a ↦ (a, (0 : EuclideanSpace ℝ (Fin (k + 1))))) ''
        ((letI := sphereCWComplex h; map m i) '' s) := by
  rw [mappingConeCellMap, PartialEquiv.coe_trans, image_comp]
  rfl

/-- An open cell of `Sⁿ`, viewed in `Sⁿ ∪_f Dᵏ⁺¹`, lies in `Sⁿ × {0}`. -/
private theorem image_mappingConeCellMap_inl_ball_subset {m : ℕ}
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m) :
    mappingConeCellMap h f m (.inl i) '' ball 0 1 ⊆
      (fun a ↦ (a, 0)) '' sphere (0 : EuclideanSpace ℝ ι) 1 := by
  let _ := sphereCWComplex h
  rw [image_mappingConeCellMap_inl]
  exact image_mono (openCell_subset_complex m i)

/-- The open cells of `Sⁿ ∪_f Dᵏ⁺¹` are disjoint. -/
private theorem pairwiseDisjoint_mappingConeCellMap :
    (univ : Set (Σ m, MappingConeCell h k m)).PairwiseDisjoint
      (fun i ↦ mappingConeCellMap h f i.1 i.2 '' ball 0 1) := by
  let _ := sphereCWComplex h
  have hinj : Function.Injective
      (fun a : EuclideanSpace ℝ ι ↦ (a, (0 : EuclideanSpace ℝ (Fin (k + 1))))) :=
    fun _ _ h ↦ congrArg Prod.fst h
  -- The open `(k + 1)`-cell misses `Sⁿ × {0}`, which contains the open cells of `Sⁿ`.
  have htop : Disjoint (sphereMappingConeTopCellMap f '' ball 0 1)
      ((fun a ↦ (a, 0)) '' sphere (0 : EuclideanSpace ℝ ι) 1) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact sphereMappingConeDiskMap_notMem_sphere f
      ((EuclideanSpace.equiv _ ℝ).norm_unitBallHomeomorph_symm_lt_one_iff.2
        (mem_ball_zero_iff.1 hy))
  rintro ⟨m, i | ⟨⟨⟨rfl⟩⟩⟩⟩ - ⟨m', i' | ⟨⟨⟨h'⟩⟩⟩⟩ - hne
  · have hne' : (⟨m, i⟩ : Σ m, cell (sphere (0 : EuclideanSpace ℝ ι) 1) m) ≠ ⟨m', i'⟩ := by
      rintro ⟨⟩
      exact hne rfl
    simp only [Function.onFun, image_mappingConeCellMap_inl]
    exact (disjoint_image_iff hinj).2 (CWComplex.disjoint_openCell_of_ne hne')
  · subst h'
    exact (htop.mono_right (image_mappingConeCellMap_inl_ball_subset h f i)).symm
  · exact htop.mono_right (image_mappingConeCellMap_inl_ball_subset h f i')
  · subst h'
    exact absurd rfl hne

include hk in
/-- The boundary of every cell of `Sⁿ ∪_f Dᵏ⁺¹` lies in the closed cells of lower dimension. -/
private theorem mapsTo_mappingConeCellMap (m : ℕ) (i : MappingConeCell h k m) :
    MapsTo (mappingConeCellMap h f m i) (sphere 0 1)
      (⋃ (l < m) (j : MappingConeCell h k l), mappingConeCellMap h f l j '' closedBall 0 1) := by
  let _ := sphereCWComplex h
  rcases i with i | ⟨⟨⟨rfl⟩⟩⟩
  · -- The boundary of a cell of `Sⁿ` lies in closed cells of `Sⁿ` of lower dimension.
    obtain ⟨I, hI⟩ := CWComplex.mapsTo m i
    intro y hy
    obtain ⟨l, hl, j, -, hj⟩ : ∃ l < m, ∃ j ∈ I l, map m i y ∈ map l j '' closedBall 0 1 := by
      simpa using hI hy
    refine mem_iUnion₂.2 ⟨l, hl, mem_iUnion.2 ⟨.inl j, ?_⟩⟩
    rw [image_mappingConeCellMap_inl]
    exact ⟨_, hj, rfl⟩
  -- The boundary of the `(k + 1)`-cell goes to `Sⁿ × {0}` by `f`, and the cells of `Sⁿ` have
  -- dimension at most `n ≤ k`.
  intro y hy
  set x := (EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph.symm y
  have hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := mem_sphere_zero_iff_norm.2
    ((EuclideanSpace.equiv _ ℝ).norm_unitBallHomeomorph_symm_eq_one_iff.2
      (mem_sphere_zero_iff_norm.1 hy))
  have hfx : (f ⟨x, hx⟩ : EuclideanSpace ℝ ι) ∈ ⋃ (l : ℕ) (j : cell (sphere 0 1) l), closedCell l j
    := by rw [CWComplex.union]; exact (f ⟨x, hx⟩).property
  obtain ⟨l, j, hj⟩ := mem_iUnion₂.1 hfx
  have hl : l < k + 1 := by
    by_contra hl
    exact (isEmpty_cell_sphereCWComplex h (by lia)).elim j
  refine mem_iUnion₂.2 ⟨l, hl, mem_iUnion.2 ⟨.inl j, ?_⟩⟩
  rw [image_mappingConeCellMap_inl]
  refine ⟨_, hj, ?_⟩
  rw [mappingConeCellMap, sphereMappingConeTopCellMap_apply,
    sphereMappingConeDiskMap_coe_sphere f ⟨x, hx⟩]

/-- The closed cells of `Sⁿ ∪_f Dᵏ⁺¹` cover it. -/
private theorem iUnion_mappingConeCellMap :
    ⋃ (m : ℕ) (j : MappingConeCell h k m), mappingConeCellMap h f m j '' closedBall 0 1 =
      sphereMappingCone f := by
  let _ := sphereCWComplex h
  simp_rw [iUnion_sum]
  rw [iUnion_union_distrib, sphereMappingCone]
  congr 1
  · simp_rw [image_mappingConeCellMap_inl, ← image_iUnion]
    exact congrArg _ (CWComplex.union (C := sphere (0 : EuclideanSpace ℝ ι) 1))
  · refine subset_antisymm (iUnion₂_subset fun m j ↦ ?_) ?_
    · rcases j with ⟨⟨⟨rfl⟩⟩⟩
      exact (image_sphereMappingConeTopCellMap_closedBall f).le
    · rw [← image_sphereMappingConeTopCellMap_closedBall f]
      exact subset_iUnion₂_of_subset (k + 1) ⟨⟨rfl⟩⟩ subset_rfl

private theorem finite_mappingConeCell (m : ℕ) : Finite (MappingConeCell h k m) := by
  let _ := sphereCWComplex h
  have := finite_sphereCWComplex h
  have := RelCWComplex.FiniteType.finite_cell (C := sphere (0 : EuclideanSpace ℝ ι) 1) (D := ∅) m
  infer_instance

/-- The CW structure on the mapping cone `Sⁿ ∪_f Dᵏ⁺¹` of `f : Sᵏ → Sⁿ`, for `ι` of cardinality
`n + 1` and `n ≤ k`: the cells of `TauCeti.sphereCWComplex h`, included by `a ↦ (a, 0)`
(`TauCeti.sphereMappingConeSphereCell`), and one `(k + 1)`-cell with characteristic map
`TauCeti.sphereMappingConeTopCellMap f` (`TauCeti.sphereMappingConeTopCell`). -/
@[instance_reducible]
def sphereMappingConeCWComplex : CWComplex (sphereMappingCone f) :=
  CWComplex.mkFinite _ (MappingConeCell h k) (mappingConeCellMap h f)
    (Filter.eventually_atTop.2 ⟨k + 2, fun _ ↦ isEmpty_mappingConeCell h hk⟩)
    (finite_mappingConeCell h)
    (by
      let _ := sphereCWComplex h
      rintro m (i | ⟨⟨⟨rfl⟩⟩⟩)
      · rw [mappingConeCellMap, PartialEquiv.trans_source, source_eq]
        exact inter_eq_left.2 fun _ _ ↦ mem_univ _
      · rfl)
    (by
      let _ := sphereCWComplex h
      rintro m (i | ⟨⟨⟨rfl⟩⟩⟩)
      · rw [mappingConeCellMap, PartialEquiv.coe_trans]
        exact (continuous_id.prodMk continuous_const).comp_continuousOn (continuousOn m i)
      · exact (continuous_sphereMappingConeDiskMap f).comp_continuousOn
          (Homeomorph.continuous _).continuousOn)
    (by
      let _ := sphereCWComplex h
      rintro m (i | ⟨⟨⟨rfl⟩⟩⟩)
      · rw [mappingConeCellMap, PartialEquiv.coe_trans_symm, PartialEquiv.trans_target]
        exact (continuousOn_symm m i).comp continuous_fst.continuousOn fun _ hp ↦ hp.2
      · -- On the open cell the norm of the first coordinate is less than `1`.
        have hne : ∀ p ∈ (sphereMappingConeTopCellMap f).target, 1 - ‖p.1‖ ≠ 0 := by
          rintro _ ⟨x, hx, rfl⟩
          rw [norm_sphereMappingConeDiskMap_fst]
          exact sub_ne_zero.2 (mem_ball_zero_iff.1 hx).ne'
        exact (Homeomorph.continuous _).comp_continuousOn
          (((continuous_const.sub (continuous_norm.comp continuous_fst)).continuousOn.inv₀
            hne).smul continuous_snd.continuousOn))
    (pairwiseDisjoint_mappingConeCellMap h f) (mapsTo_mappingConeCellMap h hk f)
    (iUnion_mappingConeCellMap h f)

/-- The CW structure on `Sⁿ ∪_f Dᵏ⁺¹` is finite. -/
theorem finite_sphereMappingConeCWComplex :
    letI := sphereMappingConeCWComplex h hk f
    RelCWComplex.Finite (sphereMappingCone f) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- The CW structure on `Sⁿ ∪_f Dᵏ⁺¹` has one cell in each of the dimensions `0`, `n` and `k + 1`
(two `0`-cells when `n = 0`). -/
theorem nat_card_cell_sphereMappingConeCWComplex (m : ℕ) :
    letI := sphereMappingConeCWComplex h hk f
    Nat.card (cell (sphereMappingCone f) m) =
      (if m = 0 then 1 else 0) + (if m = n then 1 else 0) + if m = k + 1 then 1 else 0 := by
  let _ := sphereCWComplex h
  have := finite_sphereCWComplex h
  have := RelCWComplex.FiniteType.finite_cell (C := sphere (0 : EuclideanSpace ℝ ι) 1) (D := ∅) m
  -- `CWComplex.mkFinite` takes the supplied family as its `cell` field, so the cells of dimension
  -- `m` are `MappingConeCell h k m` by definition.
  change Nat.card (MappingConeCell h k m) = _
  rw [Nat.card_sum, nat_card_cell_sphereCWComplex h m, Nat.card_ulift]
  rcases eq_or_ne m (k + 1) with rfl | hm
  · simp
  · simp [hm]

/-- The `(k + 1)`-cell of `Sⁿ ∪_f Dᵏ⁺¹`. -/
def sphereMappingConeTopCell :
    letI := sphereMappingConeCWComplex h hk f
    cell (sphereMappingCone f) (k + 1) :=
  Sum.inr ⟨⟨rfl⟩⟩

/-- The characteristic map of the `(k + 1)`-cell of `Sⁿ ∪_f Dᵏ⁺¹` is
`TauCeti.sphereMappingConeTopCellMap f`. -/
@[simp]
theorem map_sphereMappingConeTopCell :
    letI := sphereMappingConeCWComplex h hk f
    map (k + 1) (sphereMappingConeTopCell h hk f) = sphereMappingConeTopCellMap f :=
  -- `CWComplex.mkFinite` takes the supplied characteristic maps as its `map` field.
  (rfl)

/-- On the boundary sphere, read through the radial homeomorphism, the characteristic map of the
`(k + 1)`-cell of `Sⁿ ∪_f Dᵏ⁺¹` is `x ↦ (f x, 0)`: the cell is attached along `f`. -/
theorem map_sphereMappingConeTopCell_unitBallHomeomorph_coe_sphere
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    letI := sphereMappingConeCWComplex h hk f
    map (k + 1) (sphereMappingConeTopCell h hk f)
        ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph x) =
      ((f x : EuclideanSpace ℝ ι), 0) := by
  rw [map_sphereMappingConeTopCell, sphereMappingConeTopCellMap_unitBallHomeomorph,
    sphereMappingConeDiskMap_coe_sphere]

/-- The cells of `Sⁿ ∪_f Dᵏ⁺¹` of dimension less than `k + 1` make up `Sⁿ × {0}`. -/
theorem coe_skeletonLT_sphereMappingCone :
    letI := sphereMappingConeCWComplex h hk f
    (skeletonLT (sphereMappingCone f) ((k + 1 : ℕ) : ℕ∞) : Set _) =
      (fun a ↦ (a, (0 : EuclideanSpace ℝ (Fin (k + 1))))) '' sphere (0 : EuclideanSpace ℝ ι) 1 := by
  let _ := sphereCWComplex h
  let _ := sphereMappingConeCWComplex h hk f
  rw [coe_skeletonLT, empty_union]
  refine subset_antisymm (iUnion₂_subset fun m hm ↦ iUnion_subset fun j ↦ ?_) ?_
  · -- `CWComplex.mkFinite` takes the supplied characteristic maps as its `map` field, so the
    -- closed cells of dimension `m` are those of `Sⁿ` and, if `m = k + 1`, the top cell.
    rcases j with i | ⟨⟨⟨rfl⟩⟩⟩
    · change mappingConeCellMap h f m (.inl i) '' closedBall 0 1 ⊆ _
      rw [image_mappingConeCellMap_inl]
      exact image_mono (closedCell_subset_complex m i)
    · exact absurd hm (lt_irrefl _)
  · -- Every point of `Sⁿ` lies in a closed cell of `Sⁿ`, of dimension at most `n ≤ k`.
    rintro _ ⟨a, ha, rfl⟩
    rw [← CWComplex.union (C := sphere (0 : EuclideanSpace ℝ ι) 1)] at ha
    obtain ⟨l, j, hj⟩ := mem_iUnion₂.1 ha
    have hl : l < k + 1 := by
      by_contra hl
      exact (isEmpty_cell_sphereCWComplex h (by lia)).elim j
    refine mem_iUnion₂.2 ⟨l, by exact_mod_cast hl, mem_iUnion.2 ⟨.inl j, ?_⟩⟩
    change _ ∈ mappingConeCellMap h f l (.inl j) '' closedBall 0 1
    rw [image_mappingConeCellMap_inl]
    exact ⟨_, hj, rfl⟩

/-- A point lies in the `k`-skeleton of `Sⁿ ∪_f Dᵏ⁺¹` if and only if it lies in `Sⁿ × {0}`. -/
private theorem mem_skeletonLT_sphereMappingCone_iff
    {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))} :
    letI := sphereMappingConeCWComplex h hk f
    p ∈ (skeletonLT (sphereMappingCone f) ((k + 1 : ℕ) : ℕ∞) :
      Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1)))) ↔
      p.1 ∈ sphere (0 : EuclideanSpace ℝ ι) 1 ∧ p.2 = 0 := by
  rw [coe_skeletonLT_sphereMappingCone]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · exact fun hp ↦ ⟨p.1, hp.1, Prod.ext rfl hp.2.symm⟩

/-- The `k`-skeleton of `Sⁿ ∪_f Dᵏ⁺¹`, the union of its cells of dimension less than `k + 1`, is
`Sⁿ`, included by `a ↦ (a, 0)` (`TauCeti.coe_skeletonLT_sphereMappingCone`). -/
def sphereMappingConeSkeletonHomeomorph :
    letI := sphereMappingConeCWComplex h hk f
    sphere (0 : EuclideanSpace ℝ ι) 1 ≃ₜ skeletonLT (sphereMappingCone f) ((k + 1 : ℕ) : ℕ∞) where
  toFun a := ⟨((a : EuclideanSpace ℝ ι), 0),
    (mem_skeletonLT_sphereMappingCone_iff h hk f).2 ⟨a.property, rfl⟩⟩
  invFun p := ⟨(p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))).1,
    ((mem_skeletonLT_sphereMappingCone_iff h hk f).1 p.property).1⟩
  left_inv _ := rfl
  right_inv p :=
    Subtype.ext (Prod.ext rfl ((mem_skeletonLT_sphereMappingCone_iff h hk f).1 p.property).2.symm)
  continuous_toFun := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_sphereMappingConeSkeletonHomeomorph_apply (a : sphere (0 : EuclideanSpace ℝ ι) 1) :
    (sphereMappingConeSkeletonHomeomorph h hk f a :
        EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) =
      ((a : EuclideanSpace ℝ ι), 0) :=
  (rfl)

@[simp]
theorem coe_sphereMappingConeSkeletonHomeomorph_symm_apply
    (p : letI := sphereMappingConeCWComplex h hk f
      skeletonLT (sphereMappingCone f) ((k + 1 : ℕ) : ℕ∞)) :
    ((sphereMappingConeSkeletonHomeomorph h hk f).symm p : EuclideanSpace ℝ ι) =
      (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))).1 :=
  (rfl)

/-- `Sⁿ ∪_f Dᵏ⁺¹` has a single cell of dimension `k + 1`. -/
theorem eq_sphereMappingConeTopCell
    (j : letI := sphereMappingConeCWComplex h hk f; cell (sphereMappingCone f) (k + 1)) :
    j = sphereMappingConeTopCell h hk f := by
  -- `CWComplex.mkFinite` takes the supplied family as its `cell` field, so `j` is a cell of `Sⁿ` of
  -- dimension `k + 1`, of which there are none, or the `(k + 1)`-cell.
  rcases j with i | ⟨⟨⟨_⟩⟩⟩
  · exact (isEmpty_cell_sphereCWComplex h (by lia)).elim i
  · rfl

/-- A cell of `Sⁿ`, as a cell of `Sⁿ ∪_f Dᵏ⁺¹`. -/
def sphereMappingConeSphereCell {m : ℕ}
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m) :
    letI := sphereMappingConeCWComplex h hk f
    cell (sphereMappingCone f) m :=
  Sum.inl i

/-- Distinct cells of `Sⁿ` are distinct cells of `Sⁿ ∪_f Dᵏ⁺¹`. -/
theorem sphereMappingConeSphereCell_injective {m : ℕ} :
    Function.Injective (sphereMappingConeSphereCell h hk f (m := m)) :=
  Sum.inl_injective

/-- Every cell of `Sⁿ ∪_f Dᵏ⁺¹` of dimension other than `k + 1` is a cell of `Sⁿ`. In dimension
`k + 1` the only cell is the top cell (`TauCeti.eq_sphereMappingConeTopCell`). -/
theorem exists_sphereMappingConeSphereCell_eq {m : ℕ} (hm : m ≠ k + 1)
    (j : letI := sphereMappingConeCWComplex h hk f; cell (sphereMappingCone f) m) :
    ∃ i, sphereMappingConeSphereCell h hk f i = j := by
  -- `CWComplex.mkFinite` takes the supplied family as its `cell` field, so `j` is a cell of `Sⁿ` or
  -- the `(k + 1)`-cell.
  rcases j with i | ⟨⟨⟨hm'⟩⟩⟩
  · exact ⟨i, rfl⟩
  · exact absurd hm' hm

/-- The CW structure on `Sⁿ ∪_f Dᵏ⁺¹` has no cells outside the dimensions `0`, `n` and `k + 1`. -/
theorem isEmpty_cell_sphereMappingConeCWComplex {m : ℕ} (h0 : m ≠ 0) (hn : m ≠ n)
    (hk1 : m ≠ k + 1) :
    letI := sphereMappingConeCWComplex h hk f
    IsEmpty (cell (sphereMappingCone f) m) := by
  let _ := sphereMappingConeCWComplex h hk f
  have := finite_sphereMappingConeCWComplex h hk f
  have : Finite (cell (sphereMappingCone f) m) := RelCWComplex.FiniteType.finite_cell m
  rw [← Finite.card_eq_zero_iff, nat_card_cell_sphereMappingConeCWComplex h hk f m]
  simp [h0, hn, hk1]

/-- For `n ≠ 0`, `Sⁿ ∪_f Dᵏ⁺¹` has a unique `0`-cell, the pole of `Sⁿ`. -/
@[instance_reducible]
def uniqueCellZeroSphereMappingConeCWComplex (hn : n ≠ 0) :
    letI := sphereMappingConeCWComplex h hk f
    Unique (cell (sphereMappingCone f) 0) :=
  letI := sphereCWComplex h
  letI := uniqueCellZeroSphereCWComplex h hn
  { default := sphereMappingConeSphereCell h hk f default
    uniq j := by
      obtain ⟨i, rfl⟩ := exists_sphereMappingConeSphereCell_eq h hk f (by omega) j
      rw [Subsingleton.elim i default] }

/-- For `n ≠ 0`, `Sⁿ ∪_f Dᵏ⁺¹` has a unique `n`-cell, the `n`-cell of `Sⁿ`. -/
@[instance_reducible]
def uniqueCellSphereMappingConeCWComplex (hn : n ≠ 0) :
    letI := sphereMappingConeCWComplex h hk f
    Unique (cell (sphereMappingCone f) n) :=
  letI := sphereCWComplex h
  letI := uniqueCellSphereCWComplex h hn
  { default := sphereMappingConeSphereCell h hk f default
    uniq j := by
      obtain ⟨i, rfl⟩ := exists_sphereMappingConeSphereCell_eq h hk f (by omega) j
      rw [Subsingleton.elim i default] }

/-- `Sⁿ ∪_f Dᵏ⁺¹` has a unique `(k + 1)`-cell, `TauCeti.sphereMappingConeTopCell`. -/
@[instance_reducible]
def uniqueTopCellSphereMappingConeCWComplex :
    letI := sphereMappingConeCWComplex h hk f
    Unique (cell (sphereMappingCone f) (k + 1)) :=
  letI := sphereMappingConeCWComplex h hk f
  { default := sphereMappingConeTopCell h hk f
    uniq := eq_sphereMappingConeTopCell h hk f }

/-- The characteristic map of a cell of `Sⁿ`, viewed in `Sⁿ ∪_f Dᵏ⁺¹`, is that of `Sⁿ` followed by
`a ↦ (a, 0)`. -/
@[simp]
theorem map_sphereMappingConeSphereCell_apply {m : ℕ}
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m)
    (y : Fin m → ℝ) :
    letI := sphereCWComplex h
    letI := sphereMappingConeCWComplex h hk f
    map m (sphereMappingConeSphereCell h hk f i) y = (map m i y, 0) :=
  -- `CWComplex.mkFinite` takes the supplied characteristic maps as its `map` field.
  (rfl)

end TauCeti
