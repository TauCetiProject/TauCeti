/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Basic
public import TauCeti.Topology.Homotopy.Cube.Concatenation

/-!
# Sweeping a square between two paths along its boundary

The square `I²` has two paths along its boundary from the corner `(0, 0)` to the corner `(1, 1)`:
one runs along the side `t = 0` and then the side `s = 1`, the other along the side `s = 0` and
then the side `t = 1`. Joining them by straight segments gives the *sweep*
`TauCeti.squareSweep : I² → I²`, whose value at `(s, t)` is the point of parameter `s` on the
segment between the points at time `t` of the two paths.

The sweep collapses the sides `t = 0` and `t = 1` to corners and wraps each of the sides `s = 0`
and `s = 1` around two sides. Precomposing a map out of the square with it therefore trades the
restrictions to the four sides for two concatenations of them.

As a self-map of the pair `(I², ∂I²)` the sweep is homotopic both to the transposition
`(s, t) ↦ (t, s)` and to the reflection `(s, t) ↦ (1 - s, t)`: the ends of the two paths can be
moved apart along opposite sides of the square until all segments joining the paths are parallel
to a side. So the transposition of two coordinates of a cube and the reflection in one of them have
the same effect on maps out of the cube, up to homotopy through maps of pairs. For maps that are
constant on the boundary this is the familiar fact that both act on homotopy groups by a sign; here
the boundary is only required to stay in a subspace, as for the maps of pairs that represent
relative homotopy classes.

## Main definitions and results

* `TauCeti.cubeOnSquare i j S`: the self-map of the cube `I^N` that applies a self-map `S` of the
  square to the coordinates `i` and `j`.
* `TauCeti.squareSweep`: the sweep of the square, with its values on the four sides. It maps the
  square, and its boundary, onto itself.
* `TauCeti.squareSweep_homotopicWith_prodSwap`,
  `TauCeti.squareSweep_homotopicWith_prodMap_symm`: the sweep is homotopic to the transposition
  and to the reflection through self-maps of `(I², ∂I²)`.
* `TauCeti.homotopicWith_comp_cubeOnSquare`: such homotopies of the square induce homotopies
  through maps of pairs of maps out of the cube.
* `TauCeti.homotopicWith_comp_prodMap_symm_cubeSymmAt`: for maps of pairs out of `I × I^N`,
  reflecting the coordinate in `I` is homotopic to reversing a coordinate of `I^N`.
-/

public section

noncomputable section

open Set
open scoped unitInterval Topology

namespace TauCeti

/-! ### Self-maps of a square of coordinates of the cube -/

section OnSquare

variable {N : Type*} [DecidableEq N] {i j k : N}

/-- The self-map of the cube `I^N` that applies a self-map `S` of the square to the coordinates `i`
and `j`, and leaves the other coordinates unchanged. -/
def cubeOnSquare (i j : N) (S : C(I × I, I × I)) : C(I^N, I^N) where
  toFun z := Function.update (Function.update z i (S (z i, z j)).1) j (S (z i, z j)).2

theorem cubeOnSquare_apply (i j : N) (S : C(I × I, I × I)) (z : I^N) :
    cubeOnSquare i j S z =
      Function.update (Function.update z i (S (z i, z j)).1) j (S (z i, z j)).2 :=
  (rfl)

@[simp]
theorem cubeOnSquare_apply_left (hij : i ≠ j) (S : C(I × I, I × I)) (z : I^N) :
    cubeOnSquare i j S z i = (S (z i, z j)).1 := by
  simp [cubeOnSquare_apply, hij]

@[simp]
theorem cubeOnSquare_apply_right (S : C(I × I, I × I)) (z : I^N) :
    cubeOnSquare i j S z j = (S (z i, z j)).2 := by
  simp [cubeOnSquare_apply]

@[simp]
theorem cubeOnSquare_apply_of_ne (hi : k ≠ i) (hj : k ≠ j) (S : C(I × I, I × I)) (z : I^N) :
    cubeOnSquare i j S z k = z k := by
  simp [cubeOnSquare_apply, hi, hj]

/-- If `S` preserves the boundary of the square, then applying it to two coordinates preserves the
boundary of the cube. -/
theorem mapsTo_cubeOnSquare (hij : i ≠ j) {S : C(I × I, I × I)}
    (hS : MapsTo S squareBoundary squareBoundary) :
    MapsTo (cubeOnSquare i j S) (Cube.boundary N) (Cube.boundary N) := by
  rintro z ⟨k, hk⟩
  by_cases h : k = i ∨ k = j
  · have := hS (x := (z i, z j)) (by
      rcases h with rfl | rfl <;> simp only [mem_squareBoundary_iff] <;> tauto)
    rw [mem_squareBoundary_iff, ← or_assoc] at this
    rw [← cubeOnSquare_apply_left hij, ← cubeOnSquare_apply_right] at this
    exact this.elim (fun h ↦ ⟨i, h⟩) fun h ↦ ⟨j, h⟩
  · rw [not_or] at h
    exact ⟨k, by rwa [cubeOnSquare_apply_of_ne h.1 h.2]⟩

/-- If `S` maps the square onto itself and its boundary onto the boundary, then applying it to two
coordinates maps the boundary of the cube onto itself. -/
theorem surjOn_cubeOnSquare (hij : i ≠ j) {S : C(I × I, I × I)} (hS : Function.Surjective S)
    (hS' : SurjOn S squareBoundary squareBoundary) :
    SurjOn (cubeOnSquare i j S) (Cube.boundary N) (Cube.boundary N) := by
  have key (z : I^N) (p : I × I) (hp : S p = (z i, z j)) :
      cubeOnSquare i j S (Function.update (Function.update z i p.1) j p.2) = z := by
    have hi : Function.update (Function.update z i p.1) j p.2 i = p.1 := by simp [hij]
    rw [cubeOnSquare_apply, hi, Function.update_self, hp, Function.update_comm hij.symm]
    simp
  rintro z ⟨k, hk⟩
  by_cases h : k = i ∨ k = j
  · obtain ⟨p, hp, hpz⟩ := hS' (a := (z i, z j)) (by
      rcases h with rfl | rfl <;> simp only [mem_squareBoundary_iff] <;> tauto)
    rw [mem_squareBoundary_iff, ← or_assoc] at hp
    exact ⟨_, hp.elim (fun h ↦ ⟨i, by simpa [hij] using h⟩) fun h ↦ ⟨j, by simpa using h⟩,
      key z p hpz⟩
  · rw [not_or] at h
    obtain ⟨p, hp⟩ := hS (z i, z j)
    exact ⟨_, ⟨k, by simpa [h.1, h.2] using hk⟩, key z p hp⟩

/-- Homotopic self-maps of the pair `(I², ∂I²)`, applied to two coordinates of the cube, have
homotopic composites, through maps of pairs, with every map of pairs `(I^N, ∂I^N) → (Y, B)`. -/
theorem homotopicWith_comp_cubeOnSquare {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    {g : C(I^N, Y)} (hg : MapsTo g (Cube.boundary N) B) (hij : i ≠ j) {S T : C(I × I, I × I)}
    (h : S.HomotopicWith T fun f ↦ MapsTo f squareBoundary squareBoundary) :
    (g.comp (cubeOnSquare i j S)).HomotopicWith (g.comp (cubeOnSquare i j T))
      fun f ↦ MapsTo f (Cube.boundary N) B := by
  obtain ⟨F⟩ := h
  refine ⟨{ toFun := fun q ↦ g (Function.update
              (Function.update q.2 i (F (q.1, (q.2 i, q.2 j))).1) j (F (q.1, (q.2 i, q.2 j))).2)
            continuous_toFun := by fun_prop
            map_zero_left := fun z ↦ by simp [cubeOnSquare_apply]
            map_one_left := fun z ↦ by simp [cubeOnSquare_apply]
            prop' := fun t ↦ ?_ }⟩
  exact hg.comp (mapsTo_cubeOnSquare hij (F.prop t))

/-- Applying the transposition of the square to two coordinates of the cube transposes them. -/
theorem cubeOnSquare_prodSwap_apply (i j : N) (z : I^N) :
    cubeOnSquare i j .prodSwap z = z ∘ Equiv.swap i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp [cubeOnSquare_apply]
  funext k
  rcases eq_or_ne k j with rfl | hkj
  · simp
  rcases eq_or_ne k i with rfl | hki
  · simp [cubeOnSquare_apply_left hij]
  · simp [cubeOnSquare_apply_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

end OnSquare

/-! ### The sweep of the square -/

/-- The point of parameter `s` on the segment joining two points of the boundary of the square:
the one at arc length `p.1` from `(0, 0)` along the sides `t = 0` and `s = 1`, and the one at arc
length `p.2` from `(0, 0)` along the sides `s = 0` and `t = 1`. Arc lengths are clamped to
`[0, 2]`. -/
private def boundarySegment (p : ℝ × ℝ) (s : I) : I × I :=
  (Icc.convexComb (projIcc 0 1 zero_le_one p.1) (projIcc 0 1 zero_le_one (p.2 - 1)) s,
    Icc.convexComb (projIcc 0 1 zero_le_one (p.1 - 1)) (projIcc 0 1 zero_le_one p.2) s)

private lemma continuous_boundarySegment :
    Continuous fun q : (ℝ × ℝ) × I ↦ boundarySegment q.1 q.2 := by
  unfold boundarySegment
  exact (Icc.continuous_convexComb_prod.comp (f := fun q : (ℝ × ℝ) × I ↦
    (projIcc (0 : ℝ) 1 zero_le_one q.1.1, projIcc (0 : ℝ) 1 zero_le_one (q.1.2 - 1), q.2))
      (by fun_prop)).prodMk
    (Icc.continuous_convexComb_prod.comp (f := fun q : (ℝ × ℝ) × I ↦
      (projIcc (0 : ℝ) 1 zero_le_one (q.1.1 - 1), projIcc (0 : ℝ) 1 zero_le_one q.1.2, q.2))
        (by fun_prop))

/-- The ends of the segments lie on the boundary of the square. -/
private lemma boundarySegment_mem_of_ends (p : ℝ × ℝ) {s : I} (hs : s = 0 ∨ s = 1) :
    boundarySegment p s ∈ squareBoundary := by
  have h (r : ℝ) :
      projIcc (0 : ℝ) 1 zero_le_one r = 1 ∨ projIcc (0 : ℝ) 1 zero_le_one (r - 1) = 0 :=
    (le_total 1 r).imp (projIcc_of_right_le _) fun hr ↦ projIcc_of_le_left _ (by linarith)
  rw [mem_squareBoundary_iff]
  rcases hs with rfl | rfl <;> simp only [boundarySegment, Icc.convexComb_zero, Icc.convexComb_one]
  · have := h p.1
    tauto
  · have := h p.2
    tauto

/-- The segments joining two points of one side of the square lie on that side. The four cases are
the sides `s = 0`, `t = 0`, `t = 1` and `s = 1`. -/
private lemma boundarySegment_mem_of_side {p : ℝ × ℝ}
    (hp : p.1 = 0 ∧ p.2 ≤ 1 ∨ p.1 ≤ 1 ∧ p.2 = 0 ∨ p.1 = 2 ∧ 1 ≤ p.2 ∨ 1 ≤ p.1 ∧ p.2 = 2) (s : I) :
    boundarySegment p s ∈ squareBoundary := by
  have h₀ {r : ℝ} (hr : r ≤ 0) : projIcc (0 : ℝ) 1 zero_le_one r = 0 := projIcc_of_le_left _ hr
  have h₁ {r : ℝ} (hr : 1 ≤ r) : projIcc (0 : ℝ) 1 zero_le_one r = 1 := projIcc_of_right_le _ hr
  rw [mem_squareBoundary_iff]
  rcases hp with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl (by simp only [boundarySegment]; rw [h₀ h.le, h₀ (by linarith), Icc.convexComb_eq])
  · exact .inr (.inr (.inl (by
      simp only [boundarySegment]; rw [h₀ h'.le, h₀ (by linarith), Icc.convexComb_eq])))
  · exact .inr (.inr (.inr (by
      simp only [boundarySegment]; rw [h₁ h', h₁ (by linarith), Icc.convexComb_eq])))
  · exact .inr (.inl (by
      simp only [boundarySegment]; rw [h₁ h, h₁ (by linarith), Icc.convexComb_eq]))

/-- **The sweep of the square**: for each `t`, the segment `s ↦ squareSweep (s, t)` joins the
points at time `t` of the two paths along the boundary of the square from `(0, 0)` to `(1, 1)`, the
first along the sides `t = 0` and `s = 1`, the second along the sides `s = 0` and `t = 1`. -/
def squareSweep : C(I × I, I × I) where
  toFun x := boundarySegment (2 * x.2, 2 * x.2) x.1
  continuous_toFun := continuous_boundarySegment.comp
    (f := fun x : I × I ↦ ((2 * (x.2 : ℝ), 2 * (x.2 : ℝ)), x.1)) (by fun_prop)

private lemma squareSweep_eq_boundarySegment (s t : I) :
    squareSweep (s, t) = boundarySegment (2 * t, 2 * t) s :=
  rfl

/-- The value of the sweep at `(s, t)` is the point of parameter `s` on the segment from the point
at time `t` of the path along the sides `t = 0` and `s = 1` to the point at time `t` of the path
along the sides `s = 0` and `t = 1`. -/
theorem squareSweep_apply (s t : I) :
    squareSweep (s, t) =
      (Icc.convexComb (projIcc 0 1 zero_le_one (2 * (t : ℝ)))
          (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) s,
        Icc.convexComb (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))
          (projIcc 0 1 zero_le_one (2 * (t : ℝ))) s) :=
  (rfl)

/-- The sweep collapses the side `t = 0` to the corner `(0, 0)`. -/
@[simp]
theorem squareSweep_apply_zero_right (s : I) : squareSweep (s, 0) = (0, 0) := by
  simp [squareSweep_apply, projIcc_of_le_left]

/-- The sweep collapses the side `t = 1` to the corner `(1, 1)`. -/
@[simp]
theorem squareSweep_apply_one_right (s : I) : squareSweep (s, 1) = (1, 1) := by
  norm_num [squareSweep_apply, projIcc_of_right_le]

/-- On the first half of the side `s = 0`, the sweep runs along the side `t = 0`. -/
theorem squareSweep_apply_zero_left_of_half {t y : I} (h : (t : ℝ) = y / 2) :
    squareSweep (0, t) = (y, 0) := by
  have ht : 2 * (t : ℝ) = y := by linarith
  simp [squareSweep_apply, ht, projIcc_of_le_left, unitInterval.le_one]

/-- On the second half of the side `s = 0`, the sweep runs along the side `s = 1`. -/
theorem squareSweep_apply_zero_left_of_half_add {t y : I} (h : (t : ℝ) = (y + 1) / 2) :
    squareSweep (0, t) = (1, y) := by
  have ht : 2 * (t : ℝ) = y + 1 := by linarith
  simp [squareSweep_apply, ht, projIcc_of_right_le, unitInterval.nonneg]

/-- On the first half of the side `s = 1`, the sweep runs along the side `s = 0`. -/
theorem squareSweep_apply_one_left_of_half {t y : I} (h : (t : ℝ) = y / 2) :
    squareSweep (1, t) = (0, y) := by
  have ht : 2 * (t : ℝ) = y := by linarith
  simp [squareSweep_apply, ht, projIcc_of_le_left, unitInterval.le_one]

/-- On the second half of the side `s = 1`, the sweep runs along the side `t = 1`. -/
theorem squareSweep_apply_one_left_of_half_add {t y : I} (h : (t : ℝ) = (y + 1) / 2) :
    squareSweep (1, t) = (y, 1) := by
  have ht : 2 * (t : ℝ) = y + 1 := by linarith
  simp [squareSweep_apply, ht, projIcc_of_right_le, unitInterval.nonneg]

/-- The sweep maps the square onto itself: the segments sweep out the lines of slope `-1`. -/
theorem surjective_squareSweep : Function.Surjective squareSweep := by
  rintro ⟨x, y⟩
  have hx := x.property
  have hy := y.property
  have hp {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : ((projIcc 0 1 zero_le_one r : I) : ℝ) = r := by
    rw [projIcc_of_mem _ hr]
  let t : I := ⟨((x : ℝ) + y) / 2, by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have ht : 2 * (t : ℝ) = x + y := by simp only [t]; ring
  rcases le_total ((x : ℝ) + y) 1 with h | h
  · rcases (add_nonneg hx.1 hy.1).eq_or_lt with h' | h'
    · exact ⟨(0, 0), by ext <;> simp <;> linarith [hx.1, hy.1]⟩
    · refine ⟨(⟨y / (x + y), by have := hy.1; positivity, (div_le_one h').2 (by linarith [hx.1])⟩,
        t), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩ <;>
      · simp only [squareSweep_apply, ht, Icc.coe_convexComb,
          hp ⟨h'.le, h⟩, projIcc_of_le_left _ (sub_nonpos.2 h)]
        field_simp
        ring
  · rcases (show (x : ℝ) + y ≤ 2 by linarith [hx.2, hy.2]).eq_or_lt with h' | h'
    · exact ⟨(0, 1), by ext <;> simp <;> linarith [hx.2, hy.2]⟩
    · have hD : 0 < 2 - ((x : ℝ) + y) := by linarith
      refine ⟨(⟨(1 - x) / (2 - (x + y)), div_nonneg (by linarith [hx.2]) hD.le,
        (div_le_one hD).2 (by linarith [hy.2])⟩, t), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩ <;>
      · simp only [squareSweep_apply, ht, Icc.coe_convexComb,
          hp ⟨sub_nonneg.2 h, by linarith⟩, projIcc_of_right_le _ h]
        field_simp
        ring

/-- The sweep maps the boundary of the square onto itself. -/
theorem surjOn_squareSweep : SurjOn squareSweep squareBoundary squareBoundary := by
  rintro ⟨x, y⟩ hxy
  rw [mem_squareBoundary_iff] at hxy
  let u (z : I) : I := ⟨z / 2, by linarith [z.property.1], by linarith [z.property.2]⟩
  let v (z : I) : I := ⟨(z + 1) / 2, by linarith [z.property.1], by linarith [z.property.2]⟩
  rcases hxy with h | h | h | h <;> obtain rfl := h
  · exact ⟨(1, u y), by simp [mem_squareBoundary_iff], squareSweep_apply_one_left_of_half rfl⟩
  · exact ⟨(0, v y), by simp [mem_squareBoundary_iff], squareSweep_apply_zero_left_of_half_add rfl⟩
  · exact ⟨(0, u x), by simp [mem_squareBoundary_iff], squareSweep_apply_zero_left_of_half rfl⟩
  · exact ⟨(1, v x), by simp [mem_squareBoundary_iff], squareSweep_apply_one_left_of_half_add rfl⟩

/-- The homotopy moving the ends of the segments of the sweep linearly in arc length: if the
segments at `t = 0` and at `t = 1` stay on sides of the square, it is a homotopy through self-maps
of the pair `(I², ∂I²)`. -/
private theorem squareSweep_homotopicWith_of_segments {S : C(I × I, I × I)} (p : I → ℝ × ℝ)
    (hp : Continuous p) (hS : ∀ s t, S (s, t) = boundarySegment (p t) s)
    (h₀ : p 0 = (0, 1) ∨ p 0 = (1, 0)) (h₁ : p 1 = (1, 2) ∨ p 1 = (2, 1)) :
    squareSweep.HomotopicWith S fun f ↦ MapsTo f squareBoundary squareBoundary := by
  refine ⟨{ toFun := fun q ↦ boundarySegment
              ((1 - (q.1 : ℝ)) • (2 * (q.2.2 : ℝ), 2 * (q.2.2 : ℝ)) + (q.1 : ℝ) • p q.2.2) q.2.1
            continuous_toFun := continuous_boundarySegment.comp (f := fun q : I × (I × I) ↦
              ((1 - (q.1 : ℝ)) • (2 * (q.2.2 : ℝ), 2 * (q.2.2 : ℝ)) + (q.1 : ℝ) • p q.2.2,
                q.2.1)) (by fun_prop)
            map_zero_left := fun x ↦ by simp [← squareSweep_eq_boundarySegment]
            map_one_left := fun x ↦ by simp [← hS]
            prop' := fun u x hx ↦ ?_ }⟩
  have hu := u.property.2
  rw [mem_squareBoundary_iff, ← or_assoc] at hx
  rcases hx with hs | ht | ht
  · exact boundarySegment_mem_of_ends _ hs
  · refine boundarySegment_mem_of_side ?_ _
    rcases h₀ with h | h <;> simp [ht, h, hu]
  · refine boundarySegment_mem_of_side ?_ _
    simp only [ht, Icc.coe_one, mul_one]
    rcases h₁ with h | h <;> simp only [h, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    · exact .inr (.inr (.inr ⟨by linarith, by ring⟩))
    · exact .inr (.inr (.inl ⟨by ring, by linarith⟩))

/-- **The sweep is homotopic to the transposition** `(s, t) ↦ (t, s)` through self-maps of the pair
`(I², ∂I²)`. -/
theorem squareSweep_homotopicWith_prodSwap :
    squareSweep.HomotopicWith .prodSwap fun f ↦ MapsTo f squareBoundary squareBoundary :=
  squareSweep_homotopicWith_of_segments (fun t ↦ (t, 1 + t)) (by fun_prop)
    (fun s t ↦ by simp [boundarySegment, projIcc_of_le_left, projIcc_of_right_le,
      unitInterval.le_one, unitInterval.nonneg])
    (.inl (by simp)) (.inl (by norm_num))

/-- The sweep preserves the boundary of the square. -/
theorem mapsTo_squareSweep : MapsTo squareSweep squareBoundary squareBoundary := by
  obtain ⟨F⟩ := squareSweep_homotopicWith_prodSwap
  simpa using F.prop 0

/-- Applying the reflection `(s, t) ↦ (1 - s, t)` of the square to two coordinates of the cube
reflects the first of them. -/
@[simp]
theorem cubeOnSquare_prodMap_symm {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    cubeOnSquare i j (.prodMap ⟨σ, unitInterval.continuous_symm⟩ (.id I)) =
      SingularCube.reflectMap i := by
  ext z k
  rcases eq_or_ne k j with rfl | hkj
  · simp [SingularCube.reflectMap_apply, hij.symm]
  rcases eq_or_ne k i with rfl | hki
  · simp [cubeOnSquare_apply_left hij, SingularCube.reflectMap_apply]
  · simp [cubeOnSquare_apply_of_ne hki hkj, SingularCube.reflectMap_apply, hki]

/-- **The sweep is homotopic to the reflection** `(s, t) ↦ (1 - s, t)` through self-maps of the pair
`(I², ∂I²)`. -/
theorem squareSweep_homotopicWith_prodMap_symm :
    squareSweep.HomotopicWith (.prodMap ⟨σ, unitInterval.continuous_symm⟩ (.id I))
      fun f ↦ MapsTo f squareBoundary squareBoundary :=
  squareSweep_homotopicWith_of_segments (fun t ↦ (1 + t, t)) (by fun_prop)
    (fun s t ↦ by
      have h : Icc.convexComb 1 0 s = σ s := by ext; simp
      simp [boundarySegment, projIcc_of_le_left, projIcc_of_right_le,
        unitInterval.le_one, unitInterval.nonneg, h])
    (.inr (by simp)) (.inr (by norm_num))

/-- Reflecting the coordinate in `I` of a map of pairs out of `I × I^N` has the same effect, up to
homotopy through maps of pairs, as reversing it along a direction `j` of `I^N`: both are homotopic
to transposing these two coordinates. -/
theorem homotopicWith_comp_prodMap_symm_cubeSymmAt {N Y : Type*} [DecidableEq N]
    [TopologicalSpace Y] {B : Set Y} {g : C(I × (I^N), Y)} (j : N)
    (hg : MapsTo g (Cube.prodBoundary N) B) :
    (g.comp (.prodMap ⟨σ, unitInterval.continuous_symm⟩ (.id _))).HomotopicWith (cubeSymmAt j g)
      fun f ↦ MapsTo f (Cube.prodBoundary N) B := by
  let e := piOptionEquivProdHomeomorph fun _ : Option N ↦ I
  let c : C(I^(Option N), Y) := g.comp e.toContinuousMap
  have hc : MapsTo c (Cube.boundary (Option N)) B := fun z hz ↦
    hg (piOptionEquivProdHomeomorph_mem_prodBoundary_iff.2 hz)
  have hS := squareSweep_homotopicWith_prodMap_symm.symm.trans
    squareSweep_homotopicWith_prodSwap
  have hj : (none : Option N) ≠ some j := (Option.some_ne_none j).symm
  have hs : cubeOnSquare none (some j) .prodSwap = cubeOnSquare (some j) none .prodSwap := by
    ext z : 1
    rw [cubeOnSquare_prodSwap_apply, cubeOnSquare_prodSwap_apply, Equiv.swap_comm]
  have h₀ := homotopicWith_comp_cubeOnSquare hc hj hS
  rw [hs] at h₀
  obtain ⟨F⟩ := h₀.trans (homotopicWith_comp_cubeOnSquare hc hj.symm hS).symm
  refine ⟨{
    toFun := fun q ↦ F (q.1, e.symm q.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun w ↦ (F.apply_zero _).trans ?_
    map_one_left := fun w ↦ (F.apply_one _).trans ?_
    prop' := fun t w hw ↦ F.prop t (piOptionEquivProdHomeomorph_symm_mem_boundary hw) }⟩
  all_goals
    simp only [ContinuousMap.comp_apply, cubeSymmAt_apply, c, e]
    congr 1
    refine Prod.ext (by simp [cubeOnSquare_apply]) (funext fun i ↦ ?_)
    rcases eq_or_ne i j with rfl | hij
    · simp [cubeOnSquare_apply]
    · simp [cubeOnSquare_apply, hij]

end TauCeti
