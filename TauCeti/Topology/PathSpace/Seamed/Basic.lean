/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import TauCeti.Topology.MappingSpace.FreeLoop.Basic
import TauCeti.Topology.Homotopy.GenLoop.Homeomorph
import TauCeti.Topology.Homotopy.Path

/-!
# Seamed path spaces

For a self-map `φ : X → X`, a `φ`-seamed path is a path `γ : [0, 1] → X` whose end is the image
of its start under `φ`, `γ 1 = φ (γ 0)`. The `φ`-seamed paths, with the subspace topology of the
compact-open topology on `C(I, X)`, form the space `TauCeti.SeamedPath φ`. It is the
configuration space on which the Floer theory of a symplectomorphism is built, in place of the free
loop space of Hamiltonian Floer theory: its constant paths are the fixed points of `φ`, and for
`φ = id` it is the free loop space.

When `φ` is a homeomorphism the `φ`-seamed paths are the sections of the mapping torus of `φ` over
the circle (`TauCeti.SeamedPath.sectionHomeomorph`, in `TauCeti.Topology.MappingTorus.Section`).

## Main definitions

* `TauCeti.SeamedPath φ`: the paths `γ : C(I, X)` with `γ 1 = φ (γ 0)`.
* `TauCeti.SeamedPath.ofPath`, `TauCeti.SeamedPath.toPath`: a path from `x` to `φ x` is a
  `φ`-seamed path, and conversely.
* `TauCeti.SeamedPath.const`: the constant path at a fixed point of `φ`.
* `TauCeti.SeamedPath.continuousFamily`: the continuous family of seamed paths of a jointly
  continuous map with the seam relation.
* `TauCeti.SeamedPath.ofContinuousFamily`: the path of seamed paths between two given seamed
  paths of a jointly continuous map on the square with the seam relation.
* `TauCeti.SeamedPath.sphereLoop`: the loop of seamed paths `t ↦ (s ↦ p (s, t))` at the constant
  path traced by a sphere `p` at a fixed point of `φ`.
* `TauCeti.SeamedPath.map`: the map of seamed path spaces induced by a map `g` intertwining two
  seams, `g ∘ φ = ψ ∘ g`.

## Main results

* `TauCeti.SeamedPath.fixedPointsHomeomorph`: the constant `φ`-seamed paths are the fixed points
  of `φ`.
* `TauCeti.SeamedPath.isEmpty_constant_iff_fixedPoints_eq_empty`: there are no constant
  `φ`-seamed paths exactly when `φ` has no fixed points.
* `TauCeti.SeamedPath.idHomeomorph`: the `id`-seamed paths are the closed paths, that is, the free
  loops.
* `TauCeti.SeamedPath.reflFreeLoopHomeomorph`: the seamed paths of the identity homeomorphism
  are the free loops, through `t ↦ exp (2πit)`.
* `TauCeti.SeamedPath.symmHomeomorph`: reversing paths identifies the `φ`-seamed paths with the
  `φ⁻¹`-seamed paths, for a homeomorphism `φ`.
* `TauCeti.SeamedPath.homotopic_of_continuous_square`: a jointly continuous square of seamed paths
  with fixed ends is a homotopy of paths of seamed paths.
* `TauCeti.SeamedPath.exists_genLoop_apply_eq_of_apply_add`: a continuous seamed map
  `u : ℝ × ℝ → X` periodic in its first variable traces a loop of seamed paths.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* S. Dostoglou and D. A. Salamon, *Self-dual instantons and holomorphic curves*, Ann. of Math. 139
  (1994), 581–640.
-/

public section

open unitInterval Function
open scoped Topology.Homotopy

namespace TauCeti

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The `φ`-seamed path space: the paths `γ : [0, 1] → X` whose end is the image of their start
under `φ`, `γ 1 = φ (γ 0)`, with the subspace topology of the compact-open topology. -/
abbrev SeamedPath (φ : X → X) : Type _ :=
  {γ : C(I, X) // γ 1 = φ (γ 0)}

omit [TopologicalSpace X] in
/-- Two curves satisfying the seam relation `g (t + 1) = φ (g t)` for an injective `φ` agree as soon
as they agree on `[0, 1]`. -/
theorem _root_.Function.Injective.eq_of_apply_add_one {φ : X → X} (hφ : Injective φ)
    {g₁ g₂ : ℝ → X} (h₁ : ∀ t, g₁ (t + 1) = φ (g₁ t)) (h₂ : ∀ t, g₂ (t + 1) = φ (g₂ t))
    (h : ∀ t : I, g₁ t = g₂ t) (t : ℝ) : g₁ t = g₂ t := by
  -- Shift the fractional part of `t` by its integer part, one step at a time.
  have key (n : ℤ) : g₁ (Int.fract t + n) = g₂ (Int.fract t + n) := by
    induction n using Int.induction_on with
    | zero =>
      simpa using h ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, ← add_assoc, h₁, h₂, ih]
    | pred n ih =>
      have hy : Int.fract t + ((-n - 1 : ℤ) : ℝ) + 1 = Int.fract t + ((-n : ℤ) : ℝ) := by
        push_cast
        ring
      apply hφ
      rw [← h₁, ← h₂, hy, ih]
  simpa [Int.fract_add_floor] using key ⌊t⌋

namespace SeamedPath

variable {φ : X → X}

/-- The seam condition: the end of a `φ`-seamed path is the image of its start under `φ`. -/
@[simp]
theorem apply_one (γ : SeamedPath φ) : γ.val 1 = φ (γ.val 0) :=
  γ.property

/-- Two seamed paths are equal when they agree at every time. -/
@[ext]
theorem ext {γ δ : SeamedPath φ} (h : ∀ t, γ.val t = δ.val t) : γ = δ :=
  Subtype.ext (ContinuousMap.ext h)

/-! ### Seamed paths as paths -/

/-- A path from `x` to `φ x` is a `φ`-seamed path. -/
def ofPath {x : X} (p : Path x (φ x)) : SeamedPath φ :=
  ⟨p.toContinuousMap, by simp⟩

@[simp]
theorem val_ofPath {x : X} (p : Path x (φ x)) : (ofPath p).val = p.toContinuousMap :=
  (rfl)

theorem ofPath_apply {x : X} (p : Path x (φ x)) (t : I) : (ofPath p).val t = p t :=
  (rfl)

/-- A `φ`-seamed path, read as a path from its start to the image of its start under `φ`. -/
def toPath (γ : SeamedPath φ) : Path (γ.val 0) (φ (γ.val 0)) where
  toContinuousMap := γ.val
  source' := rfl
  target' := γ.property

@[simp]
theorem coe_toPath (γ : SeamedPath φ) : ⇑γ.toPath = ⇑γ.val :=
  (rfl)

theorem toPath_apply (γ : SeamedPath φ) (t : I) : γ.toPath t = γ.val t :=
  (rfl)

@[simp]
theorem ofPath_toPath (γ : SeamedPath φ) : ofPath γ.toPath = γ :=
  (rfl)

/-! ### Constant seamed paths and fixed points -/

/-- The constant path at a fixed point of `φ` is `φ`-seamed. -/
def const (x : X) (hx : IsFixedPt φ x) : SeamedPath φ :=
  ⟨ContinuousMap.const I x, hx.symm⟩

@[simp]
theorem const_apply (x : X) (hx : IsFixedPt φ x) (t : I) : (const x hx).val t = x :=
  (rfl)

/-- The start of a constant `φ`-seamed path is a fixed point of `φ`. -/
theorem isFixedPt_apply_zero {γ : SeamedPath φ} (hγ : ∀ t, γ.val t = γ.val 0) :
    IsFixedPt φ (γ.val 0) :=
  ((apply_one γ).symm.trans (hγ 1) :)

/-- A seamed path is constant exactly when it is the constant path at a fixed point. -/
theorem forall_apply_eq_apply_zero_iff {γ : SeamedPath φ} :
    (∀ t, γ.val t = γ.val 0) ↔ ∃ (x : X) (hx : IsFixedPt φ x), γ = const x hx where
  mp hγ := ⟨γ.val 0, isFixedPt_apply_zero hγ, ext hγ⟩
  mpr := by
    rintro ⟨x, hx, rfl⟩ t
    rfl

/-- **The constant `φ`-seamed paths are the fixed points of `φ`.** The constant path at a fixed
point and the start of a constant seamed path are mutually inverse homeomorphisms. -/
def fixedPointsHomeomorph (φ : X → X) :
    fixedPoints φ ≃ₜ {γ : SeamedPath φ // ∀ t, γ.val t = γ.val 0} where
  toFun x := ⟨const x.val x.property, fun _ ↦ rfl⟩
  invFun γ := ⟨γ.val.val 0, isFixedPt_apply_zero γ.property⟩
  left_inv _ := rfl
  right_inv γ := Subtype.ext (ext fun t ↦ (γ.property t).symm)
  continuous_toFun := ((ContinuousMap.continuous_const'.comp continuous_subtypeVal).subtype_mk
    _).subtype_mk _
  continuous_invFun := ((continuous_eval_const (0 : I)).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _

@[simp]
theorem fixedPointsHomeomorph_apply (x : fixedPoints φ) :
    (fixedPointsHomeomorph φ x).val = const x.val x.property :=
  (rfl)

@[simp]
theorem fixedPointsHomeomorph_symm_apply (γ : {γ : SeamedPath φ // ∀ t, γ.val t = γ.val 0}) :
    ((fixedPointsHomeomorph φ).symm γ).val = γ.val.val 0 :=
  (rfl)

/-- **No constant seamed paths.** There are no constant `φ`-seamed paths exactly when `φ` has no
fixed points. -/
theorem isEmpty_constant_iff_fixedPoints_eq_empty :
    IsEmpty {γ : SeamedPath φ // ∀ t, γ.val t = γ.val 0} ↔ fixedPoints φ = ∅ := by
  rw [← (fixedPointsHomeomorph φ).toEquiv.isEmpty_congr, Set.isEmpty_coe_sort]

/-! ### The identity seam: free loops -/

variable (X) in
/-- **The `id`-seamed paths are the free loops**: they are exactly the closed paths
`TauCeti.ClosedUnitPath X`, which `TauCeti.circleMapHomeomorphClosedUnitPath` identifies with the
maps from the circle. -/
def idHomeomorph : SeamedPath (id : X → X) ≃ₜ ClosedUnitPath X where
  toFun γ := ⟨γ.val, γ.property.symm⟩
  invFun γ := ⟨γ.val, γ.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

@[simp]
theorem coe_idHomeomorph (γ : SeamedPath (id : X → X)) : (idHomeomorph X γ).val = γ.val :=
  (rfl)

@[simp]
theorem coe_idHomeomorph_symm (γ : ClosedUnitPath X) : ((idHomeomorph X).symm γ).val = γ.val :=
  (rfl)

variable (X) in
/-- **The seamed paths of the identity are the free loops**: a seamed path `γ` of the identity of
`X`, a path with `γ 1 = γ 0`, is the circle map `exp (2πit) ↦ γ t`. -/
noncomputable def reflFreeLoopHomeomorph : SeamedPath ⇑(Homeomorph.refl X) ≃ₜ C(Circle, X) :=
  Homeomorph.trans (X := SeamedPath ⇑(Homeomorph.refl X)) (idHomeomorph X)
    circleMapHomeomorphClosedUnitPath.symm

/-- The free loop of a seamed path `γ` of the identity passes through `γ t` at `exp (2πit)`. -/
@[simp]
theorem reflFreeLoopHomeomorph_unitToCircle (γ : SeamedPath ⇑(Homeomorph.refl X)) (t : I) :
    reflFreeLoopHomeomorph X γ (unitToCircle t) = γ.val t := by
  have h := circleMapHomeomorphClosedUnitPath_symm_unitToCircle (idHomeomorph X γ) t
  exact h.trans (congrArg (fun p : C(I, X) ↦ p t) (coe_idHomeomorph γ))

/-- The seamed path of a free loop `δ` of `X` passes through `δ (exp (2πit))` at `t`. -/
@[simp]
theorem coe_reflFreeLoopHomeomorph_symm_apply (δ : C(Circle, X)) (t : I) :
    ((reflFreeLoopHomeomorph X).symm δ).val t = δ (unitToCircle t) := by
  rw [← reflFreeLoopHomeomorph_unitToCircle, Homeomorph.apply_symm_apply]

/-- The free loop of the constant path at `x` is the constant loop at `x`. -/
@[simp]
theorem reflFreeLoopHomeomorph_const (x : X) :
    reflFreeLoopHomeomorph X (const (φ := ⇑(Homeomorph.refl X)) x rfl) =
      ContinuousMap.const Circle x := by
  ext z
  obtain ⟨t, rfl⟩ := unitToCircle_surjective z
  exact (reflFreeLoopHomeomorph_unitToCircle _ t).trans
    (const_apply (φ := ⇑(Homeomorph.refl X)) x rfl t)

/-! ### Continuous families -/

/-- The continuous family of seamed paths `y ↦ F (y, ·)` of a jointly continuous map `F` with the
seam relation `F (y, 1) = φ (F (y, 0))`. -/
def continuousFamily {Y : Type*} [TopologicalSpace Y] (F : Y × I → X) (hF : Continuous F)
    (hseam : ∀ y, F (y, 1) = φ (F (y, 0))) : C(Y, SeamedPath φ) where
  toFun y := ⟨⟨fun t ↦ F (y, t), hF.comp (continuous_const.prodMk continuous_id)⟩, hseam y⟩
  continuous_toFun :=
    (ContinuousMap.continuous_of_continuous_uncurry
      (fun y ↦ (⟨fun t ↦ F (y, t), hF.comp (continuous_const.prodMk continuous_id)⟩ : C(I, X)))
      hF).subtype_mk _

@[simp]
theorem continuousFamily_apply {Y : Type*} [TopologicalSpace Y] (F : Y × I → X)
    (hF : Continuous F) (hseam : ∀ y, F (y, 1) = φ (F (y, 0))) (y : Y) (t : I) :
    (continuousFamily F hF hseam y).val t = F (y, t) :=
  (rfl)

/-- The path `s ↦ F (s, ·)` from `γ` to `γ₀` in the space of `φ`-seamed paths given by a jointly
continuous map `F` on `[0, 1] × [0, 1]` with the seam relation `F (s, 1) = φ (F (s, 0))`, which
restricts to `γ` on `{0} × [0, 1]` and to `γ₀` on `{1} × [0, 1]`. This is the seamed form of
`Path.ofContinuousFamily`. -/
def ofContinuousFamily {γ γ₀ : SeamedPath φ} (F : I × I → X) (hF : Continuous F)
    (hseam : ∀ s, F (s, 1) = φ (F (s, 0))) (h₀ : ∀ t, F (0, t) = γ.val t)
    (h₁ : ∀ t, F (1, t) = γ₀.val t) : Path γ γ₀ where
  toContinuousMap := continuousFamily F hF hseam
  source' := SeamedPath.ext fun t ↦ (continuousFamily_apply F hF hseam 0 t).trans (h₀ t)
  target' := SeamedPath.ext fun t ↦ (continuousFamily_apply F hF hseam 1 t).trans (h₁ t)

@[simp]
theorem ofContinuousFamily_apply {γ γ₀ : SeamedPath φ} (F : I × I → X) (hF : Continuous F)
    (hseam : ∀ s, F (s, 1) = φ (F (s, 0))) (h₀ : ∀ t, F (0, t) = γ.val t)
    (h₁ : ∀ t, F (1, t) = γ₀.val t) (s t : I) :
    (ofContinuousFamily F hF hseam h₀ h₁ s).val t = F (s, t) :=
  (rfl)

/-- **A square of seamed paths is a homotopy.** Two paths `p`, `q` of `φ`-seamed paths from `γ`
to `γ₀` are homotopic when a jointly continuous family `K (a, s)` of `φ`-seamed paths joins them,
with ends `γ` and `γ₀` for every `a`. This is the seamed form of
`Path.homotopic_of_continuous_square`. -/
theorem homotopic_of_continuous_square {γ γ₀ : SeamedPath φ} {p q : Path γ γ₀}
    (K : (I × I) × I → X) (hK : Continuous K) (hseam : ∀ x, K (x, 1) = φ (K (x, 0)))
    (hp : ∀ s t, K ((0, s), t) = (p s).val t) (hq : ∀ s t, K ((1, s), t) = (q s).val t)
    (h₀ : ∀ a t, K ((a, 0), t) = γ.val t) (h₁ : ∀ a t, K ((a, 1), t) = γ₀.val t) :
    p.Homotopic q :=
  Path.homotopic_of_continuous_square (continuousFamily K hK hseam)
    (continuousFamily K hK hseam).continuous
    (fun s ↦ SeamedPath.ext fun t ↦ by simpa using hp s t)
    (fun s ↦ SeamedPath.ext fun t ↦ by simpa using hq s t)
    (fun a ↦ SeamedPath.ext fun t ↦ by simpa using h₀ a t)
    (fun a ↦ SeamedPath.ext fun t ↦ by simpa using h₁ a t)

/-! ### The loop of seamed paths traced by a sphere -/

/-- **The loop of seamed paths traced by a sphere at a fixed point.** A sphere `p`, a map of the
square sending its boundary to a fixed point `x` of `φ`, traces the loop `t ↦ (s ↦ p (s, t))` of
`φ`-seamed paths at the constant path at `x`: each path `s ↦ p (s, t)` starts and ends at `x`. -/
def sphereLoop {x : X} (hx : IsFixedPt φ x) (p : Ω^ (Fin 2) X x) :
    Ω^ (Fin 1) (SeamedPath φ) (const x hx) :=
  have hb (t : Fin 1 → I) {s : I} (hs : s = 0 ∨ s = 1) : p ![s, t 0] = x :=
    GenLoop.boundary p _ ⟨0, by simpa using hs⟩
  ⟨continuousFamily (fun q : (Fin 1 → I) × I ↦ p ![q.2, q.1 0]) (by fun_prop)
      fun t ↦ (hb t (.inr rfl)).trans ((congrArg φ (hb t (.inl rfl))).trans hx).symm,
    fun t ⟨i, hi⟩ ↦ ext fun s ↦ by
      rw [Subsingleton.elim i 0] at hi
      exact GenLoop.boundary p _ ⟨1, by simpa using hi⟩⟩

@[simp]
theorem sphereLoop_apply {x : X} (hx : IsFixedPt φ x) (p : Ω^ (Fin 2) X x) (t : Fin 1 → I)
    (s : I) : (sphereLoop hx p t).val s = p ![s, t 0] :=
  (rfl)

/-! ### The loop of seamed paths traced by a periodic map -/

/-- **A seamed map periodic in `s` traces a loop of seamed paths.** If a continuous map
`u : ℝ × ℝ → X` satisfies the seam relation `u (s, t + 1) = φ (u (s, t))` and is periodic in `s`
with period `T`, then the seamed paths `u (T s, ·)`, `s ∈ [0, 1]`, form a loop of `φ`-seamed
paths at the seamed path `u (0, ·)`. -/
theorem exists_genLoop_apply_eq_of_apply_add {γ : SeamedPath φ} {u : ℝ × ℝ → X}
    (hu : Continuous u) (hseam : ∀ s t, u (s, t + 1) = φ (u (s, t))) {T : ℝ}
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (h₀ : ∀ t : I, u (0, t) = γ.val t) :
    ∃ p : Ω^ (Fin 1) (SeamedPath φ) γ, ∀ s t : I, (p fun _ ↦ s).val t = u (T * s, t) := by
  have hF : Continuous fun q : I × I ↦ u (T * q.1, q.2) := hu.comp (by fun_prop)
  refine ⟨(genLoopEquivOfUnique (Fin 1)).symm
    (ofContinuousFamily _ hF (fun s ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)), fun s t ↦ ?_⟩
  · simpa using hseam (T * s) 0
  · simpa using h₀ t
  · simpa using (hper 0 t).trans (h₀ t)
  · rw [GenLoop.genLoopEquivOfUnique_symm_apply, ofContinuousFamily_apply]

/-- **A seamed map periodic in `s` traces a circle of seamed paths.** If a continuous map
`u : ℝ × ℝ → X` satisfies the seam relation `u (s, t + 1) = φ (u (s, t))` and is periodic in `s`
with period `T`, then `[r] ↦ u (T r, ·)` is a continuous map from the circle `ℝ / ℤ` to the space
of `φ`-seamed paths. -/
theorem exists_unitAddCircle_apply_eq_of_apply_add {u : ℝ × ℝ → X} (hu : Continuous u)
    (hseam : ∀ s t, u (s, t + 1) = φ (u (s, t))) {T : ℝ}
    (hper : ∀ s t, u (s + T, t) = u (s, t)) :
    ∃ ℓ : C(UnitAddCircle, SeamedPath φ), ∀ (r : ℝ) (t : I), (ℓ r).val t = u (T * r, t) := by
  let g := continuousFamily (fun q : ℝ × I ↦ u (T * q.1, q.2)) (hu.comp (by fun_prop))
    fun r ↦ by simpa using hseam (T * r) 0
  -- The family `r ↦ u (T r, ·)` has period `1`, so it descends to the circle.
  have hg : Periodic g 1 := fun r ↦ ext fun t ↦ by simp [g, mul_add, hper]
  refine ⟨⟨hg.lift, continuous_coinduced_dom.2 ?_⟩, fun r t ↦ ?_⟩
  · exact g.continuous.congr fun r ↦ (hg.lift_coe r).symm
  · exact (congrArg (fun γ : SeamedPath φ ↦ γ.val t) (hg.lift_coe r)).trans
      (continuousFamily_apply _ _ _ r t)

/-! ### Functoriality -/

/-- A map `g` intertwining the seams, `g ∘ φ = ψ ∘ g`, sends `φ`-seamed paths to `ψ`-seamed paths
by composition. -/
def map {ψ : Y → Y} (g : C(X, Y)) (hg : Semiconj g φ ψ) : C(SeamedPath φ, SeamedPath ψ) where
  toFun γ := ⟨g.comp γ.val, (congrArg g (apply_one γ)).trans (hg.eq _)⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp g).comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem map_apply {ψ : Y → Y} (g : C(X, Y)) (hg : Semiconj g φ ψ) (γ : SeamedPath φ) (t : I) :
    (map g hg γ).val t = g (γ.val t) :=
  (rfl)

@[simp]
theorem map_id : map (ContinuousMap.id X) (Semiconj.id_left : Semiconj id φ φ) =
    ContinuousMap.id (SeamedPath φ) :=
  (rfl)

theorem map_comp {ψ : Y → Y} {χ : Z → Z} (h : C(Y, Z)) (hh : Semiconj h ψ χ) (g : C(X, Y))
    (hg : Semiconj g φ ψ) : map (h.comp g) (hh.comp_left hg) = (map h hh).comp (map g hg) :=
  (rfl)

/-- The constant path at a fixed point is sent to the constant path at its image, which is a fixed
point of the target seam. -/
@[simp]
theorem map_const {ψ : Y → Y} (g : C(X, Y)) (hg : Semiconj g φ ψ) (x : X) (hx : IsFixedPt φ x) :
    map g hg (const x hx) = const (g x) (hx.map hg) :=
  (rfl)

/-! ### Reversal -/

/-- The reversal of a `φ`-seamed path is `φ⁻¹`-seamed. -/
private theorem apply_symm_one_eq {φ : X ≃ₜ X} (γ : SeamedPath φ) :
    γ.val (σ 1) = φ.symm (γ.val (σ 0)) := by
  simp

/-- The reversal of a `φ⁻¹`-seamed path is `φ`-seamed. -/
private theorem apply_symm_one_eq_of_symm {φ : X ≃ₜ X} (γ : SeamedPath φ.symm) :
    γ.val (σ 1) = φ (γ.val (σ 0)) := by
  simp

/-- **Reversal of seamed paths.** For a homeomorphism `φ`, reversing the time of a `φ`-seamed path
gives a `φ⁻¹`-seamed path, and this is a homeomorphism. -/
def symmHomeomorph (φ : X ≃ₜ X) : SeamedPath φ ≃ₜ SeamedPath φ.symm where
  toFun γ := ⟨γ.val.comp ⟨σ, continuous_symm⟩, apply_symm_one_eq γ⟩
  invFun γ := ⟨γ.val.comp ⟨σ, continuous_symm⟩, apply_symm_one_eq_of_symm γ⟩
  left_inv γ := ext fun t ↦ by simp
  right_inv γ := ext fun t ↦ by simp
  continuous_toFun :=
    ((ContinuousMap.continuous_precomp _).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((ContinuousMap.continuous_precomp _).comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem symmHomeomorph_apply (φ : X ≃ₜ X) (γ : SeamedPath φ) (t : I) :
    (symmHomeomorph φ γ).val t = γ.val (σ t) :=
  (rfl)

@[simp]
theorem symmHomeomorph_symm_apply (φ : X ≃ₜ X) (γ : SeamedPath φ.symm) (t : I) :
    ((symmHomeomorph φ).symm γ).val t = γ.val (σ t) :=
  (rfl)

end SeamedPath

end TauCeti
