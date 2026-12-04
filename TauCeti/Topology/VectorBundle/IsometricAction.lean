/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.BundleMap

/-!
# Isometric group actions on vector bundles

Let a group `G` act on a space `M`, and on a vector bundle `E → M` by linear isometries of the
fibres covering this action: an element `g` maps the fibre over `x` isometrically onto the fibre
over `g • x`. Such an action (`TauCeti.IsometricBundleAction`) is recorded through the maps
`Φ g y : E (g⁻¹ • y) →ₗᵢ[𝕜] E y`, from the fibre over `g⁻¹ • y` to the fibre over `y`, so that `g`
moves a section `s` of `E` to the section `y ↦ Φ g y (s (g⁻¹ • y))`. The fibre maps are asked to be
continuous in charts (`TauCeti.IsContinuousBundleMap`).

On the trivial bundle `M × F`, a representation `σ` of `G` on `F` by linear isometric
equivalences gives the action `g • (x, v) = (g • x, σ g v)`
(`TauCeti.IsometricBundleAction.trivial`).

## Main definitions

* `TauCeti.IsometricBundleAction`: an action of a group on a vector bundle by fibrewise linear
  isometries covering an action on the base, continuous in charts.
* `TauCeti.IsometricBundleAction.trivial`: the action on a trivial bundle through a representation
  on its fibre.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (`G`-vector bundles).
-/

public section

noncomputable section

open Bundle

namespace TauCeti

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : Type*} [Group G] [MulAction G M]

variable (𝕜 F E G) in
/-- An action of a group `G` on a vector bundle `E → M` by linear isometries of the fibres,
covering an action of `G` on `M`. It is recorded through the maps
`toFun g y : E (g⁻¹ • y) →ₗᵢ[𝕜] E y` from the fibre over `g⁻¹ • y` to the fibre over `y`, so that
`g` moves a section `s` to `y ↦ toFun g y (s (g⁻¹ • y))`, and these maps are continuous in charts.
The identity and composition laws are stated for the moved sections, which avoids identifying the
fibres over the equal points `1⁻¹ • y` and `y`, or `(g * h)⁻¹ • y` and `h⁻¹ • g⁻¹ • y`. -/
structure IsometricBundleAction where
  /-- The action of `g` from the fibre over `g⁻¹ • y` to the fibre over `y`. -/
  toFun (g : G) (y : M) : E (g⁻¹ • y) →ₗᵢ[𝕜] E y
  map_one' (s : ∀ x, E x) (y : M) : toFun 1 y (s (1⁻¹ • y)) = s y
  map_mul' (g h : G) (s : ∀ x, E x) (y : M) :
    toFun (g * h) y (s ((g * h)⁻¹ • y)) = toFun g y (toFun h (g⁻¹ • y) (s (h⁻¹ • g⁻¹ • y)))
  isContinuousBundleMap' (g : G) :
    IsContinuousBundleMap 𝕜 F F (g⁻¹ • ·) fun y ↦ (toFun g y).toContinuousLinearMap

namespace IsometricBundleAction

instance : CoeFun (IsometricBundleAction 𝕜 F E G)
    fun _ ↦ ∀ (g : G) (y : M), E (g⁻¹ • y) →ₗᵢ[𝕜] E y :=
  ⟨toFun⟩

/-- Two actions agree when their fibre maps agree. -/
@[ext]
theorem ext {Φ Ψ : IsometricBundleAction 𝕜 F E G} (h : ∀ g y, Φ g y = Ψ g y) : Φ = Ψ := by
  cases Φ
  cases Ψ
  congr
  funext g y
  exact h g y

variable (Φ : IsometricBundleAction 𝕜 F E G)

/-- The identity moves every section to itself. -/
theorem map_one (s : ∀ x, E x) (y : M) : Φ 1 y (s (1⁻¹ • y)) = s y :=
  Φ.map_one' s y

/-- Moving a section by `g * h` is moving it by `h` and then by `g`. -/
theorem map_mul (g h : G) (s : ∀ x, E x) (y : M) :
    Φ (g * h) y (s ((g * h)⁻¹ • y)) = Φ g y (Φ h (g⁻¹ • y) (s (h⁻¹ • g⁻¹ • y))) :=
  Φ.map_mul' g h s y

/-- Moving a section by `g⁻¹` and then by `g` gives it back. The fibre over `y` is reached through
the fibre over `g⁻¹ • y`, from the fibre over `g⁻¹⁻¹ • g⁻¹ • y`, which is the fibre over `y` only
up to the equality of base points; so the identity is stated for a section. -/
theorem apply_inv_apply (g : G) (s : ∀ x, E x) (y : M) :
    Φ g y (Φ g⁻¹ (g⁻¹ • y) (s (g⁻¹⁻¹ • g⁻¹ • y))) = s y := by
  rw [← Φ.map_mul g g⁻¹ s y]
  -- `g * g⁻¹` equals `1` only propositionally, so generalize it before using `map_one`.
  have key : ∀ k : G, k = 1 → Φ k y (s (k⁻¹ • y)) = s y := by
    rintro k rfl
    exact Φ.map_one s y
  exact key _ (mul_inv_cancel g)

/-- The fibre maps of every element are continuous in charts. -/
theorem isContinuousBundleMap (g : G) :
    IsContinuousBundleMap 𝕜 F F (g⁻¹ • ·) fun y ↦ (Φ g y).toContinuousLinearMap :=
  Φ.isContinuousBundleMap' g

/-! ### The laws on single vectors

The identity and composition laws are stated for sections. On a single vector they compare
vectors of the fibres over the equal points `1⁻¹ • y` and `y`, or `(g * h)⁻¹ • y` and
`h⁻¹ • g⁻¹ • y`; these fibres agree only up to the equality of the points, so the two vectors are
related by `HEq`. -/

omit [TopologicalSpace M] [∀ x, NormedAddCommGroup (E x)] in
/-- The section `Function.update s x v` of `E` takes, at a point equal to `x`, the vector equal
to `v` up to the equality of the points. -/
private theorem update_eq_of_heq [DecidableEq M] (s : ∀ z, E z) {x y : M} (h : x = y) (v : E x)
    (w : E y) (hvw : HEq v w) : Function.update s x v y = w := by
  subst h
  rw [Function.update_self, eq_of_heq hvw]

/-- **The identity on a vector.** The identity of `G` maps a vector `v` over `1⁻¹ • y` to the
vector over `y` that it equals up to the equality of the points. -/
theorem apply_one_eq_of_heq (y : M) {v : E (1⁻¹ • y)} {w : E y} (hvw : HEq v w) :
    Φ 1 y v = w := by
  classical
  have h := Φ.map_one (Function.update 0 _ v) y
  rwa [Function.update_self, update_eq_of_heq 0 (by rw [inv_one, one_smul]) v w hvw] at h

/-- **The composition law on a vector.** For vectors `v` over `(g * h)⁻¹ • y` and `w` over
`h⁻¹ • g⁻¹ • y` that are equal up to the equality of the points, `g * h` maps `v` to the image of
`w` under `h` and then `g`. -/
theorem apply_mul_eq_of_heq (g h : G) (y : M) {v : E ((g * h)⁻¹ • y)} {w : E (h⁻¹ • g⁻¹ • y)}
    (hvw : HEq v w) : Φ (g * h) y v = Φ g y (Φ h (g⁻¹ • y) w) := by
  classical
  have key := Φ.map_mul g h (Function.update 0 _ v) y
  rwa [Function.update_self, update_eq_of_heq 0 (by rw [mul_inv_rev, mul_smul]) v w hvw] at key

section Trivial

variable (M) in
/-- **The action on a trivial bundle through a representation on the fibre.** A representation `σ`
of `G` on `F` by linear isometric equivalences and an action of `G` on `M` give the action
`g • (x, v) = (g • x, σ g v)` on the trivial bundle `M × F`. -/
def trivial (σ : G →* F ≃ₗᵢ[𝕜] F) : IsometricBundleAction 𝕜 F (Trivial M F) G where
  toFun g _ := (σ g).toLinearIsometry
  map_one' s y := by
    -- The fibres of the trivial bundle are all `F`, so `s` can be evaluated at equal points.
    have hs : (s ((1 : G)⁻¹ • y) : F) = s y := by rw [inv_one, one_smul]
    rw [hs, _root_.map_one, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_one, id_eq]
  map_mul' g h s y := by
    have hs : (s ((g * h)⁻¹ • y) : F) = s (h⁻¹ • g⁻¹ • y) := by rw [mul_inv_rev, mul_smul]
    simp only [hs, _root_.map_mul, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_mul, Function.comp_apply]
  isContinuousBundleMap' g := (isContinuousBundleMap_trivial_iff 𝕜 F F _).2 fun v ↦
    (continuous_const (y := σ g v)).congr fun _ ↦ by simp

@[simp]
theorem trivial_apply (σ : G →* F ≃ₗᵢ[𝕜] F) (g : G) (y : M) (v : F) :
    trivial M σ g y v = σ g v :=
  (rfl)

end Trivial

end IsometricBundleAction

end TauCeti
