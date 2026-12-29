/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Topology.VectorBundle.BundleMap
import TauCeti.Logic.Function.Update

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

On bundles with inner-product fibres, fibre maps that move all sections as the action does
preserve inner products (`TauCeti.IsometricBundleAction.inner_apply_apply_of_forall_section`), and
those moving sections as `g` and as `g⁻¹` are adjoint to each other
(`TauCeti.IsometricBundleAction.inner_apply_eq_inner_apply_of_forall_section`).

## Main definitions

* `TauCeti.IsometricBundleAction`: an action of a group on a vector bundle by fibrewise linear
  isometries covering an action on the base, continuous in charts.
* `TauCeti.IsometricBundleAction.linearIsometryEquiv`: the fibre maps, as linear isometric
  equivalences.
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

/-- Every element equal to the identity moves every section to itself. This is `map_one` for an
element that equals `1` only propositionally, such as `g * g⁻¹`: the fibre over `k⁻¹ • y` depends
on `k`, so `k` cannot simply be rewritten to `1`. -/
theorem apply_of_eq_one {k : G} (hk : k = 1) (s : ∀ x, E x) (y : M) :
    Φ k y (s (k⁻¹ • y)) = s y := by
  subst hk
  exact Φ.map_one s y

/-- Moving a section by `g⁻¹` and then by `g` gives it back. The fibre over `y` is reached through
the fibre over `g⁻¹ • y`, from the fibre over `g⁻¹⁻¹ • g⁻¹ • y`, which is the fibre over `y` only
up to the equality of base points; so the identity is stated for a section. -/
theorem apply_inv_apply (g : G) (s : ∀ x, E x) (y : M) :
    Φ g y (Φ g⁻¹ (g⁻¹ • y) (s (g⁻¹⁻¹ • g⁻¹ • y))) = s y := by
  rw [← Φ.map_mul g g⁻¹ s y]
  exact Φ.apply_of_eq_one (mul_inv_cancel g) s y

/-- Moving a section by `g` and then by `g⁻¹` gives it back; the companion of `apply_inv_apply`,
stated for a section for the same reason. -/
theorem inv_apply_apply (g : G) (s : ∀ x, E x) (y : M) :
    Φ g⁻¹ y (Φ g (g⁻¹⁻¹ • y) (s (g⁻¹ • g⁻¹⁻¹ • y))) = s y := by
  rw [← Φ.map_mul g⁻¹ g s y]
  exact Φ.apply_of_eq_one (inv_mul_cancel g) s y

/-- The fibre maps `Φ g y : E (g⁻¹ • y) → E y` are surjective: a vector `v` over `y` is the image of
the vector over `g⁻¹ • y` to which `g⁻¹` moves it. -/
theorem surjective (g : G) (y : M) : Function.Surjective (Φ g y) := fun v ↦ by
  classical
  exact ⟨_, (Φ.apply_inv_apply g (Function.update 0 y v) y).trans (Function.update_self ..)⟩

/-- The fibre map `Φ g y : E (g⁻¹ • y) → E y` as a linear isometric equivalence. Its inverse
`E y → E (g⁻¹ • y)` is the fibre map by which `g⁻¹` acts, read from the fibre over `y` itself
rather than from the fibre over `g⁻¹⁻¹ • g⁻¹ • y`. -/
def linearIsometryEquiv (g : G) (y : M) : E (g⁻¹ • y) ≃ₗᵢ[𝕜] E y :=
  LinearIsometryEquiv.ofSurjective (Φ g y) (Φ.surjective g y)

@[simp]
theorem linearIsometryEquiv_apply (g : G) (y : M) (v : E (g⁻¹ • y)) :
    Φ.linearIsometryEquiv g y v = Φ g y v :=
  (rfl)

@[simp]
theorem linearIsometryEquiv_symm_apply_apply (g : G) (y : M) (v : E (g⁻¹ • y)) :
    (Φ.linearIsometryEquiv g y).symm (Φ g y v) = v :=
  (Φ.linearIsometryEquiv g y).symm_apply_apply v

@[simp]
theorem apply_linearIsometryEquiv_symm_apply (g : G) (y : M) (v : E y) :
    Φ g y ((Φ.linearIsometryEquiv g y).symm v) = v :=
  (Φ.linearIsometryEquiv g y).apply_symm_apply v

/-- On the values of a section, the inverse of the fibre map of `g` at `y` is the fibre map of
`g⁻¹` at `g⁻¹ • y`. -/
theorem linearIsometryEquiv_symm_apply_section (g : G) (s : ∀ x, E x) (y : M) :
    (Φ.linearIsometryEquiv g y).symm (s y) = Φ g⁻¹ (g⁻¹ • y) (s (g⁻¹⁻¹ • g⁻¹ • y)) := by
  rw [LinearIsometryEquiv.symm_apply_eq, linearIsometryEquiv_apply, Φ.apply_inv_apply]

/-- The fibre maps of every element are continuous in charts. -/
theorem isContinuousBundleMap (g : G) :
    IsContinuousBundleMap 𝕜 F F (g⁻¹ • ·) fun y ↦ (Φ g y).toContinuousLinearMap :=
  Φ.isContinuousBundleMap' g

/-! ### The laws on single vectors

The identity and composition laws are stated for sections. On a single vector they compare
vectors of the fibres over the equal points `1⁻¹ • y` and `y`, or `(g * h)⁻¹ • y` and
`h⁻¹ • g⁻¹ • y`; these fibres agree only up to the equality of the points, so the two vectors are
related by `HEq`. -/

/-- **The identity on a vector.** The identity of `G` maps a vector `v` over `1⁻¹ • y` to the
vector over `y` that it equals up to the equality of the points. -/
theorem apply_one_eq_of_heq (y : M) {v : E (1⁻¹ • y)} {w : E y} (hvw : HEq v w) :
    Φ 1 y v = w := by
  classical
  have h := Φ.map_one (Function.update 0 _ v) y
  rwa [Function.update_self, Function.update_apply_of_heq (0 : ∀ z, E z)
    (show (1 : G)⁻¹ • y = y by rw [inv_one, one_smul]) hvw] at h

/-- **The composition law on a vector.** For vectors `v` over `(g * h)⁻¹ • y` and `w` over
`h⁻¹ • g⁻¹ • y` that are equal up to the equality of the points, `g * h` maps `v` to the image of
`w` under `h` and then `g`. -/
theorem apply_mul_eq_of_heq (g h : G) (y : M) {v : E ((g * h)⁻¹ • y)} {w : E (h⁻¹ • g⁻¹ • y)}
    (hvw : HEq v w) : Φ (g * h) y v = Φ g y (Φ h (g⁻¹ • y) w) := by
  classical
  have key := Φ.map_mul g h (Function.update 0 _ v) y
  rwa [Function.update_self, Function.update_apply_of_heq (0 : ∀ z, E z)
    (show (g * h)⁻¹ • y = h⁻¹ • g⁻¹ • y by rw [mul_inv_rev, mul_smul]) hvw] at key

/-! ### Fibre maps that move sections as the action does

Fibre maps are often read from a point `u g x` that equals `g⁻¹ • x` only propositionally, such as
the image of `x` under the inverse of a diffeomorphism by which `g` acts. When such fibre maps move
every section as `Φ` does, they agree with `Φ` on single vectors related by `HEq`, and the map for
`g` is a left inverse of the map for `g⁻¹`. -/

section ForallSection

variable {u : G → M → M}

/-- Fibre maps `A g x : E(u g x) → E x` that agree with `Φ g x : E(g⁻¹ • x) → E x` on the values of
every section agree with it on vectors that are equal up to `u g x = g⁻¹ • x`. -/
theorem apply_eq_of_heq_of_forall_section {A : ∀ g x, E (u g x) → E x}
    (hu : ∀ g x, u g x = g⁻¹ • x)
    (hA : ∀ g (s : ∀ x, E x) x, A g x (s (u g x)) = Φ g x (s (g⁻¹ • x))) (g : G) (x : M)
    {v : E (u g x)} {v' : E (g⁻¹ • x)} (hv : v ≍ v') : A g x v = Φ g x v' := by
  classical
  have h := hA g (Function.update 0 (u g x) v) x
  rwa [Function.update_self, Function.update_apply_of_heq (0 : ∀ z, E z) (hu g x) hv] at h

/-- Fibre maps `B g x : E x → E(u g x)` that agree with `Φ g⁻¹ (u g x)` on the values of every
section agree with it on vectors that are equal up to `x = g⁻¹⁻¹ • u g x`. -/
theorem apply_eq_of_heq_of_forall_section' {B : ∀ g x, E x → E (u g x)}
    (hu : ∀ g x, u g x = g⁻¹ • x)
    (hB : ∀ g (s : ∀ x, E x) x, B g x (s x) = Φ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x))) (g : G) (x : M)
    {v : E x} {v' : E (g⁻¹⁻¹ • u g x)} (hv : v ≍ v') : B g x v = Φ g⁻¹ (u g x) v' := by
  classical
  have h := hB g (Function.update 0 x v) x
  rwa [Function.update_self, Function.update_apply_of_heq (0 : ∀ z, E z)
    (by rw [hu, inv_inv, smul_inv_smul] : x = g⁻¹⁻¹ • u g x) hv] at h

/-- Fibre maps `A g x : E(u g x) → E x` and `B g x : E x → E(u g x)` that move sections as `Φ` moves
them by `g` and by `g⁻¹` satisfy `A g x ∘ B g x = id`: `A g x` is a left inverse of `B g x`. -/
theorem apply_apply_eq_of_forall_section {A : ∀ g x, E (u g x) → E x}
    {B : ∀ g x, E x → E (u g x)}
    (hA : ∀ g (s : ∀ x, E x) x, A g x (s (u g x)) = Φ g x (s (g⁻¹ • x)))
    (hB : ∀ g (s : ∀ x, E x) x, B g x (s x) = Φ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x)))
    (g : G) (x : M) (v : E x) : A g x (B g x v) = v := by
  classical
  have h₁ := hB g (Function.update 0 x v) x
  have h₂ := hA g (fun z ↦ Φ g⁻¹ z (Function.update (0 : ∀ z, E z) x v (g⁻¹⁻¹ • z))) x
  rw [Function.update_self] at h₁
  rw [h₁, h₂, Φ.apply_inv_apply, Function.update_self]

end ForallSection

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

namespace TauCeti.IsometricBundleAction

section Inner

variable {𝕜 : Type*} [RCLike 𝕜] {M : Type*} [TopologicalSpace M] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] {G : Type*} [Group G] [MulAction G M] (Φ : IsometricBundleAction 𝕜 F E G)
  {u : G → M → M} {A : ∀ g x, E (u g x) → E x}

/-- Fibre maps `A g x : E(u g x) → E x` that move sections as the isometric action `Φ` does
preserve the inner products of the fibres, when `u g x = g⁻¹ • x`. -/
theorem inner_apply_apply_of_forall_section (hu : ∀ g x, u g x = g⁻¹ • x)
    (hA : ∀ g (s : ∀ x, E x) x, A g x (s (u g x)) = Φ g x (s (g⁻¹ • x))) (g : G) (x : M)
    (v w : E (u g x)) : inner 𝕜 (A g x v) (A g x w) = inner 𝕜 v w := by
  classical
  have key (s s' : ∀ z, E z) :
      inner 𝕜 (A g x (s (u g x))) (A g x (s' (u g x))) = inner 𝕜 (s (u g x)) (s' (u g x)) := by
    rw [hA, hA, LinearIsometry.inner_map_map, hu]
  simpa using key (Function.update 0 (u g x) v) (Function.update 0 (u g x) w)

/-- Fibre maps `A g x : E(u g x) → E x` and `B g x : E x → E(u g x)` that move sections as the
isometric action `Φ` moves them by `g` and by `g⁻¹` are adjoint to each other, when
`u g x = g⁻¹ • x`. -/
theorem inner_apply_eq_inner_apply_of_forall_section {B : ∀ g x, E x → E (u g x)}
    (hu : ∀ g x, u g x = g⁻¹ • x)
    (hA : ∀ g (s : ∀ x, E x) x, A g x (s (u g x)) = Φ g x (s (g⁻¹ • x)))
    (hB : ∀ g (s : ∀ x, E x) x, B g x (s x) = Φ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x)))
    (g : G) (x : M) (v : E (u g x)) (w : E x) :
    inner 𝕜 (A g x v) w = inner 𝕜 v (B g x w) := by
  rw [← Φ.inner_apply_apply_of_forall_section hu hA g x v (B g x w),
    Φ.apply_apply_eq_of_forall_section hA hB]

/-- The fibre maps of an isometric action on a Hermitian bundle are unitary: the adjoint of
`Φ g x : E (g⁻¹ • x) → E x` is its inverse. -/
theorem inner_apply_eq_inner_linearIsometryEquiv_symm (g : G) (x : M) (v : E (g⁻¹ • x)) (w : E x) :
    inner 𝕜 (Φ g x v) w = inner 𝕜 v ((Φ.linearIsometryEquiv g x).symm w) :=
  (Φ.linearIsometryEquiv g x).inner_map_eq_flip v w

end Inner

end TauCeti.IsometricBundleAction
