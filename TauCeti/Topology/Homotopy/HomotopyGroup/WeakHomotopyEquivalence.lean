/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# Weak homotopy equivalences

A continuous map `f : X → Y` is a *weak homotopy equivalence* if it induces a bijection on path
components and a bijection `π_n(X, x) → π_n(Y, f x)` for every `n ≥ 1` and every point `x : X`
(Hatcher, *Algebraic Topology*, Section 4.1). This file defines the predicate
`ContinuousMap.IsWeakHomotopyEquivalence` on Mathlib's cubical homotopy groups and proves its
closure properties: homotopy equivalences are weak homotopy equivalences, the predicate depends
only on the homotopy class of the map, and it is closed under composition, under left and right
cancellation, and under retracts. In a commuting square whose two parallel maps are weak homotopy
equivalences, the other two maps have the same connectivity.

Whitehead's theorem, that a weak homotopy equivalence between spaces of CW type is a homotopy
equivalence, is `ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv` in
`TauCeti.AlgebraicTopology.Homotopy.Whitehead`.

## Main declarations

* `ContinuousMap.IsWeakHomotopyEquivalence`: the predicate.
* `ContinuousMap.IsWeakHomotopyEquivalence.homotopyGroupEquiv`,
  `ContinuousMap.IsWeakHomotopyEquivalence.homotopyGroupMulEquiv`: the induced bijection of homotopy
  groups, and the group isomorphism in positive degrees.
* `ContinuousMap.IsWeakHomotopyEquivalence.map_bijective`: the induced map on the homotopy group
  indexed by any finite type of cube directions is bijective.
* `ContinuousMap.joined_iff_of_injective_homotopyGroupMap`,
  `ContinuousMap.IsWeakHomotopyEquivalence.joined_iff`: injectivity on `π_0` (and in particular a
  weak homotopy equivalence) means injectivity on path components.
* `ContinuousMap.exists_joined_of_surjective_homotopyGroupMap`: surjectivity on `π_0` means
  surjectivity on path components.
* `ContinuousMap.IsWeakHomotopyEquivalence.pathConnectedSpace_iff`: a weak homotopy equivalence
  preserves and reflects path-connectedness.
* `ContinuousMap.IsWeakHomotopyEquivalence.mapOfEq_bijective`: a weak homotopy
  equivalence induces bijections of fundamental groups.
* `ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective`: on a path-connected space it
  suffices to check bijectivity on homotopy groups at a single base point.
* `ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ`: between path-connected
  spaces it suffices to check bijectivity on positive-dimensional homotopy groups at a single base
  point.
* `HomotopyGroup.map_injective_of_isEmpty_of_joined`,
  `HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined`: in degree zero, the induced map is
  injective or surjective as soon as the map is on path components.
* `ContinuousMap.isWeakHomotopyEquivalence_iff_joined`: a weak homotopy equivalence is a bijection
  on path components inducing bijections on the positive-dimensional homotopy groups.
* `ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence`: a homotopy equivalence is a weak
  homotopy equivalence.
* `ContinuousMap.isWeakHomotopyEquivalence_inclusion_preimage_val_iff`: an inclusion of subsets
  of a subspace `W` is a weak homotopy equivalence exactly when the inclusion of their preimages
  in `W` is.
* `ContinuousMap.IsWeakHomotopyEquivalence.of_homotopic`,
  `ContinuousMap.IsWeakHomotopyEquivalence.comp`,
  `ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp`,
  `ContinuousMap.IsWeakHomotopyEquivalence.of_precomp`,
  `ContinuousMap.IsWeakHomotopyEquivalence.postcomp_iff`,
  `ContinuousMap.IsWeakHomotopyEquivalence.precomp_iff`,
  `ContinuousMap.IsWeakHomotopyEquivalence.comp_comp_iff`: invariance under homotopy, composition,
  and left, right, and two-sided cancellation (two out of three).
* `ContinuousMap.IsWeakHomotopyEquivalence.of_comp_of_comp`: two out of six.
* `ContinuousMap.IsWeakHomotopyEquivalence.of_retract`: a retract of a weak homotopy equivalence is
  a weak homotopy equivalence.
* `ContinuousMap.isWeakHomotopyEquivalence_of_subsingleton_homotopyGroup`,
  `ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace`: every map between path-connected
  spaces with trivial positive-dimensional homotopy groups (in particular, between contractible
  spaces) is a weak homotopy equivalence.
* `ContinuousMap.isWeakHomotopyEquivalence_const_prodMk_id`: a slice of a product with a
  contractible space is a weak homotopy equivalence.
* `Topology.IsEmbedding.isWeakHomotopyEquivalence_codRestrict`: an embedding is a weak homotopy
  equivalence onto its image.
* `ContinuousMap.IsWeakHomotopyEquivalence.forall_surjective_map_iff_of_comp_eq`,
  `ContinuousMap.IsWeakHomotopyEquivalence.forall_injective_map_iff_of_comp_eq`: in a square
  `g ∘ i = j ∘ f` with `f` and `g` weak homotopy equivalences, `j` induces surjections
  (injections) on a homotopy group at every base point exactly when `i` does.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, the definition of weak homotopy equivalence preceding Theorem 4.5.
-/

public section

open scoped Topology Topology.Homotopy ContinuousMap
open Topology.Homotopy

namespace HomotopyGroup

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty N] {x : X} {y : Y}

/-- **Injectivity in degree zero through path components.** For an empty type `N` of cube
directions, `π_N(X, x)` is the set of path components of `X`, so the map induced by `f` is
injective when two points of `X` are joined whenever their images are. -/
theorem map_injective_of_isEmpty_of_joined (f : C(X, Y)) (hf : f x = y)
    (h : ∀ a b, Joined (f a) (f b) → Joined a b) : Function.Injective (map (N := N) f hf) := by
  intro c d hcd
  induction c using Quotient.inductionOn with | h γ => ?_
  induction d using Quotient.inductionOn with | h δ => ?_
  have := congrArg (homotopyGroupEquivZerothHomotopyOfIsEmpty N y) hcd
  rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk,
    homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk] at this
  refine (homotopyGroupEquivZerothHomotopyOfIsEmpty N x).injective ?_
  rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_mk, homotopyGroupEquivZerothHomotopyOfIsEmpty_mk]
  exact ZerothHomotopy.sound (h _ _ (Quotient.exact this)).somePath

/-- **Surjectivity in degree zero through path components.** For an empty type `N` of cube
directions, `π_N(Y, y)` is the set of path components of `Y`, so the map induced by `f` is
surjective when every point of `Y` is joined to a point of the image of `f`. -/
theorem map_surjective_of_isEmpty_of_exists_joined (f : C(X, Y)) (hf : f x = y)
    (h : ∀ b, ∃ a, Joined (f a) b) : Function.Surjective (map (N := N) f hf) := by
  intro c
  induction c using Quotient.inductionOn with | h γ => ?_
  obtain ⟨a, ha⟩ := h (γ 0)
  refine ⟨⟦(genLoopHomeoOfIsEmpty N x).symm a⟧,
    (homotopyGroupEquivZerothHomotopyOfIsEmpty N y).injective ?_⟩
  rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk,
    homotopyGroupEquivZerothHomotopyOfIsEmpty_mk, genLoopHomeoOfIsEmpty_symm_apply]
  exact ZerothHomotopy.sound ha.somePath

end HomotopyGroup

namespace ContinuousMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X, Y)} {g : C(Y, Z)}

/-- If `f : C(X, Y)` induces an injection on the zeroth homotopy set `π_N(X, a)` (for an empty
cube-direction type `N` such as `Fin 0`), then `f a` and `f b` lie in the same path component of `Y`
if and only if `a` and `b` lie in the same path component of `X`. -/
theorem joined_iff_of_injective_homotopyGroupMap {N : Type*} [IsEmpty N] (f : C(X, Y)) {a b : X}
    (h : Function.Injective (HomotopyGroup.map (N := N) f (rfl : f a = f a))) :
    Joined (f a) (f b) ↔ Joined a b := by
  refine ⟨fun hab_join ↦ ?_, fun hab_join ↦ hab_join.map f.continuous⟩
  -- `π_N(X, a)` for empty `N` is the set of path components of `X`: Mathlib's bijection
  -- `homotopyGroupEquivZerothHomotopyOfIsEmpty` sends the class of the zero-dimensional
  -- generalized loop at `c` (the constant map `I^N → X` with value `c`) to the path component of
  -- `c`. Postcomposing that loop with `f` gives the loop at `f c`.
  let φX := homotopyGroupEquivZerothHomotopyOfIsEmpty (X := X) N a
  let φY := homotopyGroupEquivZerothHomotopyOfIsEmpty (X := Y) N (f a)
  let pt (c : X) : HomotopyGroup N X a := ⟦(genLoopHomeoOfIsEmpty N a).symm c⟧
  have hφX (c : X) : φX (pt c) = ZerothHomotopy.mk c := by
    rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_mk, genLoopHomeoOfIsEmpty_symm_apply]
  have hmap (c : X) : φY (HomotopyGroup.map f rfl (pt c)) = ZerothHomotopy.mk (f c) := by
    rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk, genLoopHomeoOfIsEmpty_symm_apply]
  have hab : HomotopyGroup.map f rfl (pt a) = HomotopyGroup.map f rfl (pt b) :=
    φY.injective <| by rw [hmap, hmap]; exact ZerothHomotopy.sound hab_join.somePath
  have := congrArg φX (h hab)
  rw [hφX, hφX] at this
  exact Quotient.exact this

/-- If `f : C(X, Y)` induces a surjection on the zeroth homotopy set `π_N(X, x)` (for an empty
cube-direction type `N` such as `Fin 0`), then every point of `Y` is joined by a path to a point of
the image of `f`. This is the converse of
`HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined`. -/
theorem exists_joined_of_surjective_homotopyGroupMap {N : Type*} [IsEmpty N] (f : C(X, Y)) {x : X}
    {y : Y} (hf : f x = y) (h : Function.Surjective (HomotopyGroup.map (N := N) f hf)) (b : Y) :
    ∃ a, Joined (f a) b := by
  let φ := homotopyGroupEquivZerothHomotopyOfIsEmpty (X := Y) N y
  obtain ⟨c, hc⟩ := h (φ.symm (ZerothHomotopy.mk b))
  induction c using Quotient.inductionOn with | h γ => ?_
  have hγ := congrArg φ hc
  rw [Equiv.apply_symm_apply, homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk] at hγ
  exact ⟨γ 0, Quotient.exact hγ⟩

/-- A continuous map `f : X → Y` is a **weak homotopy equivalence** if every point of `Y` is
joined by a path to a point of the image of `f`, and `f` induces a bijection
`π_n(X, x) → π_n(Y, f x)` for every `n` and every `x : X`.

Since `π_0(X, x)` is the set of path components of `X`, the condition in degree `0` says that `f`
is injective on path components, and also surjective on them as soon as `X` is nonempty. The
field `exists_joined`, surjectivity on path components, adds to this only when `X` is empty: it
then forces `Y` to be empty as well. -/
structure IsWeakHomotopyEquivalence (f : C(X, Y)) : Prop where
  /-- Every point of the target is joined by a path to a point of the image. -/
  exists_joined (y : Y) : ∃ x, Joined (f x) y
  /-- The induced map `π_n(X, x) → π_n(Y, f x)` is bijective for every `n` and every `x`. -/
  bijective (n : ℕ) (x : X) :
    Function.Bijective (HomotopyGroup.map (N := Fin n) f (rfl : f x = f x))

namespace IsWeakHomotopyEquivalence

/-- A weak homotopy equivalence induces a bijection on the homotopy groups indexed by any finite
type of cube directions, not only on the groups `π_n` indexed by `Fin n`. -/
theorem map_bijective (hf : f.IsWeakHomotopyEquivalence) (N : Type*) [Finite N] (x : X) :
    Function.Bijective (HomotopyGroup.map (N := N) f (rfl : f x = f x)) :=
  (HomotopyGroup.bijective_map_iff_of_equiv f rfl (Finite.equivFin N)).2 (hf.bijective _ x)

/-- The bijection on homotopy groups induced by a weak homotopy equivalence. -/
noncomputable def homotopyGroupEquiv (hf : f.IsWeakHomotopyEquivalence) (N : Type*) [Finite N]
    (x : X) : HomotopyGroup N X x ≃ HomotopyGroup N Y (f x) :=
  .ofBijective (HomotopyGroup.map f rfl) (hf.map_bijective N x)

@[simp]
theorem homotopyGroupEquiv_apply (hf : f.IsWeakHomotopyEquivalence) (N : Type*) [Finite N] (x : X)
    (a : HomotopyGroup N X x) : hf.homotopyGroupEquiv N x a = HomotopyGroup.map f rfl a :=
  (rfl)

@[simp]
theorem map_homotopyGroupEquiv_symm_apply (hf : f.IsWeakHomotopyEquivalence) (N : Type*) [Finite N]
    (x : X) (b : HomotopyGroup N Y (f x)) :
    HomotopyGroup.map f rfl ((hf.homotopyGroupEquiv N x).symm b) = b :=
  (hf.homotopyGroupEquiv N x).apply_symm_apply b

@[simp]
theorem homotopyGroupEquiv_symm_map (hf : f.IsWeakHomotopyEquivalence) (N : Type*) [Finite N]
    (x : X) (a : HomotopyGroup N X x) :
    (hf.homotopyGroupEquiv N x).symm (HomotopyGroup.map f rfl a) = a :=
  (hf.homotopyGroupEquiv N x).symm_apply_apply a

/-- In positive degrees, the bijection on homotopy groups induced by a weak homotopy equivalence is
a group isomorphism. -/
noncomputable def homotopyGroupMulEquiv (hf : f.IsWeakHomotopyEquivalence) (N : Type*) [Finite N]
    [DecidableEq N] [Nonempty N] (x : X) : HomotopyGroup N X x ≃* HomotopyGroup N Y (f x) :=
  .mk' (hf.homotopyGroupEquiv N x) (HomotopyGroup.map_mul f rfl)

@[simp]
theorem homotopyGroupMulEquiv_apply (hf : f.IsWeakHomotopyEquivalence) (N : Type*) [Finite N]
    [DecidableEq N] [Nonempty N] (x : X) (a : HomotopyGroup N X x) :
    hf.homotopyGroupMulEquiv N x a = HomotopyGroup.map f rfl a :=
  (rfl)

@[simp]
theorem homotopyGroupMulEquiv_symm_apply (hf : f.IsWeakHomotopyEquivalence) (N : Type*) [Finite N]
    [DecidableEq N] [Nonempty N] (x : X) (a : HomotopyGroup N Y (f x)) :
    (hf.homotopyGroupMulEquiv N x).symm a = (hf.homotopyGroupEquiv N x).symm a :=
  (rfl)

/-- A weak homotopy equivalence is injective on path components: two points of `X` are joined by
a path exactly when their images are. -/
@[simp]
theorem joined_iff (hf : f.IsWeakHomotopyEquivalence) {a b : X} :
    Joined (f a) (f b) ↔ Joined a b :=
  f.joined_iff_of_injective_homotopyGroupMap (hf.bijective 0 a).injective

/-- **A weak homotopy equivalence preserves and reflects path-connectedness.** -/
theorem pathConnectedSpace_iff (hf : f.IsWeakHomotopyEquivalence) :
    PathConnectedSpace X ↔ PathConnectedSpace Y := by
  refine ⟨fun _ ↦ ⟨⟨f (Classical.arbitrary X)⟩, fun y y' ↦ ?_⟩, fun _ ↦ ?_⟩
  · -- Both points are joined to points of the image, which are joined to each other.
    obtain ⟨a, ha⟩ := hf.exists_joined y
    obtain ⟨b, hb⟩ := hf.exists_joined y'
    exact ha.symm.trans (((PathConnectedSpace.joined a b).map f.continuous).trans hb)
  · -- Every point of `Y` is joined to a point of the image, so `X` is nonempty.
    obtain ⟨a, -⟩ := hf.exists_joined (Classical.arbitrary Y)
    exact ⟨⟨a⟩, fun a b ↦ hf.joined_iff.1 (PathConnectedSpace.joined _ _)⟩

/-- A map homotopic to a weak homotopy equivalence is a weak homotopy equivalence. -/
theorem of_homotopic {f₀ f₁ : C(X, Y)} (hf : f₀.IsWeakHomotopyEquivalence) (h : f₀.Homotopic f₁) :
    f₁.IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨x, hx⟩ := hf.exists_joined y
    exact ⟨x, (Joined.symm ⟨h.some.evalAt x⟩).trans hx⟩
  bijective n x := by
    rw [HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy h.some]
    exact (Equiv.bijective _).comp (hf.bijective n x)

/-- The identity map is a weak homotopy equivalence. -/
protected theorem id : (ContinuousMap.id X).IsWeakHomotopyEquivalence where
  exists_joined y := ⟨y, Joined.refl y⟩
  bijective _ _ := Function.bijective_iff_has_inverse.2
    ⟨id, HomotopyGroup.map_id_apply, HomotopyGroup.map_id_apply⟩

/-- A composite of weak homotopy equivalences is a weak homotopy equivalence. -/
theorem comp (hg : g.IsWeakHomotopyEquivalence) (hf : f.IsWeakHomotopyEquivalence) :
    (g.comp f).IsWeakHomotopyEquivalence where
  exists_joined z := by
    obtain ⟨y, hy⟩ := hg.exists_joined z
    obtain ⟨x, hx⟩ := hf.exists_joined y
    exact ⟨x, (hx.map g.continuous).trans hy⟩
  bijective n x :=
    HomotopyGroup.map_comp_map g rfl f rfl ▸ (hg.bijective n (f x)).comp (hf.bijective n x)

/-- **Two out of three, left cancellation.** If `g` and `g ∘ f` are weak homotopy equivalences,
then so is `f`. -/
theorem of_postcomp (hg : g.IsWeakHomotopyEquivalence)
    (hgf : (g.comp f).IsWeakHomotopyEquivalence) : f.IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨x, hx⟩ := hgf.exists_joined (g y)
    exact ⟨x, hg.joined_iff.1 hx⟩
  bijective n x := (Function.Bijective.of_comp_iff' (hg.bijective n (f x)) _).1
    (HomotopyGroup.map_comp_map g rfl f rfl ▸ hgf.bijective n x)

/-- **Two out of three, right cancellation.** If `f` and `g ∘ f` are weak homotopy equivalences,
then so is `g`. At a point `y` of `Y`, the induced map on homotopy groups is compared, by
base-point change along a path from a point `f x` to `y` and along its image under `g`, with the
induced map at `f x`, which is bijective by cancellation on the right. -/
theorem of_precomp (hf : f.IsWeakHomotopyEquivalence)
    (hgf : (g.comp f).IsWeakHomotopyEquivalence) : g.IsWeakHomotopyEquivalence where
  exists_joined z := by
    obtain ⟨x, hx⟩ := hgf.exists_joined z
    exact ⟨f x, hx⟩
  bijective n y := by
    obtain ⟨x, ⟨γ⟩⟩ := hf.exists_joined y
    exact (g.bijective_map_iff_of_path γ).1
      ((Function.Bijective.of_comp_iff _ (hf.bijective n x)).1
        (HomotopyGroup.map_comp_map g rfl f rfl ▸ hgf.bijective n x))

/-- **Two out of three, left cancellation (`iff` form).** If `g` is a weak homotopy equivalence,
then `g ∘ f` is a weak homotopy equivalence if and only if `f` is. -/
theorem postcomp_iff (hg : g.IsWeakHomotopyEquivalence) :
    (g.comp f).IsWeakHomotopyEquivalence ↔ f.IsWeakHomotopyEquivalence :=
  ⟨hg.of_postcomp, hg.comp⟩

/-- **Two out of three, right cancellation (`iff` form).** If `f` is a weak homotopy equivalence,
then `g ∘ f` is a weak homotopy equivalence if and only if `g` is. -/
theorem precomp_iff (hf : f.IsWeakHomotopyEquivalence) :
    (g.comp f).IsWeakHomotopyEquivalence ↔ g.IsWeakHomotopyEquivalence :=
  ⟨hf.of_precomp, fun hg ↦ hg.comp hf⟩

/-- **Two out of three, two-sided cancellation.** Composing a map on both sides with weak
homotopy equivalences preserves and reflects weak homotopy equivalences. -/
theorem comp_comp_iff {W : Type*} [TopologicalSpace W] {h : C(W, X)}
    (hh : h.IsWeakHomotopyEquivalence) (hg : g.IsWeakHomotopyEquivalence) :
    (g.comp (f.comp h)).IsWeakHomotopyEquivalence ↔ f.IsWeakHomotopyEquivalence :=
  hg.postcomp_iff.trans hh.precomp_iff

/-- **Two out of six.** If `g ∘ f` and `h ∘ g` are weak homotopy equivalences, then so is the common
factor `g`. Hence so are `f`, `h` and `h ∘ g ∘ f`, by two out of three. -/
theorem of_comp_of_comp {W : Type*} [TopologicalSpace W] {h : C(Z, W)}
    (hgf : (g.comp f).IsWeakHomotopyEquivalence) (hhg : (h.comp g).IsWeakHomotopyEquivalence) :
    g.IsWeakHomotopyEquivalence where
  exists_joined z := by
    obtain ⟨x, hx⟩ := hgf.exists_joined z
    exact ⟨f x, hx⟩
  bijective n y := by
    -- As `h ∘ g` is injective on path components, `y` is joined to a point `f x`.
    obtain ⟨x, hx⟩ := hgf.exists_joined (g y)
    obtain ⟨γ⟩ : Joined (f x) y := hhg.joined_iff.1 (hx.map h.continuous)
    refine (g.bijective_map_iff_of_path γ).1 ⟨?_, ?_⟩
    · exact .of_comp (HomotopyGroup.map_comp_map h rfl g rfl ▸ (hhg.bijective n (f x)).injective)
    · exact .of_comp (HomotopyGroup.map_comp_map g rfl f rfl ▸ (hgf.bijective n x).surjective)

/-- **Retracts.** A retract of a weak homotopy equivalence is a weak homotopy equivalence: if
`f : X → Y` is a retract of `g : X' → Y'`, through `i : X → X'` and `j : Y → Y'` with retractions
`r` and `s` such that `g ∘ i = j ∘ f` and `f ∘ r = s ∘ g`, and `g` is a weak homotopy equivalence,
then so is `f`. On every homotopy group the map induced by `f` is a retract of the map induced by
`g`, and a retract of a bijection is a bijection. -/
theorem of_retract {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] {g : C(X', Y')}
    (i : C(X, X')) (r : C(X', X)) (j : C(Y, Y')) (s : C(Y', Y))
    (hri : r.comp i = ContinuousMap.id X) (hsj : s.comp j = ContinuousMap.id Y)
    (hi : g.comp i = j.comp f) (hr : f.comp r = s.comp g) (hg : g.IsWeakHomotopyEquivalence) :
    f.IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨x', hx'⟩ := hg.exists_joined (j y)
    refine ⟨r x', ?_⟩
    have h₁ : s (g x') = f (r x') := (DFunLike.congr_fun hr x').symm
    have h₂ : s (j y) = y := DFunLike.congr_fun hsj y
    simpa only [h₁, h₂] using hx'.map s.continuous
  bijective n x := by
    have hrx : r (i x) = x := DFunLike.congr_fun hri x
    have hjx : j (f x) = g (i x) := (DFunLike.congr_fun hi x).symm
    have hsx : s (g (i x)) = f x := by rw [← hjx]; exact DFunLike.congr_fun hsj (f x)
    -- The induced maps of `i`, `r`, `j` and `s` exhibit the induced map of `f` as a retract of
    -- the induced map of `g`.
    have hRI := HomotopyGroup.map_map_of_comp_eq_id (N := Fin n) r i rfl hrx hri
    have hSJ := HomotopyGroup.map_map_of_comp_eq_id (N := Fin n) s j hjx hsx hsj
    have hGI : HomotopyGroup.map g rfl ∘ HomotopyGroup.map i rfl =
        HomotopyGroup.map (N := Fin n) j hjx ∘ HomotopyGroup.map f (rfl : f x = f x) := by
      rw [HomotopyGroup.map_comp_map_of_comp_eq hi rfl rfl hjx,
        HomotopyGroup.map_comp_map_of_comp_eq rfl hjx rfl hjx]
    have hSG : HomotopyGroup.map s hsx ∘ HomotopyGroup.map g rfl =
        HomotopyGroup.map (N := Fin n) f (rfl : f x = f x) ∘ HomotopyGroup.map r hrx := by
      rw [HomotopyGroup.map_comp_map_of_comp_eq rfl hsx rfl hsx,
        HomotopyGroup.map_comp_map_of_comp_eq hr rfl hrx hsx]
    refine ⟨fun a b hab ↦ ?_, fun β ↦ ?_⟩
    · have h := congrArg (HomotopyGroup.map j hjx) hab
      rw [← Function.comp_apply (f := HomotopyGroup.map j hjx), ← hGI,
        ← Function.comp_apply (f := HomotopyGroup.map j hjx), ← hGI] at h
      have h' := congrArg (HomotopyGroup.map r hrx) ((hg.bijective n (i x)).1 h)
      rwa [hRI, hRI] at h'
    · obtain ⟨α, hα⟩ := (hg.bijective n (i x)).2 (HomotopyGroup.map j hjx β)
      refine ⟨HomotopyGroup.map r hrx α, ?_⟩
      rw [← Function.comp_apply (f := HomotopyGroup.map f _), ← hSG, Function.comp_apply, hα, hSJ]

/-- A weak homotopy equivalence induces a bijection of fundamental groups at every base point. -/
theorem mapOfEq_bijective (hf : f.IsWeakHomotopyEquivalence) {x : X} {y : Y}
    (hxy : f x = y) : Function.Bijective (FundamentalGroup.mapOfEq f hxy) := by
  subst hxy
  exact (HomotopyGroup.bijective_map_iff_bijective_mapOfEq f rfl).1 (hf.bijective 1 x)

/-! ### Squares of weak homotopy equivalences

Let `g ∘ i = j ∘ f` for maps `i : X → X'` and `j : Y → Y'`, where `f : X → Y` and `g : X' → Y'`
are weak homotopy equivalences. Then `i` and `j` have the same connectivity: each of the
following properties holds for `i` exactly when it holds for `j`. Every point of the target is
joined by a path to a point of the image, and the induced map on a given homotopy group is
surjective, or injective, at every base point. -/

section Square

variable {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] {g : C(X', Y')}
  {i : C(X, X')} {j : C(Y, Y')}

/-- In a square `g ∘ i = j ∘ f` whose maps `f` and `g` are weak homotopy equivalences, every point
of `Y'` is joined to a point of the image of `j` exactly when every point of `X'` is joined to a
point of the image of `i`. -/
theorem forall_exists_joined_iff_of_comp_eq (hf : f.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hi : g.comp i = j.comp f) :
    (∀ y', ∃ y, Joined (j y) y') ↔ ∀ x', ∃ x, Joined (i x) x' := by
  have hgi (x : X) : g (i x) = j (f x) := DFunLike.congr_fun hi x
  refine ⟨fun h x' ↦ ?_, fun h y' ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (g x')
    obtain ⟨x, hx⟩ := hf.exists_joined y
    refine ⟨x, hg.joined_iff.1 ?_⟩
    rw [hgi]
    exact (hx.map j.continuous).trans hy
  · obtain ⟨x', hx'⟩ := hg.exists_joined y'
    obtain ⟨x, hx⟩ := h x'
    refine ⟨f x, ?_⟩
    rw [← hgi]
    exact (hx.map g.continuous).trans hx'

/-- In a square `g ∘ i = j ∘ f` whose maps `f` and `g` are weak homotopy equivalences, the map
`π_N(Y, f x) → π_N(Y', j (f x))` induced by `j` is surjective exactly when the map
`π_N(X, x) → π_N(X', i x)` induced by `i` is. -/
theorem surjective_map_iff_of_comp_eq (hf : f.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hi : g.comp i = j.comp f) (N : Type*) [Finite N]
    (x : X) :
    Function.Surjective (HomotopyGroup.map (N := N) j (rfl : j (f x) = j (f x))) ↔
      Function.Surjective (HomotopyGroup.map (N := N) i (rfl : i x = i x)) := by
  have hjx : j (f x) = g (i x) := (DFunLike.congr_fun hi x).symm
  have hsq : HomotopyGroup.map (N := N) g rfl ∘ HomotopyGroup.map i rfl =
      HomotopyGroup.map j hjx ∘ HomotopyGroup.map f (rfl : f x = f x) := by
    rw [HomotopyGroup.map_comp_map_of_comp_eq hi rfl rfl hjx,
      HomotopyGroup.map_comp_map_of_comp_eq rfl hjx rfl hjx]
  -- The map induced by `j` lands in `π_N(Y', g (i x))` once composed along the square.
  rw [← HomotopyGroup.surjective_map_congr (rfl : j = j) hjx rfl,
    ← Function.Surjective.of_comp_iff _ (hf.map_bijective N x).surjective, ← hsq,
    Function.Surjective.of_comp_iff' (hg.map_bijective N (i x))]

/-- In a square `g ∘ i = j ∘ f` whose maps `f` and `g` are weak homotopy equivalences, the map
`π_N(Y, f x) → π_N(Y', j (f x))` induced by `j` is injective exactly when the map
`π_N(X, x) → π_N(X', i x)` induced by `i` is. -/
theorem injective_map_iff_of_comp_eq (hf : f.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hi : g.comp i = j.comp f) (N : Type*) [Finite N]
    (x : X) :
    Function.Injective (HomotopyGroup.map (N := N) j (rfl : j (f x) = j (f x))) ↔
      Function.Injective (HomotopyGroup.map (N := N) i (rfl : i x = i x)) := by
  have hjx : j (f x) = g (i x) := (DFunLike.congr_fun hi x).symm
  have hsq : HomotopyGroup.map (N := N) g rfl ∘ HomotopyGroup.map i rfl =
      HomotopyGroup.map j hjx ∘ HomotopyGroup.map f (rfl : f x = f x) := by
    rw [HomotopyGroup.map_comp_map_of_comp_eq hi rfl rfl hjx,
      HomotopyGroup.map_comp_map_of_comp_eq rfl hjx rfl hjx]
  -- The map induced by `j` lands in `π_N(Y', g (i x))` once composed along the square.
  rw [← HomotopyGroup.injective_map_congr (rfl : j = j) hjx rfl,
    ← Function.Injective.of_comp_iff' _ (hf.map_bijective N x), ← hsq,
    Function.Injective.of_comp_iff (hg.map_bijective N (i x)).injective]

/-- In a square `g ∘ i = j ∘ f` whose maps `f` and `g` are weak homotopy equivalences, `j` induces
surjections `π_N(Y, y) → π_N(Y', j y)` at every point `y` exactly when `i` induces surjections
`π_N(X, x) → π_N(X', i x)` at every point `x`. -/
theorem forall_surjective_map_iff_of_comp_eq (hf : f.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hi : g.comp i = j.comp f) (N : Type*) [Finite N] :
    (∀ y, Function.Surjective (HomotopyGroup.map (N := N) j (rfl : j y = j y))) ↔
      ∀ x, Function.Surjective (HomotopyGroup.map (N := N) i (rfl : i x = i x)) := by
  refine ⟨fun h x ↦ (hf.surjective_map_iff_of_comp_eq hg hi N x).1 (h (f x)), fun h y ↦ ?_⟩
  -- Move the base point along a path from a point of the image of `f`.
  obtain ⟨x, ⟨γ⟩⟩ := hf.exists_joined y
  exact (j.surjective_map_iff_of_path γ).1
    ((hf.surjective_map_iff_of_comp_eq hg hi N x).2 (h x))

/-- In a square `g ∘ i = j ∘ f` whose maps `f` and `g` are weak homotopy equivalences, `j` induces
injections `π_N(Y, y) → π_N(Y', j y)` at every point `y` exactly when `i` induces injections
`π_N(X, x) → π_N(X', i x)` at every point `x`. -/
theorem forall_injective_map_iff_of_comp_eq (hf : f.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hi : g.comp i = j.comp f) (N : Type*) [Finite N] :
    (∀ y, Function.Injective (HomotopyGroup.map (N := N) j (rfl : j y = j y))) ↔
      ∀ x, Function.Injective (HomotopyGroup.map (N := N) i (rfl : i x = i x)) := by
  refine ⟨fun h x ↦ (hf.injective_map_iff_of_comp_eq hg hi N x).1 (h (f x)), fun h y ↦ ?_⟩
  -- Move the base point along a path from a point of the image of `f`.
  obtain ⟨x, ⟨γ⟩⟩ := hf.exists_joined y
  exact (j.injective_map_iff_of_path γ).1
    ((hf.injective_map_iff_of_comp_eq hg hi N x).2 (h x))

end Square

end IsWeakHomotopyEquivalence

/-- **On a path-connected space, weak homotopy equivalences can be detected at one point.** A
map out of a path-connected space is a weak homotopy equivalence exactly when it induces a
bijection `π_n(X, x) → π_n(Y, f x)` for every `n` at a single base point `x`. In degree `0` this
says that `Y` is path-connected as well. -/
theorem isWeakHomotopyEquivalence_iff_forall_bijective [PathConnectedSpace X] (x : X) :
    f.IsWeakHomotopyEquivalence ↔
      ∀ n, Function.Bijective (HomotopyGroup.map (N := Fin n) f (rfl : f x = f x)) := by
  refine ⟨fun hf n ↦ hf.bijective n x, fun h ↦
    ⟨f.exists_joined_of_surjective_homotopyGroupMap rfl (h 0).surjective, fun n x' ↦ ?_⟩⟩
  exact (f.bijective_map_iff_of_path (PathConnectedSpace.somePath x x')).1 (h n)

/-- **Between path-connected spaces, weak homotopy equivalences can be detected in positive
degrees at one point.** A map between path-connected spaces sending `x` to `y` is a weak homotopy
equivalence as soon as it induces a bijection `π_(n+1)(X, x) → π_(n+1)(Y, y)` for every `n`. -/
theorem isWeakHomotopyEquivalence_of_forall_bijective_succ [PathConnectedSpace X]
    [PathConnectedSpace Y] {x : X} {y : Y} (hf : f x = y)
    (h : ∀ n, Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) f hf)) :
    f.IsWeakHomotopyEquivalence := by
  subst hf
  refine (isWeakHomotopyEquivalence_iff_forall_bijective x).2 fun n ↦ ?_
  rcases n with _ | n
  · -- Degree zero: both homotopy sets are trivial.
    have := (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) x).1
      inferInstance
    have := (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) (f x)).1
      inferInstance
    exact Function.bijective_of_subsingleton' _
  · exact h n

/-- **Weak homotopy equivalences through path components.** A map is a weak homotopy equivalence
exactly when it induces a bijection on path components, that is, every point of `Y` is joined to a
point of the image and two points of `X` are joined when their images are, and a bijection
`π_(n+1)(X, x) → π_(n+1)(Y, f x)` for every `n` and every point `x`. -/
theorem isWeakHomotopyEquivalence_iff_joined :
    f.IsWeakHomotopyEquivalence ↔ (∀ y, ∃ x, Joined (f x) y) ∧
      (∀ a b, Joined (f a) (f b) → Joined a b) ∧
      ∀ n x, Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) f (rfl : f x = f x)) := by
  refine ⟨fun hf ↦ ⟨hf.exists_joined, fun _ _ ↦ hf.joined_iff.1, fun n x ↦ hf.bijective _ x⟩,
    fun ⟨hsurj, hinj, hpos⟩ ↦ ⟨hsurj, fun n x ↦ ?_⟩⟩
  cases n with
  | succ n => exact hpos n x
  | zero =>
    exact ⟨HomotopyGroup.map_injective_of_isEmpty_of_joined f rfl hinj,
      HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined f rfl hsurj⟩

/-- **A homotopy equivalence is a weak homotopy equivalence.** -/
theorem HomotopyEquiv.isWeakHomotopyEquivalence (e : X ≃ₕ Y) :
    e.toFun.IsWeakHomotopyEquivalence where
  exists_joined y := ⟨e.invFun y, ⟨e.right_inv.some.evalAt y⟩⟩
  bijective _ x := HomotopyGroup.map_bijective_of_homotopyEquiv e x

/-- **Inclusions read in a subspace.** Let `S ⊆ T` be subsets of `X` lying in a subspace `W`. The
inclusion `S ⊆ T` is a weak homotopy equivalence exactly when the inclusion of their preimages in
`W` is: the two inclusions are identified by the homeomorphisms between the preimages in `W` and
the subsets themselves. -/
theorem isWeakHomotopyEquivalence_inclusion_preimage_val_iff {W S T : Set X} (hT : T ⊆ W)
    (hST : S ⊆ T) :
    (inclusion (Set.preimage_mono hST :
      (Subtype.val ⁻¹' S : Set W) ⊆ Subtype.val ⁻¹' T)).IsWeakHomotopyEquivalence ↔
      (inclusion hST).IsWeakHomotopyEquivalence := by
  let eS := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    ((hST.trans hT).trans (Subtype.range_coe (s := W)).ge)
  let eT := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (hT.trans (Subtype.range_coe (s := W)).ge)
  have heq : eT.toHomotopyEquiv.toFun.comp (inclusion (Set.preimage_mono hST)) =
      (inclusion hST).comp eS.toHomotopyEquiv.toFun := by
    ext
    simp [eS, eT]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact IsWeakHomotopyEquivalence.of_precomp eS.toHomotopyEquiv.isWeakHomotopyEquivalence
      (heq ▸ eT.toHomotopyEquiv.isWeakHomotopyEquivalence.comp h)
  · exact IsWeakHomotopyEquivalence.of_postcomp eT.toHomotopyEquiv.isWeakHomotopyEquivalence
      (heq ▸ h.comp eS.toHomotopyEquiv.isWeakHomotopyEquivalence)

/-- **Every map between path-connected spaces with trivial positive-dimensional homotopy groups is a
weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_of_subsingleton_homotopyGroup [PathConnectedSpace X]
    [PathConnectedSpace Y] [∀ n x, Subsingleton (HomotopyGroup (Fin (n + 1)) X x)]
    [∀ n y, Subsingleton (HomotopyGroup (Fin (n + 1)) Y y)] (f : C(X, Y)) :
    f.IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_iff_joined.2
    ⟨fun y ↦ ⟨Classical.arbitrary X, PathConnectedSpace.joined _ y⟩,
      fun a b _ ↦ PathConnectedSpace.joined a b,
      fun _ _ ↦ Function.bijective_of_subsingleton' _⟩

/-- **A map between contractible spaces is a weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_of_contractibleSpace [ContractibleSpace X] [ContractibleSpace Y]
    (f : C(X, Y)) : f.IsWeakHomotopyEquivalence :=
  f.isWeakHomotopyEquivalence_of_subsingleton_homotopyGroup

/-- If `X` is contractible, the slice `y ↦ (x, y) : Y → X × Y` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_const_prodMk_id [ContractibleSpace X] (x : X) :
    ((const Y x).prodMk (.id Y)).IsWeakHomotopyEquivalence := by
  convert ((HomotopyEquiv.prodContractibleAt Y x).trans
    (Homeomorph.prodComm Y X).toHomotopyEquiv).isWeakHomotopyEquivalence using 1
  ext : 1
  simp

end ContinuousMap

/-- **A homeomorphism is a weak homotopy equivalence.** -/
theorem Homeomorph.isWeakHomotopyEquivalence {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    e.toContinuousMap.IsWeakHomotopyEquivalence := by
  convert e.toHomotopyEquiv.isWeakHomotopyEquivalence using 1
  ext : 1; rfl

/-- Composing a continuous map on both sides with homeomorphisms preserves and reflects weak
homotopy equivalences. -/
theorem Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (eX : X' ≃ₜ X) (eY : Y ≃ₜ Y') (f : C(X, Y)) :
    (eY.toContinuousMap.comp (f.comp eX.toContinuousMap)).IsWeakHomotopyEquivalence ↔
      f.IsWeakHomotopyEquivalence :=
  eX.isWeakHomotopyEquivalence.comp_comp_iff eY.isWeakHomotopyEquivalence

/-- An embedding with image `U` is a weak homotopy equivalence onto `U`. -/
theorem Topology.IsEmbedding.isWeakHomotopyEquivalence_codRestrict {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : IsEmbedding f) {U : Set Y}
    (hU : Set.range f = U) (h : ∀ x, f x ∈ U) :
    (f.codRestrict U h).IsWeakHomotopyEquivalence := by
  subst hU
  convert hf.toHomeomorph.isWeakHomotopyEquivalence using 1
  ext x
  simp
