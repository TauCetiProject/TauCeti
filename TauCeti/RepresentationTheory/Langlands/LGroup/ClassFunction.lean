/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Invariant functions on a component of the L-group

Let a group `W` act on an affine group `G = Spec H` through `σ`, and let `w` be an element of `W`. A
regular function `f` on `G` gives the function `(g, w) ↦ f(g)` on the component `G × {w}` of the
L-group `G ⋊ W`. This file shows that this function is invariant under conjugation by `G`, for
points with values in every commutative algebra, exactly when `f` is a twisted class function
(`BialgHom.twistedClassFunctions`) for the automorphism by which `w` acts on `G`. The function is
then also invariant under conjugation by all `(g, w ^ n)`.

For the dual group `G` of an unramified reductive group over a local field and a Frobenius element
`w`, this describes the invariant regular functions on the Frobenius component of the L-group.

## Main results

* `TauCeti.Langlands.LGroup.mem_twistedClassFunctions_iff_forall_conj_inl`: twisted class functions
  are the functions on `G × {w}` that are invariant under conjugation by `G`.
* `TauCeti.Langlands.LGroup.apply_conj_left_of_mem_twistedClassFunctions`: they are invariant under
  conjugation by `G ⋊ ⟨w⟩`.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
-/

public section

open BialgHom CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u v w

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H}

/-- Conjugation by `g : G(K)` on the component of `w` in the L-group is twisted conjugation
`x ↦ g x w(g)⁻¹` on `G(K)`. -/
theorem _root_.WithConv.conj_inl_left {K : Type w} [CommRing K] [Algebra k K]
    (g : WithConv (H →ₐ[k] K)) (x : LGroup σ K) :
    (inl g * x * (inl g)⁻¹).left =
      g * x.left * (BialgHom.mapDomain ((σ x.right)⁻¹).asIso.hom.hom g)⁻¹ := by
  rw [← MulAut.conj_apply, SemidirectProduct.conj_inl_left, map_inv, pointsAction_apply]

/-- **Twisted class functions are the invariant functions on a component of the L-group.** A regular
function `f` on `G` is a twisted class function for the automorphism by which `w` acts exactly when
`(g, w) ↦ f(g)` is invariant under conjugation by `G`, for points with values in every commutative
`k`-algebra. -/
theorem mem_twistedClassFunctions_iff_forall_conj_inl {w : W} {f : H} :
    f ∈ twistedClassFunctions ((σ w)⁻¹).asIso.hom.hom ↔
      ∀ (A : Type u) [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A)) (x : LGroup σ A),
        x.right = w → (inl g * x * (inl g)⁻¹).left.ofConv f = x.left.ofConv f := by
  rw [mem_twistedClassFunctions_iff_forall_commRing]
  constructor
  · rintro h A _ _ g x rfl
    rw [WithConv.conj_inl_left, h]
  · intro h A _ _ g x
    have h' := h A g ⟨x, w⟩ rfl
    rwa [WithConv.conj_inl_left] at h'

/-- **Invariance under the whole L-group.** For a twisted class function `f` the function
`(g, w) ↦ f(g)` on the component of `w` is invariant under conjugation by every element of the
L-group whose `W`-coordinate is a power of `w`. If `w` generates `W`, these are all elements. -/
theorem apply_conj_left_of_mem_twistedClassFunctions {K : Type w} [CommRing K] [Algebra k K]
    {x y : LGroup σ K} (hy : y.right ∈ Subgroup.zpowers x.right) {f : H}
    (hf : f ∈ twistedClassFunctions ((σ x.right)⁻¹).asIso.hom.hom) :
    (y * x * y⁻¹).left.ofConv f = x.left.ofConv f := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hy
  -- The element `y` is `inl g * x ^ n` for some `g`, and `x ^ n` commutes with `x`.
  have hg : y * (x ^ n)⁻¹ = inl (y * (x ^ n)⁻¹).left := by
    refine (inl_left_of_right_eq_one ?_).symm
    rw [mul_right, inv_right, ← rightHom_eq_right, map_zpow, rightHom_eq_right, hn, mul_inv_cancel]
  have h : y * x * y⁻¹ = (y * (x ^ n)⁻¹) * x * (y * (x ^ n)⁻¹)⁻¹ := by
    group
  rw [h, hg, WithConv.conj_inl_left]
  exact apply_mul_mul_inv_of_mem_twistedClassFunctions hf _ _

end TauCeti.Langlands.LGroup
