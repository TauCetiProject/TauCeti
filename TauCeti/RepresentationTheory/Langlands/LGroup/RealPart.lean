/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic

/-!
# Real parts of elements of the L-group

Let a group `W` act on an affine group `G = Spec H` over `k` through a finite group `Q`. The L-group
`G(k) ⋊ W` is not an algebraic group, so the real part of an element `x` along a torus of `G` is
defined through the finite form `G ⋊ Q`: it is the real part of the image of `x` in the `k`-points
of `G ⋊ Q`. It is computed by the points `(x ^ n).left` of `G`, for the `n ≠ 0` such that `x ^ n`
has trivial component in `Q`. So it does not depend on `Q`.

## Main results

* `TauCeti.Langlands.LGroup.hasRealPart_toFiniteForm_iff`: the real part of an element of the
  L-group, in terms of a point of `G`.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W]
  {σ : W →* Aut H} {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q}
  (hρ : ρ.comp η = σ) {X : Type*} [Group X] {π : H →ₐc[k] MonoidAlgebra k X} {ι : k →+* ℂ} {q : ℝ}
  {x : LGroup σ k}

/-- **The real part of an element of an L-group.** Let `x ^ n` have trivial component in the finite
quotient `Q` of `W`, with `n ≠ 0`. Then the image of `x` in the finite form `G ⋊ Q` has real part
`ν` along a torus of `G` exactly when the point `(x ^ n).left` of `G` has real part `n ν`. -/
theorem hasRealPart_toFiniteForm_iff {n : ℕ} (hn : n ≠ 0) (hx : η x.right ^ n = 1)
    {ν : Additive X →+ ℝ} :
    HasRealPart ι q (π.comp (ConstantGroup.action ρ).coordinateInl.hom) (toFiniteForm hρ x) ν ↔
      HasRealPart ι q π (x ^ n).left (n • ν) := by
  have hr : η (x ^ n).right = 1 := by
    rw [← rightHom_eq_right, map_pow, rightHom_eq_right, map_pow, hx]
  rw [← hasRealPart_pow_iff hn, ← map_pow, toFiniteForm_of_map_right_eq_one hρ hr,
    hasRealPart_comp_mapDomain_iff ι q π (BialgHom.mapDomain_injective_of_surjective _
      (ConstantGroup.action ρ).coordinateInl_surjective)]

end TauCeti.Langlands.LGroup
