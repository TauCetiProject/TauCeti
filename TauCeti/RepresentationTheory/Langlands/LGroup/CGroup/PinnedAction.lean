/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TwoWeylSign
public import TauCeti.RepresentationTheory.Langlands.LGroup.CGroup.Splitting

/-!
# The C-group of a pinned dual group

Let `P` be a root datum with a base, let `G'` be a pinned group with the dual root datum `P.flip`,
and let `W` act on `G'` by a lift of the dual of an action on the based root datum `P`. For
example, `P` is the root datum of a connected reductive group over a field, `G'` is its dual group
over the coefficient field, and `W` is the absolute Galois group or the Weil group. The sum `2ρ` of
the positive roots of `P` is a cocharacter of the torus of `G'`, and its restriction `μ₂ → G'` is
central and fixed by `W`. This file specializes the general C-group to this homomorphism, which is
the case considered by Buzzard and Gee.

Since `μ₂ → G'` extends to the cocharacter `2ρ`, the homomorphism `d` from the C-group to `Kˣ` has a
canonical section, `z² ↦ [((2ρ)(z), z)]`, which commutes with `W`. In general it is not central.
A twisting element `θ` gives the central cocharacter `2ρ - 2θ`, and with it an isomorphism of the
C-group with the product of the L-group and `Kˣ`, `[(g, z)] ↦ (g (2θ - 2ρ)(z), z²)`. If there are no
roots, so that `G'` is a torus, then `θ = 0` is a twisting element and the isomorphism is
`[(t, z)] ↦ (t, z²)`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.CGroup`: the C-group of a pinned dual group.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.CGroup.canonicalSplitting`: the canonical
  section of `d`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.CGroup.prodMulEquiv`: the isomorphism given by a
  twisting element.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.CGroup.d_canonicalSplitting`: the canonical
  section is a section of `d`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.CGroup.prod_d_rightHom_surjective`: the C-group
  maps onto `Kˣ × W`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.CGroup.prodMulEquiv_symm_mk`: the values of the
  isomorphism given by a twisting element.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §§5.2–5.3.
-/

public section

noncomputable section

open SemidirectProduct WithConv TauCeti.CommHopfAlgCat TauCeti.Langlands

namespace TauCeti.SplitMaximalTorus.RootModel.PinnedAction

universe u v

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r}
  {N : p.torus.RootModel p.borel b.flip} {W : Type*} [Group W] {a : W →* b.basedAut}
  (L : N.PinnedAction (b.dualGaloisAction a)) (K : Type v) [CommRing K] [Algebra k K]

/-- **The C-group of a pinned dual group** `G'` with a lift of the dual action of `W`: the group
`((G' × 𝔾ₘ) / μ₂)(K) ⋊ W`, where `μ₂ → G'` is the restriction of the cocharacter `2ρ`. -/
abbrev CGroup : Type _ :=
  Langlands.CGroup N.isCentralPoint_twoWeylSign_of_pinning L.coordinate
    L.twoWeylSign_comp_coordinate K

namespace CGroup

/-- **The canonical splitting `Kˣ → ^CG` of `d`, given by the cocharacter `2ρ`.** It sends `z²` to
`[((2ρ)(z), z)]`. -/
def canonicalSplitting : Kˣ →* L.CGroup K :=
  Langlands.CGroup.ofCocharacter _ _ _ (N.twoWeylSign_def).symm K

/-- The definition of `canonicalSplitting`: the splitting given by the cocharacter `2ρ`. -/
theorem canonicalSplitting_def : canonicalSplitting L K =
    Langlands.CGroup.ofCocharacter _ _ _ (N.twoWeylSign_def).symm K :=
  (rfl)

/-- The canonical splitting sends `z²` to `[((2ρ)(z), z)]`. -/
@[simp]
theorem canonicalSplitting_sq (z : Kˣ) : canonicalSplitting L K (z ^ 2) =
    Langlands.CGroup.mk _ _ _ K (N.cocharacterPoints (twoWeylVector P b) z, z) := by
  rw [canonicalSplitting_def, Langlands.CGroup.ofCocharacter_sq, pointsHom_cocharacter]

/-- The canonical splitting is a section of `d`. -/
@[simp]
theorem d_canonicalSplitting (u : Kˣ) :
    Langlands.CGroup.d _ _ _ K (canonicalSplitting L K u) = u := by
  rw [canonicalSplitting_def, Langlands.CGroup.d_ofCocharacter]

/-- The values of the canonical splitting have trivial image in `W`. -/
@[simp]
theorem canonicalSplitting_right (u : Kˣ) : (canonicalSplitting L K u).right = 1 := by
  rw [canonicalSplitting_def, Langlands.CGroup.ofCocharacter_right]

/-- The canonical splitting commutes with `W`. -/
theorem commute_inr_canonicalSplitting (w : W) (u : Kˣ) :
    Commute (inr w) (canonicalSplitting L K u) := by
  rw [canonicalSplitting_def]
  exact Langlands.CGroup.commute_inr_ofCocharacter _ _ _ _ K
    (L.cocharacter_twoWeylVector_comp_coordinate w) u

/-- The canonical splitting is continuous. -/
theorem continuous_canonicalSplitting [TopologicalSpace K] [IsTopologicalSemiring K]
    [TopologicalSpace W] : Continuous (canonicalSplitting L K) := by
  rw [canonicalSplitting_def]
  exact Langlands.CGroup.continuous_ofCocharacter ..

variable {K} in
/-- The canonical splitting is compatible with a change of coefficients. -/
@[simp]
theorem mapValue_canonicalSplitting {K' : Type*} [CommRing K'] [Algebra k K'] (φ : K →ₐ[k] K')
    (u : Kˣ) : LGroup.mapValue _ φ (canonicalSplitting L K u) =
      canonicalSplitting L K' (Units.map (φ : K →* K') u) := by
  rw [canonicalSplitting_def, canonicalSplitting_def, Langlands.CGroup.mapValue_ofCocharacter]

/-- **The C-group of a pinned dual group maps onto `Kˣ × W`**, for every `k`-algebra `K`. -/
theorem prod_d_rightHom_surjective : Function.Surjective
    ((Langlands.CGroup.d N.isCentralPoint_twoWeylSign_of_pinning L.coordinate
      L.twoWeylSign_comp_coordinate K).prod rightHom) :=
  Langlands.CGroup.prod_d_rightHom_surjective _ _ _ (N.twoWeylSign_def).symm K

/-! ### Twisting elements -/

variable {θ : X} (hθ : b.IsTwistingElement (b.basedAut.subtype.comp a) θ)

/-- **A twisting element `θ` identifies the C-group with the product of the L-group and `Kˣ`.** The
isomorphism is given by the central cocharacter `2ρ - 2θ` of the dual group. -/
abbrev prodMulEquiv : LGroup L.coordinate K × Kˣ ≃* L.CGroup K :=
  Langlands.CGroup.prodMulEquiv _ _ _
    (N.restrictRootsOfUnity_cocharacter_twoWeylVector_sub θ) K
    (L.isTwistingElement_iff.mp hθ).1 (L.isTwistingElement_iff.mp hθ).2

/-- The inverse of the isomorphism given by a twisting element `θ` sends `[(g, z)]` to
`(g (2θ - 2ρ)(z), z²)`. -/
theorem prodMulEquiv_symm_mk (x : WithConv (H →ₐ[k] K) × Kˣ) :
    (prodMulEquiv L K hθ).symm (Langlands.CGroup.mk _ _ _ K x) =
      (inl (x.1 * N.cocharacterPoints (2 • θ - twoWeylVector P b) x.2),
        x.2 ^ 2) := by
  rw [Langlands.CGroup.prodMulEquiv_symm_mk, pointsHom_cocharacter, ← neg_sub,
    N.cocharacterPoints_apply, N.cocharacterPoints_apply, RootPairing.cocharacterHom_neg, inv_apply,
    map_inv, inv_inv]

/-- For a torus, the C-group is the product of the L-group and `Kˣ`, by `[(t, z)] ↦ (t, z²)`. -/
theorem prodMulEquiv_symm_mk_of_isEmpty [IsEmpty ι] (x : WithConv (H →ₐ[k] K) × Kˣ) :
    (prodMulEquiv L K (θ := 0)
      (RootPairing.Base.isTwistingElement_iff_of_isEmpty.mpr fun _ ↦ smul_zero _)).symm
        (Langlands.CGroup.mk _ _ _ K x) = (inl x.1, x.2 ^ 2) := by
  simp [N.cocharacterPoints_apply]

end CGroup

end TauCeti.SplitMaximalTorus.RootModel.PinnedAction
