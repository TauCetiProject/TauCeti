/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.PinnedAction
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.RepresentationTheory.Langlands.LGroup.PinnedAction

/-!
# The L-group of a reductive group

Let `G` be a reductive group over a field `k` with an absolute root datum `D`, and let a pinned
split reductive group `G^∨` over a field `K` of characteristic zero realize the dual based root
datum. Let `W` be a group with a homomorphism `f : W → Γ_k` to the absolute Galois group of `k`.
Then `W` acts on `G^∨` by the lift `TauCeti.AbsoluteRootData.dualGroupAction` of its action on the
dual based root datum, and the L-group of `G` is the semidirect product `G^∨(A) ⋊ W` for a
commutative `K`-algebra `A` of coefficients.

For `W = Γ_k` and the identity this is the Galois form of the L-group. For the Weil group of a local
or global field `k` and its homomorphism to `Γ_k` it is the Weil form.

If `W` is a topological group and `f` is continuous, the L-group is a topological group for every
topological ring of coefficients.
It is the direct product of `G^∨(A)` and `W`, compatibly with the topologies, if `W` acts trivially
on the based root datum of `G`, for example if `G` is split. Conversely, if `A` is not the zero
ring, then an element `w` of `W` commutes with `G^∨(A)` only if it acts trivially on the based root
datum.

## Main definitions

* `TauCeti.AbsoluteRootData.LGroup`: the L-group of a reductive group.
* `TauCeti.AbsoluteRootData.lGroupMap`: the homomorphism of L-groups given by a homomorphism of
  groups over `Γ_k`, for example from the Weil form to the Galois form.
* `TauCeti.AbsoluteRootData.lGroupContinuousMulEquivProd`: the L-group is a direct product if the
  action on the based root datum is trivial.

## Main results

* `TauCeti.AbsoluteRootData.isTopologicalGroup_lGroup`: the L-group is a topological group if `W`
  is one and `f` is continuous.
* `TauCeti.AbsoluteRootData.lGroupMap_injective` and `TauCeti.AbsoluteRootData.range_lGroupMap`:
  injectivity and image of the homomorphism of L-groups given by a homomorphism `W' → W`.
* `TauCeti.AbsoluteRootData.lGroupMap_pointsAction_eq_conj`: the homomorphisms of L-groups given by
  two homomorphisms `W' → W` that are conjugate by an element of `W`.
* `TauCeti.AbsoluteRootData.forall_commute_inl_inr_iff`: the elements of `W` which commute with the
  points of the dual group.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.AbsoluteRootData

universe u v

variable {k : Type v} [Field k] {G : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y)
  {K : Type u} [Field K] [CharZero K] {H : _root_.CommHopfAlgCat.{u} K} [Algebra.Smooth K H]
  {r : ℕ} {p : Pinning K H r} (N : p.torus.RootModel p.borel D.base.flip)
  {W W' : Type*} [Group W] [Group W'] (f : W →* Field.absoluteGaloisGroup k)
  (A : Type*) [CommRing A] [Algebra K A]

/-- **The L-group of a reductive group** `G` over `k`: the semidirect product `G^∨(A) ⋊ W` of the
points of the dual group and a group `W` over the absolute Galois group of `k`. The dual group is a
pinned group over a field of characteristic zero with a root model `N` for the dual of the absolute
based root datum `D` of `G`. The identity of the absolute Galois group gives the Galois form, and
the homomorphism from the Weil group gives the Weil form. -/
abbrev LGroup : Type _ :=
  Langlands.LGroup (D.dualGroupAction N f).coordinate A

/-- **Functoriality of the L-group in `W`**: a homomorphism `g : W' → W` over the absolute Galois
group gives the homomorphism `(x, w) ↦ (x, g w)` of L-groups. If `f` is the identity of the absolute
Galois group, then this is the homomorphism from the Weil form to the Galois form. -/
abbrev lGroupMap {f : W →* Field.absoluteGaloisGroup k} {f' : W' →* Field.absoluteGaloisGroup k}
    (g : W' →* W) (hg : f.comp g = f') : D.LGroup N f' A →* D.LGroup N f A :=
  Langlands.LGroup.map (𝟙 H) g (fun w ↦ by subst hg; simp) A

variable {f' : W' →* Field.absoluteGaloisGroup k} {g : W' →* W}

/-- The homomorphism of L-groups given by an injective homomorphism `W' → W` is injective. -/
theorem lGroupMap_injective (hg : f.comp g = f') (h : Function.Injective g) :
    Function.Injective (D.lGroupMap N A g hg) :=
  Langlands.LGroup.map_injective _ _ _ A (fun _ _ h ↦ by simpa using h) h

/-- The image of the homomorphism of L-groups given by a homomorphism `W' → W` is the inverse image
of the image of `W'` in `W`. -/
theorem range_lGroupMap (hg : f.comp g = f') :
    (D.lGroupMap N A g hg).range = g.range.comap rightHom :=
  Subgroup.ext fun y ↦ (Langlands.LGroup.mem_range_map_iff _ _ _ A).trans <|
    and_iff_right ⟨y.left, by simp⟩

/-- **Conjugate homomorphisms `W' → W`.** If `g₂` is the conjugate of `g₁` by an element `z` of `W`,
then the homomorphism of L-groups for `g₂` maps `(z(x), w)` to the conjugate by `z` of the image of
`(x, w)` under the homomorphism for `g₁`. -/
theorem lGroupMap_pointsAction_eq_conj {f : W →* Field.absoluteGaloisGroup k}
    {f₁ f₂ : W' →* Field.absoluteGaloisGroup k} {g₁ g₂ : W' →* W} (hg₁ : f.comp g₁ = f₁)
    (hg₂ : f.comp g₂ = f₂) (z : W) (h : ∀ w, g₂ w = z * g₁ w * z⁻¹) (x : WithConv (H →ₐ[K] A))
    (w : W') :
    D.lGroupMap N A g₂ hg₂
        ⟨CommHopfAlgCat.pointsAction (D.dualGroupAction N f).coordinate A z x, w⟩ =
      inr z * D.lGroupMap N A g₁ hg₁ ⟨x, w⟩ * (inr z)⁻¹ :=
  Langlands.LGroup.map_pointsAction_eq_conj A _ _ z h x w

section Topology

variable [TopologicalSpace W] [TopologicalSpace A] {f}

/-- **The L-group of a reductive group is a topological group** if `W` is a topological group and
`W → Γ_k` is continuous. -/
theorem isTopologicalGroup_lGroup [IsTopologicalGroup W] [IsTopologicalSemiring A]
    (hf : Continuous f) : IsTopologicalGroup (D.LGroup N f A) :=
  Langlands.LGroup.isTopologicalGroup (D.isOpen_ker_pinnedAction_coordinate _ hf) A

/-- The Galois form of the L-group is a topological group. -/
instance [IsTopologicalSemiring A] : IsTopologicalGroup (D.LGroup N (.id _) A) :=
  D.isTopologicalGroup_lGroup N A continuous_id

/-- **The L-group is the direct product `G^∨(A) × W`** if `W` acts trivially on the based root datum
of `G`, for example if `G` is split. -/
def lGroupContinuousMulEquivProd (h : D.galoisAction.comp f = 1) :
    D.LGroup N f A ≃ₜ* WithConv (H →ₐ[K] A) × W :=
  continuousMulEquivProd <| by
    rw [(D.pinnedAction_coordinate_eq_one_iff _).mpr h, CommHopfAlgCat.pointsAction_one]

@[simp]
theorem lGroupContinuousMulEquivProd_apply (h : D.galoisAction.comp f = 1) (x : D.LGroup N f A) :
    D.lGroupContinuousMulEquivProd N A h x = (x.left, x.right) :=
  continuousMulEquivProd_apply _ x

@[simp]
theorem lGroupContinuousMulEquivProd_symm_apply (h : D.galoisAction.comp f = 1)
    (x : WithConv (H →ₐ[K] A) × W) :
    (D.lGroupContinuousMulEquivProd N A h).symm x = ⟨x.1, x.2⟩ :=
  continuousMulEquivProd_symm_apply _ x

end Topology

variable {A} in
/-- **An element `w` of `W` commutes with the points of the dual group exactly when it acts
trivially on the based root datum of `G`**, for points in a nonzero ring. So the two factors of the
L-group do not commute if `W` acts nontrivially, as for a quasi-split unitary group. -/
theorem forall_commute_inl_inr_iff [Nontrivial A] {w : W} :
    (∀ x, Commute (inl x : D.LGroup N f A) (inr w)) ↔ D.galoisAction (f w) = 1 := by
  rw [Langlands.LGroup.forall_commute_inl_inr_iff_of_pinnedAction _
      (Units.exponent_eq_zero_of_algebra K), ← MonoidHom.mem_ker,
    ← (D.dualGroupAction N f).ker_coordinate, D.ker_pinnedAction_coordinate_eq_comap,
    Subgroup.mem_comap, MonoidHom.mem_ker]

end TauCeti.AbsoluteRootData
