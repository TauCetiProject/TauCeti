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
import TauCeti.GroupTheory.SemidirectProduct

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

If `f` is continuous, the L-group is a topological group for every topological ring of coefficients.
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

* `TauCeti.AbsoluteRootData.isTopologicalGroup_lGroup`: the L-group is a topological group.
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
  {K : Type u} [Field K] [CharZero K] {H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H]
  [Algebra.Smooth K H] {r : ℕ} {p : Pinning K H r} (N : p.torus.RootModel p.borel D.base.flip)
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

section Topology

variable [TopologicalSpace W] [TopologicalSpace A] {f}

/-- **The L-group of a reductive group is a topological group** if `W → Γ_k` is continuous. -/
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
  have hker : w ∈ (D.dualGroupAction N f).coordinate.ker ↔ D.galoisAction (f w) = 1 := by
    rw [D.ker_pinnedAction_coordinate_eq_comap, Subgroup.mem_comap, MonoidHom.mem_ker]
  refine ⟨fun h ↦ ?_, fun h ↦ Langlands.LGroup.commute_inl_inr_of_mem_ker (hker.mpr h)⟩
  -- The points in the infinite field `K` embed into the points in `A`, and they detect the action.
  rw [← hker, (D.dualGroupAction N f).ker_coordinate, ← PinnedAction.ker_pointsAction_coordinate
    (D.dualGroupAction N f) K, MonoidHom.mem_ker]
  refine MulEquiv.ext fun x ↦ AlgHom.mapValue_injective (φ := Algebra.ofId K A)
    (algebraMap K A).injective ?_
  have hx := (commute_inr_iff.mp (h (AlgHom.mapValue (Algebra.ofId K A) x))).1
  rwa [left_inl, ← CommHopfAlgCat.mapValue_pointsAction] at hx

end TauCeti.AbsoluteRootData
