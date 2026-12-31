/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Nonvanishing
import TauCeti.RepresentationTheory.Induction.Mackey.Topology

/-!
# Supports of vector-valued functions invariant under an open subgroup

Let `K` be an open subgroup of a group `G`, and `φ` a function from `G` to a vector space `W` that
is invariant under left multiplication by `K`. Let `N` be any subgroup of `G`. This file shows that
the support of `φ` is compact modulo `N`, in the sense that its image in the coset space `G ⧸ N` is
relatively compact, as soon as this holds for the scalar functions `l ∘ φ` for all linear forms `l`
on `W`. No finiteness of the dimension of `W` is assumed. For the trivial subgroup `N` this is a
criterion for compact support.

An example is the function `g ↦ [ρ(g) v]` with values in the coinvariants of `K`, for a
representation `ρ` of `G` and a vector `v`; its compositions with linear forms are matrix
coefficients of `ρ`. The argument is generalized from the case of compact support for the averages
of the orbit of a vector
(`Representation.HasCompactMatrixCoefficients.hasCompactSupport_smoothAverage`).

## Main results

* `OpenSubgroup.isCompact_closure_image_mk_support_of_forall_dual`: the criterion for the image of
  the support in `G ⧸ N`.
* `OpenSubgroup.hasCompactSupport_of_forall_dual`: the criterion for compact support.
* `QuotientGroup.isCompact_closure_image_mk_bot_iff`: relative compactness of a subset of `G` is
  relative compactness of its image in `G ⧸ ⊥`.
-/

public section

open Function Module Set

/-- A subset of `G` is relatively compact exactly when its image in the coset space of the trivial
subgroup is. -/
@[to_additive /-- A subset of `G` is relatively compact exactly when its image in the coset space of
the trivial additive subgroup is. -/]
theorem QuotientGroup.isCompact_closure_image_mk_bot_iff {G : Type*} [Group G] [TopologicalSpace G]
    {S : Set G} :
    IsCompact (closure ((mk : G → G ⧸ (⊥ : Subgroup G)) '' S)) ↔ IsCompact (closure S) := by
  let e : G ≃ₜ G ⧸ (⊥ : Subgroup G) := (Homeomorph.quotientTrivial (leftRel ⊥) fun x y h ↦ by
    simpa [leftRel_apply, inv_mul_eq_one] using h).symm
  have he : (mk : G → G ⧸ (⊥ : Subgroup G)) = e := funext fun g ↦
    (Homeomorph.quotientTrivial_symm_apply ..).symm
  rw [he, ← e.image_closure, e.isCompact_image]

namespace OpenSubgroup

variable {k G W : Type*} [DivisionRing k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup W] [Module k W] (K : OpenSubgroup G) {φ : G → W}

include K

/-- Let `φ` be a function from `G` to a vector space that is invariant under left multiplication by
an open subgroup `K`, and let `N` be a subgroup of `G`. If the supports of the functions `l ∘ φ` for
all linear forms `l` have relatively compact image in `G ⧸ N`, then so has the support of `φ`. -/
theorem isCompact_closure_image_mk_support_of_forall_dual {N : Subgroup G}
    (hφ : ∀ u ∈ K, ∀ g, φ (u * g) = φ g)
    (h : ∀ l : Dual k W,
      IsCompact (closure ((QuotientGroup.mk : G → G ⧸ N) '' support fun g ↦ l (φ g)))) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ N) '' support φ)) := by
  -- Choose a point `r D` in each double coset `D = K g N`, in the support of `φ` if possible.
  have hex (D : DoubleCoset.Quotient (K.toSubgroup : Set G) (N : Set G)) :
      ∃ g, DoubleCoset.mk K.toSubgroup N g = D ∧
        ∀ a, DoubleCoset.mk K.toSubgroup N a = D → φ a ≠ 0 → φ g ≠ 0 := by
    by_cases h : ∃ a, DoubleCoset.mk K.toSubgroup N a = D ∧ φ a ≠ 0
    · obtain ⟨a, ha, h0⟩ := h
      exact ⟨a, ha, fun _ _ _ ↦ h0⟩
    · exact ⟨D.out, DoubleCoset.out_eq' D, fun a ha h0 ↦ (h ⟨a, ha, h0⟩).elim⟩
  choose r hr hrφ using hex
  -- For every linear form `l`, the function `l ∘ φ` is nonzero at only finitely many of these
  -- points, so `φ` is.
  have : Finite {D // φ (r D) ≠ 0} :=
    Dual.finite_of_forall_finite_setOf_apply_ne_zero (k := k) Subtype.property fun l ↦
      ((TauCeti.finite_setOf_inter_range_mackeyCoset_nonempty K.isOpen _ r hr (h l)).preimage
        Subtype.val_injective.injOn).subset fun D hD ↦
          ⟨_, subset_closure (mem_image_of_mem _ (mem_support.2 hD)),
            QuotientGroup.mk 1, by rw [TauCeti.mackeyCoset_mk, OneMemClass.coe_one, one_mul]⟩
  -- Choose linear forms `l D` with `l D (φ (r D)) ≠ 0`. As `φ` is invariant under `K`, the image of
  -- the double coset `D` in `G ⧸ N` lies in that of the support of `l D ∘ φ`.
  choose l hl using fun D : {D // φ (r D) ≠ 0} ↦ Projective.exists_dual_ne_zero k D.property
  refine (isCompact_iUnion fun D ↦ h (l D)).of_isClosed_subset isClosed_closure <|
    closure_minimal ?_ (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨u, hu, z, hz, haz⟩ := DoubleCoset.eq.1 (hr (DoubleCoset.mk _ _ a))
  refine mem_iUnion.2 ⟨⟨_, hrφ _ a rfl (mem_support.1 ha)⟩, subset_closure
    ⟨u * r (DoubleCoset.mk _ _ a), mem_support.2 ?_, ?_⟩⟩
  · rw [hφ u hu]
    exact hl _
  · exact ((congrArg QuotientGroup.mk haz).trans (QuotientGroup.mk_mul_of_mem _ hz)).symm

/-- Let `φ` be a function from `G` to a vector space that is invariant under left multiplication by
an open subgroup `K`. If the functions `l ∘ φ` for all linear forms `l` are compactly supported,
then so is `φ`. -/
theorem hasCompactSupport_of_forall_dual (hφ : ∀ u ∈ K, ∀ g, φ (u * g) = φ g)
    (h : ∀ l : Dual k W, HasCompactSupport fun g ↦ l (φ g)) : HasCompactSupport φ :=
  QuotientGroup.isCompact_closure_image_mk_bot_iff.1 <|
    K.isCompact_closure_image_mk_support_of_forall_dual hφ fun l ↦
      QuotientGroup.isCompact_closure_image_mk_bot_iff.2 (h l)

end OpenSubgroup
