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
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Nonvanishing
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.Group.Quotient.Compact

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
coefficients of `ρ`. For compact representations this gives
`Representation.HasCompactMatrixCoefficients.hasCompactSupport_smoothAverage`, whose original proof
is generalized here.

## Main results

* `OpenSubgroup.isCompact_closure_image_mk_support_of_forall_dual`: the criterion for the image of
  the support in `G ⧸ N`.
* `OpenSubgroup.hasCompactSupport_of_forall_dual`: the criterion for compact support.
-/

public section

open Function Module Set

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
  -- Choose a point `r D` of the support of `φ` in each double coset `D = K g N` that meets it.
  let r := invFunOn (DoubleCoset.mk K.toSubgroup N) (support φ)
  have hr0 (D : DoubleCoset.mk K.toSubgroup N '' support φ) : φ (r D) ≠ 0 := invFunOn_mem D.property
  have hr (D : DoubleCoset.mk K.toSubgroup N '' support φ) :
      DoubleCoset.mk K.toSubgroup N (r D) = D := invFunOn_eq D.property
  -- For every linear form `l`, the function `l ∘ φ` is nonzero at only finitely many of these
  -- points, so there are finitely many of them.
  have := Dual.finite_of_forall_finite_setOf_apply_ne_zero (k := k) hr0 fun l ↦
    ((DoubleCoset.finite_image_mk_preimage_mk N K.isOpen (h l)).preimage
      Subtype.val_injective.injOn).subset fun D hD ↦
        ⟨r D, subset_closure (mem_image_of_mem _ (mem_support.2 hD)), hr D⟩
  -- Choose linear forms `l D` with `l D (φ (r D)) ≠ 0`. As `φ` is invariant under `K`, the image of
  -- the double coset `D` in `G ⧸ N` lies in that of the support of `l D ∘ φ`.
  choose l hl using fun D ↦ Projective.exists_dual_ne_zero k (hr0 D)
  refine (isCompact_iUnion fun D ↦ h (l D)).of_isClosed_subset isClosed_closure <|
    closure_minimal ?_ (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
  rintro _ ⟨a, ha, rfl⟩
  let D : DoubleCoset.mk K.toSubgroup N '' support φ := ⟨_, mem_image_of_mem _ ha⟩
  obtain ⟨u, hu, z, hz, haz⟩ := DoubleCoset.eq.1 (hr D)
  refine mem_iUnion.2 ⟨D, subset_closure ⟨u * r D, mem_support.2 ?_, ?_⟩⟩
  · rw [hφ u hu]
    exact hl D
  · exact ((congrArg QuotientGroup.mk haz).trans (QuotientGroup.mk_mul_of_mem _ hz)).symm

/-- Let `φ` be a function from `G` to a vector space that is invariant under left multiplication by
an open subgroup `K`. If the functions `l ∘ φ` for all linear forms `l` are compactly supported,
then so is `φ`. -/
theorem hasCompactSupport_of_forall_dual (hφ : ∀ u ∈ K, ∀ g, φ (u * g) = φ g)
    (h : ∀ l : Dual k W, HasCompactSupport fun g ↦ l (φ g)) : HasCompactSupport φ :=
  hasCompactSupport_def.2 <| QuotientGroup.isCompact_closure_image_mk_bot_iff.1 <|
    K.isCompact_closure_image_mk_support_of_forall_dual hφ fun l ↦
      QuotientGroup.isCompact_closure_image_mk_bot_iff.2 (hasCompactSupport_def.1 (h l))

end OpenSubgroup
