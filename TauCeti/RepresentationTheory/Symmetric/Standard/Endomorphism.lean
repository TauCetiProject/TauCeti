/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# Endomorphisms of the standard representation of the symmetric group

Over a commutative ring `k`, every equivariant endomorphism of the sum-zero submodule of
`k[α]` is a scalar (`Representation.IntertwiningMap.exists_eq_smul_id_standardRepresentation`).
The label type `α` need not be finite, and the representation need not be irreducible. In
particular this works for `S₃` in characteristic `3`, when the standard representation contains
the invariant line.

Fix a label `x`. The stabilizer of `x` permutes the differences `δᵢ - δₓ` for `i ≠ x`
transitively. These form a basis by `Module.Basis.sumCoordsKerBasis`. For an equivariant `f`
and the `x`-coordinate `c`, the composite `c ∘ f` is therefore constant on this basis. Since `c`
is `-1` there, `c ∘ f = a • c` for some `a`. Swapping `x` with any other label gives the same
scalar at every coordinate.

With at least two labels, the scalar is unique: `TauCeti.endAlgEquivStandardRepresentation`
identifies `k` with the endomorphism algebra, and
`TauCeti.finrank_intertwiningMap_standardRepresentation` gives its finrank. In particular the
simple standard module of `S₃` over `𝔽₂` has endomorphism ring `𝔽₂`, even though `𝔽₂` has no
primitive cube root of unity. With at most one label the standard representation is zero.
-/

public section

open MonoidAlgebra Representation

namespace TauCeti

variable {k : Type*} [CommRing k] {α : Type*}

/-- Every equivariant endomorphism of the standard representation is a scalar, even when
the representation is zero. -/
theorem _root_.Representation.IntertwiningMap.exists_eq_smul_id_standardRepresentation
    (f : IntertwiningMap (standardRepresentation k α) (standardRepresentation k α)) :
    ∃ a : k, f = a • IntertwiningMap.id _ := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x⟩⟩
  · refine ⟨0, IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subtype.ext ?_)⟩
    ext i
    exact hα.elim i
  let b := ((MonoidAlgebra.basis α k).sumCoordsKerBasis x).map
    (LinearEquiv.ofEq _ _ (toSubmodule_augmentationSubrepresentation k (Equiv.Perm α) α).symm)
  rcases isEmpty_or_nonempty {i : α // i ≠ x} with h | ⟨⟨y⟩⟩
  · exact ⟨0, IntertwiningMap.ext (b.ext fun i ↦ h.elim i)⟩
  have hb (i : {i : α // i ≠ x}) :
      (b i : MonoidAlgebra k α) = single i.val 1 - single x 1 := by
    simp [b]
  let c := (MonoidAlgebra.basis α k).coord x ∘ₗ
    (augmentationSubrepresentation k (Equiv.Perm α) α).toSubmodule.subtype
  let a := -(c (f (b y)))
  -- Compute the `x`-coordinate on the whole basis by swapping `y` with `i`.
  have hc : c ∘ₗ f.toLinearMap = a • c := by
    refine b.ext fun i ↦ ?_
    have hx : Equiv.swap y.val i.val x = x :=
      Equiv.swap_apply_of_ne_of_ne y.property.symm i.property.symm
    have hs : standardRepresentation k α (Equiv.swap y.val i.val) (b y) = b i := by
      apply Subtype.ext
      simp [hb, Equiv.Perm.smul_def, hx]
    have hi := IntertwiningMap.isIntertwining _ _ f (Equiv.swap y.val i.val) (b y)
    rw [hs] at hi
    simp [c, a, Module.Basis.coord_apply, hi, hb, Equiv.Perm.smul_def, hx, i.property]
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun v ↦ Subtype.ext ?_)⟩
  ext z
  simpa [c, Module.Basis.coord_apply, f.isIntertwining, Equiv.Perm.smul_def] using
    LinearMap.congr_fun hc (standardRepresentation k α (Equiv.swap x z) v)

variable [Nontrivial α]

/-- With at least two labels, the scalar map onto the endomorphisms of the standard
representation is bijective. -/
theorem algebraMap_intertwiningMap_standardRepresentation_bijective :
    Function.Bijective (algebraMap k
      (IntertwiningMap (standardRepresentation k α) (standardRepresentation k α))) := by
  refine ⟨fun a b h ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne α
    have hv := DFunLike.congr_fun h
      ⟨_, single_sub_single_mem_augmentationSubrepresentation (G := Equiv.Perm α) x y⟩
    simpa [hxy] using congrArg (MonoidAlgebra.coeff · x) (congrArg Subtype.val hv)
  · obtain ⟨a, rfl⟩ := f.exists_eq_smul_id_standardRepresentation
    exact ⟨a, by ext; simp⟩

variable (k α) in
/-- The scalar action identifies `k` with the endomorphism algebra of the standard
representation on at least two labels. -/
noncomputable def endAlgEquivStandardRepresentation :
    k ≃ₐ[k] IntertwiningMap (standardRepresentation k α) (standardRepresentation k α) :=
  AlgEquiv.ofBijective (Algebra.ofId _ _)
    algebraMap_intertwiningMap_standardRepresentation_bijective

/-- The endomorphism corresponding to `a` is multiplication by `a`. -/
@[simp]
theorem endAlgEquivStandardRepresentation_apply (a : k) :
    endAlgEquivStandardRepresentation k α a = a • IntertwiningMap.id _ :=
  (AlgEquiv.ofBijective_apply _ _ a).trans <| by ext; simp

/-- The endomorphism algebra of the standard representation on at least two labels has
finrank one over the coefficient ring. -/
@[simp]
theorem finrank_intertwiningMap_standardRepresentation :
    Module.finrank k
      (IntertwiningMap (standardRepresentation k α) (standardRepresentation k α)) = 1 :=
  (endAlgEquivStandardRepresentation k α).toLinearEquiv.finrank_eq.symm.trans
    (CommSemiring.finrank_self k)

end TauCeti
