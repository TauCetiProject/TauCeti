/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import TauCeti.Data.Finset.Equiv

/-!
# Products over a difference of finite sets, split at an intermediate set

For finite sets `s ⊆ t ⊆ u` of indices, `u ∖ s` is the disjoint union of `u ∖ t` and `t ∖ s`. For
a family of topological modules `M i`, a family on `u ∖ s` is therefore the pair of its
restrictions to `u ∖ t` and to `t ∖ s`. This file records this as a continuous linear equivalence

`(∏_(u ∖ t) M i) × (∏_(t ∖ s) M i) ≃L[R] ∏_(u ∖ s) M i`

(`ContinuousLinearEquiv.piFinsetSdiff`). For `s ⊆ t ⊆ u ⊆ v` the two ways of gluing three families
agree (`ContinuousLinearEquiv.piFinsetSdiff_assoc`).

It is the analogue of `LinearEquiv.piFinsetUnion` in which the index set of the glued family is
`u ∖ s` itself rather than the union `(u ∖ t) ∪ (t ∖ s)`. For the obstruction spaces
`E_I = ∏_(α ∈ I) E_α` of an implicit atlas it is the splitting
`E_(K ∖ I) = E_(K ∖ J) × E_(J ∖ I)` for `I ⊆ J ⊆ K`.
-/

public section

namespace ContinuousLinearEquiv

variable (R : Type*) [Semiring R] {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)]
  {s t u : Finset ι}

/-- For `s ⊆ t ⊆ u`, a family on `u ∖ t` and a family on `t ∖ s` glue to a family on `u ∖ s`, by a
continuous linear equivalence. Its inverse takes the restrictions to `u ∖ t` and to `t ∖ s`. It is
`ContinuousLinearEquiv.sumPiEquivProdPi` followed by `ContinuousLinearEquiv.piCongrLeft` along
`Equiv.Finset.sdiffSum`. -/
def piFinsetSdiff (hst : s ⊆ t) (htu : t ⊆ u) :
    ((∀ i : ↥(u \ t), M i) × ∀ i : ↥(t \ s), M i) ≃L[R] ∀ i : ↥(u \ s), M i :=
  (sumPiEquivProdPi R _ _ fun b ↦ M (Equiv.Finset.sdiffSum hst htu b)).symm.trans
    (piCongrLeft R (fun i : ↥(u \ s) ↦ M i) (Equiv.Finset.sdiffSum hst htu))

variable (hst : s ⊆ t) (htu : t ⊆ u)

/-- At an index of `t`, the glued family is the family on `t ∖ s`. -/
@[simp]
theorem piFinsetSdiff_apply_of_mem (p : (∀ i : ↥(u \ t), M i) × ∀ i : ↥(t \ s), M i)
    {i : ↥(u \ s)} (hi : i.val ∈ t) :
    piFinsetSdiff R M hst htu p i =
      p.2 ⟨i, Finset.mem_sdiff.2 ⟨hi, (Finset.mem_sdiff.1 i.property).2⟩⟩ :=
  -- The index `i` is the image of the index `⟨i, _⟩` of `t ∖ s`, up to proofs of membership.
  Equiv.piCongrLeft_apply_apply (fun i : ↥(u \ s) ↦ M i) (Equiv.Finset.sdiffSum hst htu)
    ((Equiv.sumPiEquivProdPi _).symm p)
    (.inr ⟨i, Finset.mem_sdiff.2 ⟨hi, (Finset.mem_sdiff.1 i.property).2⟩⟩)

/-- At an index outside `t`, the glued family is the family on `u ∖ t`. -/
@[simp]
theorem piFinsetSdiff_apply_of_notMem (p : (∀ i : ↥(u \ t), M i) × ∀ i : ↥(t \ s), M i)
    {i : ↥(u \ s)} (hi : i.val ∉ t) :
    piFinsetSdiff R M hst htu p i =
      p.1 ⟨i, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 i.property).1, hi⟩⟩ :=
  -- The index `i` is the image of the index `⟨i, _⟩` of `u ∖ t`, up to proofs of membership.
  Equiv.piCongrLeft_apply_apply (fun i : ↥(u \ s) ↦ M i) (Equiv.Finset.sdiffSum hst htu)
    ((Equiv.sumPiEquivProdPi _).symm p)
    (.inl ⟨i, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 i.property).1, hi⟩⟩)

/-- The inverse of the gluing takes the restrictions to `u ∖ t` and to `t ∖ s`. -/
@[simp]
theorem piFinsetSdiff_symm_apply (f : ∀ i : ↥(u \ s), M i) :
    (piFinsetSdiff R M hst htu).symm f =
      (Finset.restrict₂ (π := M) (Finset.sdiff_subset_sdiff subset_rfl hst) f,
        Finset.restrict₂ (π := M) (Finset.sdiff_subset_sdiff htu subset_rfl) f) :=
  (rfl)

/-- The restriction of a glued family to `u ∖ t` is the family on `u ∖ t`. -/
@[simp]
theorem restrict₂_piFinsetSdiff_fst (p : (∀ i : ↥(u \ t), M i) × ∀ i : ↥(t \ s), M i) :
    Finset.restrict₂ (π := M) (Finset.sdiff_subset_sdiff subset_rfl hst)
      (piFinsetSdiff R M hst htu p) = p.1 :=
  congrArg Prod.fst ((piFinsetSdiff R M hst htu).symm_apply_apply p)

/-- The restriction of a glued family to `t ∖ s` is the family on `t ∖ s`. -/
@[simp]
theorem restrict₂_piFinsetSdiff_snd (p : (∀ i : ↥(u \ t), M i) × ∀ i : ↥(t \ s), M i) :
    Finset.restrict₂ (π := M) (Finset.sdiff_subset_sdiff htu subset_rfl)
      (piFinsetSdiff R M hst htu p) = p.2 :=
  congrArg Prod.snd ((piFinsetSdiff R M hst htu).symm_apply_apply p)

/-- **Associativity of the gluing.** For `s ⊆ t ⊆ u ⊆ v`, gluing a family `a` on `v ∖ u` to the
gluing of families `b` on `u ∖ t` and `c` on `t ∖ s` is gluing the gluing of `a` and `b` to `c`. -/
theorem piFinsetSdiff_assoc {v : Finset ι} (huv : u ⊆ v) (a : ∀ i : ↥(v \ u), M i)
    (b : ∀ i : ↥(u \ t), M i) (c : ∀ i : ↥(t \ s), M i) :
    piFinsetSdiff R M (hst.trans htu) huv (a, piFinsetSdiff R M hst htu (b, c)) =
      piFinsetSdiff R M hst (htu.trans huv) (piFinsetSdiff R M htu huv (a, b), c) := by
  funext i
  by_cases hit : i.val ∈ t
  · simp [hit, htu hit]
  · by_cases hiu : i.val ∈ u <;> simp [hit, hiu]

end ContinuousLinearEquiv
