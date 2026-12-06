/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Density of a factor in a product quotient

The second factor has dense image in a coset space of a product of additive groups
exactly when the first projection of the subgroup is dense.
-/

public section

namespace AddSubgroup

/-- The second factor has dense image in `(A × B) ⧸ S` if and only if `S` projects densely
onto `A`. The subgroup need not be closed or normal. -/
theorem denseRange_quotient_mk_zero_prod_iff {A B : Type*} [AddGroup A] [AddGroup B]
    [TopologicalSpace A] [TopologicalSpace B]
    [SeparatelyContinuousAdd A] [SeparatelyContinuousAdd B] (S : AddSubgroup (A × B)) :
    DenseRange (fun b : B ↦ (↑((0, b) : A × B) : (A × B) ⧸ S)) ↔
      DenseRange (fun s : S ↦ (s : A × B).1) := by
  let q : A × B → (A × B) ⧸ S := QuotientAddGroup.mk
  have hpre : q ⁻¹' Set.range (fun b : B ↦ q (0, b)) =
      Set.range (fun s : S ↦ (s : A × B).1) ×ˢ Set.univ := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨c, hc⟩
      have hm := QuotientAddGroup.eq.mp hc
      exact ⟨⟨⟨-(0, c) + (a, b), hm⟩, by simp⟩, Set.mem_univ _⟩
    · rintro ⟨⟨s, hs⟩, -⟩
      refine ⟨b - (s : A × B).2, QuotientAddGroup.eq.mpr ?_⟩
      have he : -(0, b - (s : A × B).2) + (a, b) = (s : A × B) := by
        ext <;> simp [hs, sub_eq_add_neg, neg_add_rev, add_assoc]
      rw [he]
      exact s.property
  rw [DenseRange, ← QuotientAddGroup.dense_preimage_mk, hpre]
  refine ⟨fun h a ↦ ?_, fun h ↦ h.prod dense_univ⟩
  have ha := h (a, (0 : B))
  rw [closure_prod_eq] at ha
  exact ha.1

end AddSubgroup
