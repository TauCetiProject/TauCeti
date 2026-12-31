/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Topology.Algebra.Semigroup

/-!
# Compact cancellative semigroups

Each principal left ideal is a compact subsemigroup, so it contains an idempotent by the
Ellis–Numakura lemma. Cancellation makes this idempotent a global identity. Its membership
in each principal left ideal gives the inverses, without assuming a unit in advance.
-/

public section

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]

/-- In a compact Hausdorff semigroup with continuous right translations, every principal
left ideal contains an idempotent. -/
theorem TauCeti.exists_isIdempotentElem_mul_of_compactSpace (h : ∀ a : S, Continuous (· * a))
    (a : S) : ∃ b : S, IsIdempotentElem (b * a) := by
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := exists_idempotent_in_compact_subsemigroup h
    (Set.range (· * a)) ⟨_, a, rfl⟩ (isCompact_range (h a)) (by
      rintro x _ _ ⟨y, rfl⟩
      exact ⟨x * y, mul_assoc _ _ _⟩)
  exact ⟨b, hb⟩

/-- The group structure extending the multiplication on a nonempty compact Hausdorff
cancellative semigroup with continuous right translations. Install it locally. For jointly
continuous multiplication, `IsTopologicalGroup.of_compactSpace` gives continuous inversion. -/
noncomputable abbrev TauCeti.groupOfCompactCancelSemigroup [Nonempty S] [IsCancelMul S]
    (h : ∀ a : S, Continuous (· * a)) : Group S := by
  let e := (exists_idempotent_of_compact_t2_of_continuous_mul_left h).choose
  have he : e * e = e :=
    (exists_idempotent_of_compact_t2_of_continuous_mul_left h).choose_spec
  have hleft (a : S) : e * a = a := mul_left_cancel (a := e) (by rw [← mul_assoc, he])
  have hinv (a : S) : ∃ b, b * a = e := by
    obtain ⟨b, hb⟩ := TauCeti.exists_isIdempotentElem_mul_of_compactSpace h a
    exact ⟨b, mul_right_cancel (hb.eq.trans (hleft _).symm)⟩
  letI : One S := ⟨e⟩
  letI : Inv S := ⟨fun a ↦ (hinv a).choose⟩
  exact Group.ofLeftAxioms mul_assoc hleft (fun a ↦ (hinv a).choose_spec)
