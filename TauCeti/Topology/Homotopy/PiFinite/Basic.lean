/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Topology.PathComponent

/-!
# π-finite spaces

The indexing spaces of higher semiadditivity have finitely many path components and
finite homotopy groups, vanishing above a finite degree. We use cubical homotopy groups
of topological spaces, including the pointed set in degree zero. Both the bounded and
unbounded predicates are invariant under weak homotopy equivalences.

The bound in the definition of `TauCeti.IsPiFinite` is uniform. The pointwise criterion
`TauCeti.isPiFinite_iff` lets it vary with the base point, which is useful when applying
the exact sequence of a fibration separately at each point.

## References

* S. Carmeli, T. M. Schlank and L. Yanovski, *Ambidexterity in Chromatic Homotopy Theory*,
  §3.1.
-/

public section

open scoped Topology Topology.Homotopy

namespace TauCeti

/-- An `m`-finite space is an `m`-truncated space with finite homotopy groups, including
the set of components. At level `-1` the space may be empty. At level `-2` it must be
weakly contractible. Lower integer indices give the same condition as `-2`. -/
structure IsPiFiniteOfLevel (m : ℤ) (X : Type*) [TopologicalSpace X] : Prop where
  /-- Below level `-1` the empty space is excluded. -/
  nonempty : m < -1 → Nonempty X
  /-- The pointed set in degree zero and the groups in positive degrees are finite. -/
  finite (x : X) (k : ℕ) : Finite (π_ k X x)
  /-- Above the truncation level every homotopy class is constant. -/
  subsingleton (x : X) (k : ℕ) : m < k → Subsingleton (π_ k X x)

/-- A space is π-finite if it is `m`-finite for some finite level `m`. -/
def IsPiFinite (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ m : ℤ, IsPiFiniteOfLevel m X

variable {X : Type*} [TopologicalSpace X] {m n : ℤ}

/-- A single level suffices for all components of a π-finite space. -/
theorem isPiFinite_iff_exists_level : IsPiFinite X ↔ ∃ m, IsPiFiniteOfLevel m X :=
  Iff.rfl

theorem IsPiFiniteOfLevel.mono (h : IsPiFiniteOfLevel m X) (hmn : m ≤ n) :
    IsPiFiniteOfLevel n X where
  nonempty hn := h.nonempty (hmn.trans_lt hn)
  finite := h.finite
  subsingleton x k hk := h.subsingleton x k (hmn.trans_lt hk)

theorem IsPiFiniteOfLevel.isPiFinite (h : IsPiFiniteOfLevel m X) : IsPiFinite X :=
  ⟨m, h⟩

theorem IsPiFinite.finite (h : IsPiFinite X) (x : X) (k : ℕ) : Finite (π_ k X x) :=
  h.choose_spec.finite x k

/-- Finiteness in degree zero gives finiteness of the unpointed component set,
including when there is no base point. -/
theorem IsPiFinite.finite_zerothHomotopy (h : IsPiFinite X) : Finite (ZerothHomotopy X) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact Finite.of_surjective _ ZerothHomotopy.mk_surjective
  | inr hx =>
    obtain ⟨x⟩ := hx
    exact HomotopyGroup.pi0EquivZerothHomotopy.finite_iff.mp (h.finite x 0)

/-- At any level at most `-2`, finiteness is equivalent to weak contractibility. -/
theorem isPiFiniteOfLevel_iff_of_le_neg_two (hm : m ≤ -2) :
    IsPiFiniteOfLevel m X ↔ Nonempty X ∧ ∀ x : X, ∀ k : ℕ, Subsingleton (π_ k X x) := by
  refine ⟨fun h ↦ ⟨h.nonempty (by omega), fun x k ↦ h.subsingleton x k (by omega)⟩, ?_⟩
  rintro ⟨hne, h⟩
  exact ⟨fun _ ↦ hne, fun x k ↦ by have := h x k; infer_instance, fun x k _ ↦ h x k⟩

/-- The bottom level consists precisely of the nonempty weakly contractible spaces. -/
@[simp]
theorem isPiFiniteOfLevel_neg_two_iff :
    IsPiFiniteOfLevel (-2) X ↔ Nonempty X ∧ ∀ x : X, ∀ k : ℕ, Subsingleton (π_ k X x) :=
  isPiFiniteOfLevel_iff_of_le_neg_two le_rfl

/-- Contractible spaces are finite at every level. -/
theorem isPiFiniteOfLevel_of_contractibleSpace [ContractibleSpace X] (m : ℤ) :
    IsPiFiniteOfLevel m X where
  nonempty _ := inferInstance
  finite _ _ := inferInstance
  subsingleton _ _ _ := inferInstance

/-- A space is π-finite iff it has finitely many components, its positive-degree homotopy
groups are finite, and at each base point they vanish above some degree depending on the
point. -/
theorem isPiFinite_iff :
    IsPiFinite X ↔ Finite (ZerothHomotopy X) ∧ (∀ x : X, ∀ k : ℕ, Finite (π_ (k + 1) X x)) ∧
      ∀ x : X, ∃ m : ℕ, ∀ k : ℕ, m < k → Subsingleton (π_ k X x) := by
  constructor
  · rintro ⟨m, h⟩
    exact ⟨h.isPiFinite.finite_zerothHomotopy, fun x k ↦ h.finite x (k + 1),
      fun x ↦ ⟨m.toNat, fun k hk ↦ h.subsingleton x k (by omega)⟩⟩
  rintro ⟨hπ, hfin, h⟩
  choose d hd using h
  let β := PathComponentBasepoints.choose X
  obtain ⟨m, hm⟩ := (Set.finite_range (d ∘ β.point)).bddAbove
  refine ⟨m, fun _ ↦ by omega, ?_, fun x k hk ↦ ?_⟩
  · rintro x (_ | k)
    · exact HomotopyGroup.pi0EquivZerothHomotopy.finite_iff.mpr hπ
    · exact hfin x k
  have hle : d (β.point (.mk x)) ≤ m := hm ⟨ZerothHomotopy.mk x, rfl⟩
  have hj := β.joined_point_mk x
  exact (homotopyGroupEquivOfPath hj.somePath).subsingleton_congr.mp
    (hd _ k (by omega))

end TauCeti

namespace ContinuousMap.IsWeakHomotopyEquivalence

open TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- A weak homotopy equivalence preserves and reflects `m`-finiteness. -/
theorem isPiFiniteOfLevel_iff (hf : f.IsWeakHomotopyEquivalence) (m : ℤ) :
    IsPiFiniteOfLevel m X ↔ IsPiFiniteOfLevel m Y := by
  let e (x : X) (k : ℕ) := Equiv.ofBijective _ (hf.bijective k x)
  constructor
  · intro h
    refine ⟨fun hm ↦ (h.nonempty hm).map f, ?_, ?_⟩
    · intro y k
      obtain ⟨x, hx⟩ := hf.exists_joined y
      exact ((e x k).trans (homotopyGroupEquivOfPath hx.somePath)).finite_iff.mp (h.finite x k)
    · intro y k hk
      obtain ⟨x, hx⟩ := hf.exists_joined y
      exact ((e x k).trans (homotopyGroupEquivOfPath hx.somePath)).subsingleton_congr.mp
        (h.subsingleton x k hk)
  · intro h
    exact ⟨fun hm ↦ (h.nonempty hm).elim fun y ↦ (hf.exists_joined y).nonempty,
      fun x k ↦ (e x k).finite_iff.mpr (h.finite _ k),
      fun x k hk ↦ (e x k).subsingleton_congr.mpr (h.subsingleton _ k hk)⟩

/-- π-finiteness is invariant under weak homotopy equivalence. -/
theorem isPiFinite_iff (hf : f.IsWeakHomotopyEquivalence) : IsPiFinite X ↔ IsPiFinite Y :=
  exists_congr hf.isPiFiniteOfLevel_iff

end ContinuousMap.IsWeakHomotopyEquivalence
