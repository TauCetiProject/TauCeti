/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Composite open partial homeomorphisms along paths

Given a family `T : ι → OpenPartialHomeomorph X X` of open partial homeomorphisms on a topological
space `X`, a signed word `w : List (ι × Bool)` defines a composite open partial homeomorphism
`pathOpenPartialHomeomorph T w`, formed right-to-left. This file provides its characteristic
`nil`/`cons` equations, concatenation and formal-inverse (`FreeGroup.invRev`) laws, finite-family
common domains `commonPathDomain`, and nonemptiness of path and common domains on irreducible
spaces.
-/

public section

namespace TauCeti

variable {ι X : Type*} [TopologicalSpace X]

/-- Composite open partial homeomorphism along a list of signed generators (right-to-left). -/
def pathOpenPartialHomeomorph (T : ι → OpenPartialHomeomorph X X) :
    List (ι × Bool) → OpenPartialHomeomorph X X
  | [] => OpenPartialHomeomorph.refl X
  | s :: L => (pathOpenPartialHomeomorph T L).trans (cond s.2 (T s.1) (T s.1).symm)

/-- The composite open partial homeomorphism along the empty path is the identity. -/
@[simp]
theorem pathOpenPartialHomeomorph_nil (T : ι → OpenPartialHomeomorph X X) :
    pathOpenPartialHomeomorph T [] = OpenPartialHomeomorph.refl X := by rfl

/-- Prepending a signed generator to a path composes on the left (evaluated right-to-left). -/
@[simp]
theorem pathOpenPartialHomeomorph_cons (T : ι → OpenPartialHomeomorph X X) (s : ι × Bool)
    (L : List (ι × Bool)) :
    pathOpenPartialHomeomorph T (s :: L) =
      (pathOpenPartialHomeomorph T L).trans (cond s.2 (T s.1) (T s.1).symm) := by rfl

/-- Concatenation composes the two path maps in right-to-left order. -/
theorem pathOpenPartialHomeomorph_append (T : ι → OpenPartialHomeomorph X X)
    (w₁ w₂ : List (ι × Bool)) :
    pathOpenPartialHomeomorph T (w₁ ++ w₂) =
      (pathOpenPartialHomeomorph T w₂).trans (pathOpenPartialHomeomorph T w₁) := by
  induction w₁ with
  | nil => simp
  | cons s L ih =>
    rw [List.cons_append, pathOpenPartialHomeomorph_cons, ih,
      pathOpenPartialHomeomorph_cons, OpenPartialHomeomorph.trans_assoc]

/-- Concatenation rule for composite open partial homeomorphisms along paths. -/
theorem pathOpenPartialHomeomorph_append_apply (T : ι → OpenPartialHomeomorph X X)
    (w₁ w₂ : List (ι × Bool)) (x : X) :
    pathOpenPartialHomeomorph T (w₁ ++ w₂) x =
      pathOpenPartialHomeomorph T w₁ (pathOpenPartialHomeomorph T w₂ x) := by
  rw [pathOpenPartialHomeomorph_append, OpenPartialHomeomorph.trans_apply]

/-- Source membership for a concatenated path of open partial homeomorphisms. -/
theorem mem_pathOpenPartialHomeomorph_append_source (T : ι → OpenPartialHomeomorph X X)
    (w₁ w₂ : List (ι × Bool)) (x : X) :
    x ∈ (pathOpenPartialHomeomorph T (w₁ ++ w₂)).source ↔
      x ∈ (pathOpenPartialHomeomorph T w₂).source ∧
        pathOpenPartialHomeomorph T w₂ x ∈ (pathOpenPartialHomeomorph T w₁).source := by
  rw [pathOpenPartialHomeomorph_append, OpenPartialHomeomorph.trans_source,
    Set.mem_inter_iff, Set.mem_preimage]

/-- The composite open partial homeomorphism along the formal inverse of a singleton letter is the
inverse open partial homeomorphism. -/
theorem pathOpenPartialHomeomorph_invRev_singleton
    (T : ι → OpenPartialHomeomorph X X) (s : ι × Bool) :
    pathOpenPartialHomeomorph T (FreeGroup.invRev [s]) =
      (cond s.2 (T s.1) (T s.1).symm).symm := by
  rcases s with ⟨i, b⟩; cases b <;> simp [FreeGroup.invRev]

/-- Formal word inversion gives the inverse open partial homeomorphism. -/
theorem pathOpenPartialHomeomorph_invRev (T : ι → OpenPartialHomeomorph X X)
    (w : List (ι × Bool)) :
    pathOpenPartialHomeomorph T (FreeGroup.invRev w) = (pathOpenPartialHomeomorph T w).symm := by
  induction w with
  | nil => simp
  | cons s L ih =>
    rw [FreeGroup.invRev_cons, pathOpenPartialHomeomorph_append,
      pathOpenPartialHomeomorph_invRev_singleton, ih, pathOpenPartialHomeomorph_cons,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]

/-- The source of the reversed-inverse path equals the target of the original path. -/
theorem pathOpenPartialHomeomorph_invRev_source (T : ι → OpenPartialHomeomorph X X)
    (w : List (ι × Bool)) :
    (pathOpenPartialHomeomorph T (FreeGroup.invRev w)).source =
      (pathOpenPartialHomeomorph T w).target := by
  rw [pathOpenPartialHomeomorph_invRev, OpenPartialHomeomorph.symm_source]

/-- Applying the reversed-inverse path coincides with the partial inverse map. -/
theorem pathOpenPartialHomeomorph_invRev_apply (T : ι → OpenPartialHomeomorph X X)
    (w : List (ι × Bool)) (y : X) :
    pathOpenPartialHomeomorph T (FreeGroup.invRev w) y =
      (pathOpenPartialHomeomorph T w).symm y := by
  rw [pathOpenPartialHomeomorph_invRev]

/-- Common domain of a finite family of path maps. -/
def commonPathDomain (T : ι → OpenPartialHomeomorph X X)
    (S : Finset (List (ι × Bool))) : Set X :=
  ⋂ w ∈ S, (pathOpenPartialHomeomorph T w).source

/-- Membership in `commonPathDomain T S` means lying in the source of every path in `S`. -/
@[simp]
theorem mem_commonPathDomain {T : ι → OpenPartialHomeomorph X X}
    {S : Finset (List (ι × Bool))} {x : X} :
    x ∈ commonPathDomain T S ↔ ∀ w ∈ S, x ∈ (pathOpenPartialHomeomorph T w).source :=
  Set.mem_iInter₂

/-- The common domain of a finite family of path maps is open. -/
theorem isOpen_commonPathDomain (T : ι → OpenPartialHomeomorph X X)
    (S : Finset (List (ι × Bool))) : IsOpen (commonPathDomain T S) :=
  isOpen_biInter_finset fun w _ ↦ (pathOpenPartialHomeomorph T w).open_source

/-- On an irreducible space, every path of open partial homeomorphisms with nonempty generator
sources has nonempty source. -/
theorem nonempty_pathOpenPartialHomeomorph_source [IrreducibleSpace X]
    (T : ι → OpenPartialHomeomorph X X) (hT : ∀ i, (T i).source.Nonempty)
    (w : List (ι × Bool)) : (pathOpenPartialHomeomorph T w).source.Nonempty := by
  induction w with
  | nil => simp
  | cons s L ih =>
    have hs : (cond s.2 (T s.1) (T s.1).symm).source.Nonempty := by
      cases hs2 : s.2
      · obtain ⟨x, hx⟩ := hT s.1; exact ⟨T s.1 x, by simpa [hs2] using (T s.1).map_source hx⟩
      · simpa [hs2] using hT s.1
    obtain ⟨z, hz⟩ := ih
    obtain ⟨y, hy⟩ := nonempty_preirreducible_inter (pathOpenPartialHomeomorph T L).open_target
      (cond s.2 (T s.1) (T s.1).symm).open_source
      ⟨_, (pathOpenPartialHomeomorph T L).map_source hz⟩ hs
    rw [pathOpenPartialHomeomorph_cons, OpenPartialHomeomorph.trans_source'']
    exact ⟨_, ⟨y, hy, rfl⟩⟩

/-- On an irreducible space, the common domain of any finite family of paths is nonempty when each
generator has nonempty source. -/
theorem nonempty_commonPathDomain [IrreducibleSpace X]
    (T : ι → OpenPartialHomeomorph X X) (hT : ∀ i, (T i).source.Nonempty)
    (S : Finset (List (ι × Bool))) : (commonPathDomain T S).Nonempty := by
  classical
  have h := isIrreducible_iff_sInter.mp (IrreducibleSpace.isIrreducible_univ X)
    (S.image fun w ↦ (pathOpenPartialHomeomorph T w).source)
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨w, -, rfl⟩
      exact (pathOpenPartialHomeomorph T w).open_source)
    (by
      simp only [Finset.mem_image, Set.univ_inter]
      rintro _ ⟨w, -, rfl⟩
      exact nonempty_pathOpenPartialHomeomorph_source T hT w)
  simpa only [Set.univ_inter, Finset.coe_image, Set.sInter_image, Finset.mem_coe,
    commonPathDomain] using h

end TauCeti
