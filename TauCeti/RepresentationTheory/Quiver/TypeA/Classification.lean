/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.TypeA.Interval
public import TauCeti.RepresentationTheory.Quiver.Reflection.Uniqueness
public import TauCeti.RepresentationTheory.Quiver.TypeA.EulerForm

/-!
# The indecomposable representations of a linearly oriented type-A quiver

Over any field, every finite-dimensional indecomposable representation of the linearly oriented
quiver `LineQuiver n` is isomorphic to an interval representation `LineQuiver.intervalRep k a b`
with `a ≤ b`. Together with `LineQuiver.indecomposable_intervalRep` and
`LineQuiver.nonempty_intervalRep_iso_iff`, this says that the nonempty intervals of the vertex
order index the isomorphism classes of finite-dimensional indecomposables, each class exactly
once.

This is Gabriel's correspondence specialized to type `A`. The positive roots enumerated in
`TauCeti.RepresentationTheory.Quiver.TypeA.EulerForm` are the interval indicators. Gabriel's
uniqueness theorem (`TauCeti.nonempty_iso_of_dimVector_eq_of_indecomposable`) identifies an
indecomposable with the interval representation of the same dimension vector.

## Main results

* `TauCeti.LineQuiver.exists_iso_intervalRep`: every finite-dimensional indecomposable
  representation is isomorphic to a nonempty interval representation.
* `TauCeti.LineQuiver.indecomposable_and_isFinDim_iff`: the finite-dimensional indecomposables are
  exactly the representations isomorphic to nonempty interval representations.

## References

* P. Gabriel, *Unzerlegbare Darstellungen I*, Manuscripta Math. **6** (1972), 71--103.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Volume I, Chapter VII.
* R. Schiffler, *Quiver Representations*, Chapter 3.
-/

public section

open CategoryTheory TauCeti.DoubledQuiver

namespace TauCeti.LineQuiver

universe u

variable {n : ℕ}

variable (k : Type u) [Field k] in
/-- Every interval representation is finite-dimensional at each vertex. -/
theorem isFinDim_intervalRep (a b : LineQuiver n) :
    IsFinDim k (LineQuiver n) (intervalRep k a b) :=
  isFinDim_iff.mpr fun v ↦ finiteDimensional_intervalRep_obj k a b v

variable {k : Type u} [Field k]

/-- Every finite-dimensional indecomposable representation of the linearly oriented `Aₙ` quiver
is isomorphic to `intervalRep k a b` for some `a ≤ b`. The interval is unique by
`TauCeti.LineQuiver.nonempty_intervalRep_iso_iff`. -/
theorem exists_iso_intervalRep {M : QuiverRep k (LineQuiver n)} (hM : Indecomposable M)
    (hfd : IsFinDim k (LineQuiver n) M) :
    ∃ a b : LineQuiver n, a ≤ b ∧ Nonempty (M ≅ intervalRep k a b) := by
  have hroot := titsForm_dimVector_eq_one_of_indecomposable (titsForm_posDef n) M hM hfd
  obtain ⟨a, b, hab, hd⟩ := nonneg_and_titsForm_eq_one_iff.mp
    ⟨fun j ↦ by simp, hroot⟩
  refine ⟨a, b, hab, nonempty_iso_of_dimVector_eq_of_indecomposable (titsForm_posDef n) M _ hM
    (indecomposable_intervalRep hab) hfd (isFinDim_intervalRep k a b) ?_⟩
  funext j
  have hj := congrFun (hd.trans (intCast_dimVector_intervalRep k a b).symm) j
  simp only [Function.comp_apply] at hj
  exact_mod_cast hj

/-- **The finite-dimensional indecomposable representations of the linearly oriented `Aₙ` quiver
are exactly the nonempty interval representations**, up to isomorphism. -/
theorem indecomposable_and_isFinDim_iff {M : QuiverRep k (LineQuiver n)} :
    Indecomposable M ∧ IsFinDim k (LineQuiver n) M ↔
      ∃ a b : LineQuiver n, a ≤ b ∧ Nonempty (M ≅ intervalRep k a b) := by
  refine ⟨fun ⟨hM, hfd⟩ ↦ exists_iso_intervalRep hM hfd, ?_⟩
  rintro ⟨a, b, hab, ⟨e⟩⟩
  exact ⟨(indecomposable_intervalRep hab).of_iso e.symm,
    (IsFinDim k (LineQuiver n)).prop_of_iso e.symm (isFinDim_intervalRep k a b)⟩

end TauCeti.LineQuiver
