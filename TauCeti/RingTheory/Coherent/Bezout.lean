/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bezout
public import TauCeti.RingTheory.Coherent.Basic

/-!
# Bézout domains are coherent

In a Bézout domain every finitely generated ideal is principal, and a principal ideal `(a)` of a
domain is either zero or free of rank one, through `r ↦ r * a`. So every finitely generated ideal
is finitely presented: a Bézout domain is a coherent ring. Valuation rings are Bézout domains, so
this covers the ring of integers `O_C` of a nonarchimedean field and its tilt `O_C♭`, which are not
noetherian when the valuation is not discrete.

## Main results

* `IsBezout.isCoherentRing`: a Bézout domain is a coherent ring.

## References

* [The Stacks Project, Tag 05CU](https://stacks.math.columbia.edu/tag/05CU).
-/

public section

/-- **A Bézout domain is coherent**: its finitely generated ideals are principal, hence zero or
free of rank one. In particular every valuation ring is a coherent ring. -/
instance (priority := 100) IsBezout.isCoherentRing {R : Type*} [CommRing R] [IsDomain R]
    [IsBezout R] : TauCeti.IsCoherentRing R := by
  refine (TauCeti.isCoherentRing_iff_ideal_finitePresentation R).mpr fun I hI ↦ ?_
  obtain ⟨a, rfl⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
  rcases eq_or_ne a 0 with rfl | ha
  · have : Subsingleton (Submodule.span R {(0 : R)}) := by
      rw [Submodule.span_zero_singleton]
      infer_instance
    infer_instance
  · exact .of_equiv (LinearEquiv.toSpanNonzeroSingleton R R a ha)
