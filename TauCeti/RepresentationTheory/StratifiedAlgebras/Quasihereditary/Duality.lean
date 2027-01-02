/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Structure
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Duality

/-!
# Uniqueness of quasihereditary structures under a duality

An Artin algebra with a contravariant autoequivalence of its finitely generated modules fixing
every simple has at most one quasihereditary structure on given labelled covers: all its
quasihereditary orders have the same standards.

## References

* K. Coulembier, [The classification of blocks in BGG category 𝒪](https://arxiv.org/abs/1903.02717),
  Math. Z. 295 (2020), 821–837, Theorem 2.1.1, for involutive dualities.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.StratifiedAlgebras

universe u v w

/-- **Uniqueness of the quasihereditary structure under a duality.** If a contravariant
autoequivalence of the finitely generated modules over an Artin algebra fixes every simple, then
the algebra has at most one quasihereditary structure. -/
theorem QuasihereditaryStructure.subsingleton_of_duality (R : Type*) [CommRing R]
    [IsArtinianRing R] {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A] [Small.{v} A]
    {I : Type w} {D : LabelledCovers.{u, v} A I}
    (F : (FGModuleCat.{v} A)ᵒᵖ ⥤ FGModuleCat.{v} A) [F.IsEquivalence]
    (hF : ∀ i, Nonempty (F.obj (op (FGModuleCat.of A (D.L i))) ≅ FGModuleCat.of A (D.L i))) :
    Subsingleton (QuasihereditaryStructure D) := by
  choose E ι hE hι using fun i ↦ ModuleCat.exists_injective_and_isEssentialMono (D.L i)
  refine ⟨fun X Y ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := X.exists_ofOrder_eq
  obtain ⟨s, hs, rfl⟩ := Y.exists_ofOrder_eq
  exact (ofOrder_eq_iff hι r s hr hs).mpr (essentialOrder_eq_of_duality R F hF hι r s
    (letI := r; (isQuasihereditary_def D).mp hr).1 (letI := s; (isQuasihereditary_def D).mp hs).1)

end TauCeti.StratifiedAlgebras
