/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.SurvivingQuiver
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic

/-!
# Admissibility after deleting zero vertices and arrows

Relations of length zero or one obstruct admissibility. For a monomial ideal containing
a power of the arrow ideal, deleting the vertices and arrows in the ideal removes these
relations and gives an admissible ideal on the surviving quiver.
-/

public section

namespace TauCeti.PathAlgebra.SurvivingQuiver

universe u v w

variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)}

variable [I.IsTwoSided]

/-- If a two-sided monomial ideal contains a power of the arrow ideal, the induced
ideal on the surviving quiver is admissible. -/
theorem isAdmissibleIdeal_ideal (h : IsMonomialIdeal I) (hn : ∃ n : ℕ, arrowIdeal k Q ^ n ≤ I) :
    IsAdmissibleIdeal (ideal I) := by
  obtain ⟨n, hn⟩ := hn
  refine isAdmissibleIdeal_iff.mpr ⟨⟨n, ?_⟩, ?_⟩
  · intro p hp
    rw [ofPath_mem_ideal]
    apply hn
    apply mem_arrowIdeal_pow.mpr
    apply ofPath_mem_pathSpan
    exact hp.trans_eq ((inclusion I).toPrefunctor.length_mapTotalPath p).symm
  · intro x hx
    exact mem_arrowIdeal_pow.mpr (mem_pathSpan_iff.mpr fun p hp =>
      two_le_length_of_mem ((isMonomialIdeal_ideal h).mem_iff.mp hx p hp))

end TauCeti.PathAlgebra.SurvivingQuiver
