/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.AlternatingBasis
public import TauCeti.RingTheory.KoszulComplex.AlternatingProduct

/-!
# The signed shuffle formula for the alternating comparison map

The map computing the free abelian comparison sends the twisted
Alexander–Whitney expression to the signed shuffle expression on the
two images. This is a cochain identity and holds even for a pairing
that is not equivariant.
-/

public section

namespace TauCeti

open TauCeti.ExteriorAlgebra

universe u

variable {ι : Type} [LinearOrder ι] {k G : Type u} [CommRing k] [Group G]
  (g : ι → G) (hg : Pairwise fun i j ↦ Commute (g i) (g j))
  (A B C : Rep.{u} k G) (μ : A.V →+ B.V →+ C.V) {m n : ℕ}

theorem alternatingMap_cup (x : (Fin m → G) → A.V) (y : (Fin n → G) → B.V)
    (J : Finset ι) :
    ((alternatingMap C g hg).f (m + n) (fun t ↦ μ (x (t ∘ Fin.castAdd n))
      (B.ρ (Fin.partialProd t ⟨m, by omega⟩) (y (t ∘ Fin.natAdd m))))).val J =
    ∑ T ∈ J.powerset, (∏ j ∈ J \ T, basisEraseSign j T) •
      μ (((alternatingMap A g hg).f m x).val (J \ T))
        (B.ρ ((J \ T).noncommProd g (hg.set_pairwise _))
          (((alternatingMap B g hg).f n y).val T)) := by
  simp only [alternatingMap_apply A g hg, alternatingMap_apply B g hg,
    alternatingMap_apply C g hg]
  exact alternatingEval_cup g hg μ (fun a ↦ (B.ρ a).toAddMonoidHom) x y J

end TauCeti
