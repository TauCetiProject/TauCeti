/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Prod

/-!
# Trivial representations in the continuous representation ring

A monoid acting trivially on a finite-dimensional normed space `V` gives the class
`dim V • 1` in the representation ring `TauCeti.contRepRing 𝕜 G`: the trivial line is the unit of
the ring, and a trivial representation is a direct sum of `dim V` trivial lines. So the image of
`ℤ` in `R(G)` consists of the virtual trivial representations, the elements that come from the
representation ring of the trivial group by letting `G` act trivially.

## Main statements

* `ContRepresentation.contRepRing_of_trivial_self`: the trivial line represents `1`.
* `ContRepresentation.contRepRing_of_trivial`: a trivial representation on `V` represents
  `finrank 𝕜 V`.
* `ContRepresentation.contRepRing_of_of_forall_apply_eq_self`: so does any continuous
  representation on `V` in which every element acts as the identity.
-/

public section

open CategoryTheory TauCeti

namespace ContRepresentation

variable {𝕜 G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G]

/-- **The trivial line is the unit** of the representation ring of continuous representations. -/
theorem contRepRing_of_trivial_self (h : Continuous (trivial 𝕜 G 𝕜)) :
    (SplitK0.of (ContFDRep.ofContRepresentation (trivial 𝕜 G 𝕜) h) : contRepRing 𝕜 G) = 1 := by
  rw [SplitK0.one_def]
  exact SplitK0.of_congr <| (FDRep.isContinuous 𝕜 G).isoMk <|
    eqToIso (ContFDRep.ofContRepresentation_obj _ _) ≪≫
      (FDRep.ofShrinkEquiv (trivial 𝕜 G 𝕜).toRepresentation).toFDRepIso

/-- **A trivial representation is `dim V` copies of the trivial line**: in the representation ring
of continuous representations, the class of the trivial representation on a finite-dimensional
normed space `V` is `finrank 𝕜 V`. -/
@[simp]
theorem contRepRing_of_trivial {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] (h : Continuous (trivial 𝕜 G V)) :
    (SplitK0.of (ContFDRep.ofContRepresentation (trivial 𝕜 G V) h) : contRepRing 𝕜 G) =
      Module.finrank 𝕜 V := by
  -- First the coordinate spaces `Fin n → 𝕜`, splitting off one coordinate at a time.
  have key : ∀ n : ℕ, (SplitK0.of (ContFDRep.ofContRepresentation (trivial 𝕜 G (Fin n → 𝕜))
      (continuous_trivial 𝕜 G _)) : contRepRing 𝕜 G) = n := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact SplitK0.of_eq_zero_of_isZero (ContFDRep.isZero_ofContRepresentation _ _)
    | succ n ih =>
      have hprod : Continuous ((trivial 𝕜 G 𝕜).prod (trivial 𝕜 G (Fin n → 𝕜))) :=
        continuous_prod _ _ (continuous_trivial 𝕜 G 𝕜) (continuous_trivial 𝕜 G _)
      rw [SplitK0.of_congr (ContFDRep.ofContRepresentationIso
          (Fin.consLinearEquiv 𝕜 fun _ : Fin (n + 1) ↦ 𝕜).symm (fun _ _ ↦ by simp [prod_apply])
          (continuous_trivial 𝕜 G _) hprod),
        contRepRing_of_prod, contRepRing_of_trivial_self, ih, Nat.cast_succ, add_comm]
  let e := (Module.finBasis 𝕜 V).equivFun
  rw [SplitK0.of_congr (ContFDRep.ofContRepresentationIso e (fun _ _ ↦ by simp) h
    (continuous_trivial 𝕜 G _)), key]

/-- **A representation acting trivially is `dim V` copies of the trivial line**: if every element
of `G` acts as the identity, the class of a continuous representation `π` on a finite-dimensional
normed space `V` is `finrank 𝕜 V`. -/
theorem contRepRing_of_of_forall_apply_eq_self {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (h : ∀ g v, π g v = v) :
    (SplitK0.of (ContFDRep.ofContRepresentation π hπ) : contRepRing 𝕜 G) =
      Module.finrank 𝕜 V := by
  rw [SplitK0.of_congr (ContFDRep.ofContRepresentationIso (LinearEquiv.refl 𝕜 V)
    (fun g v ↦ by simp [h]) hπ (continuous_trivial 𝕜 G V)), contRepRing_of_trivial]

end ContRepresentation
