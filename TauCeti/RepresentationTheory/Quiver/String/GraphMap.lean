/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Hom
public import TauCeti.RepresentationTheory.Quiver.String.Interval

/-!
# Coordinates of finite string graph maps

Each graph map acts as a partial matching of basis vectors. Evaluating a composite at
one pair of cuts therefore gives the corresponding structure constant, including for
endomorphisms. The calculation works over any commutative coefficient ring.
-/

public section

namespace TauCeti.PathAlgebra.StringModule

open _root_.Quiver
open _root_.Quiver.Path (Position)

universe u v t

variable {Q : Type u} [Quiver.{v} Q] [Finite Q] {a b c d e f : Symmetrify Q}
variable {w : Path a b} {w' : Path c d} {w'' : Path e f}
variable {k : Type t} [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
variable (hm : IsMonomialIdeal I) (hle : I ≤ arrowIdeal k Q)
variable (hw : IsString I w) (hw' : IsString I w') (hw'' : IsString I w'')

local notation "B" => basis hm hle hw
local notation "B'" => basis hm hle hw'
local notation "B''" => basis hm hle hw''

/-- A graph map carries each matched basis vector to its partner. -/
theorem graphMapBasis_apply_of_mem (C : Position.AdmissibleComponent w w')
    (x : Position w) (y : Position w')
    (h : Quot.mk Position.MatchingStep (x, y) = C.val) :
    graphMapBasis hm hle hw hw' C (B x) = B' y := by
  classical
  apply (B').ext_elem_iff.mpr
  intro z
  have he : Quot.mk Position.MatchingStep (x, z) = C.val ↔ y = z :=
    ⟨fun g => Position.right_unique hw'.reduced (C := C.val) h g, fun g => g ▸ h⟩
  rw [repr_graphMapBasis, Module.Basis.repr_self_apply]
  simp only [he]

/-- A graph map kills each basis vector outside its source interval. -/
theorem graphMapBasis_apply_eq_zero_of_notMem (C : Position.AdmissibleComponent w w')
    (x : Position w) (h : ¬ ∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val) :
    graphMapBasis hm hle hw hw' C (B x) = 0 := by
  classical
  apply (B').ext_elem_iff.mpr
  intro y
  rw [repr_graphMapBasis, ite_eq_right (fun g => h ⟨y, g⟩), map_zero, zero_apply]

/-- The entry of a composite is the indicator of matching through a common middle cut. -/
theorem repr_graphMapBasis_comp (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'') (x : Position w) (z : Position w'')
    [Decidable (Position.Through C D (x, z))] :
    (B'').repr (((graphMapBasis hm hle hw' hw'' D).comp
      (graphMapBasis hm hle hw hw' C)) (B x)) z =
      if Position.Through C D (x, z) then 1 else 0 := by
  classical
  rw [LinearMap.comp_apply]
  by_cases hx : ∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val
  · obtain ⟨y, hy⟩ := hx
    have he : Position.Through C D (x, z) ↔ Quot.mk Position.MatchingStep (y, z) = D.val := by
      rw [Position.through_iff]
      refine ⟨?_, fun g => ⟨y, hy, g⟩⟩
      rintro ⟨t, ht, g⟩
      obtain rfl := Position.right_unique hw'.reduced (C := C.val) hy ht
      exact g
    rw [graphMapBasis_apply_of_mem hm hle hw hw' C x y hy, repr_graphMapBasis]
    simp only [he]
  · have hn : ¬ Position.Through C D (x, z) := by
      rw [Position.through_iff]
      rintro ⟨y, hy, -⟩
      exact hx ⟨y, hy⟩
    rw [graphMapBasis_apply_eq_zero_of_notMem hm hle hw hw' C x hx, map_zero, map_zero,
      zero_apply, ite_eq_right hn]

/-- Structure constants in the graph map bases, evaluated at any representative
of the output component. This includes multiplication in the endomorphism algebra. -/
theorem graphMapBasis_repr_comp (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'') (E : Position.AdmissibleComponent w w'')
    (x : Position w) (z : Position w'')
    (h : Quot.mk Position.MatchingStep (x, z) = E.val)
    [Decidable (Position.Through C D (x, z))] :
    (graphMapBasis hm hle hw hw'').repr
      ((graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C)) E =
      if Position.Through C D (x, z) then 1 else 0 := by
  rw [graphMapBasis_repr_apply, homEquiv_apply hm hle hw hw'' _ E x z h,
    Module.Basis.coord_apply, repr_graphMapBasis_comp]

/-- A composite supported on a single overlap is its graph map. -/
theorem graphMapBasis_comp_eq_of_forall_iff_through (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'') (E : Position.AdmissibleComponent w w'')
    (h : ∀ (x : Position w) (z : Position w''), Quot.mk Position.MatchingStep (x, z) = E.val ↔
      Position.Through C D (x, z)) :
    (graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C) =
      graphMapBasis hm hle hw hw'' E := by
  classical
  apply ext_on_positions hm hle hw
  intro x
  apply (B'').ext_elem_iff.mpr
  intro z
  rw [repr_graphMapBasis_comp, repr_graphMapBasis]
  simp only [h x z]

/-- Disjoint middle intervals give the zero map. -/
theorem graphMapBasis_comp_eq_zero_of_not_exists_through (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'')
    (h : ¬ ∃ p, Position.Through C D p) :
    (graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C) = 0 := by
  classical
  apply ext_on_positions hm hle hw
  intro x
  apply (B'').ext_elem_iff.mpr
  intro z
  have hn : ¬ Position.Through C D (x, z) := fun hp => h ⟨_, hp⟩
  rw [repr_graphMapBasis_comp, ite_eq_right hn,
    LinearMap.zero_apply, map_zero, zero_apply]

/-- The diagonal overlap acts as the identity. -/
theorem graphMapBasis_eq_id_of_forall_iff (C : Position.AdmissibleComponent w w)
    (h : ∀ x y : Position w, Quot.mk Position.MatchingStep (x, y) = C.val ↔ x = y) :
    graphMapBasis hm hle hw hw C = LinearMap.id := by
  apply ext_on_positions hm hle hw
  intro x
  exact graphMapBasis_apply_of_mem hm hle hw hw C x x ((h x x).mpr rfl)

end TauCeti.PathAlgebra.StringModule
