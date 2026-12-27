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

local notation "A" => pathAlgebra k Q ⧸ I
local notation "X" => StringModule hm hle hw
local notation "Y" => StringModule hm hle hw'
local notation "B" => basis hm hle hw
local notation "B'" => basis hm hle hw'
local notation "B''" => basis hm hle hw''

/-- A graph map carries each matched basis vector to its partner. -/
theorem graphMap_apply_of_mem (C : Position.AdmissibleComponent w w')
    (x : Position w) (y : Position w')
    (h : Quot.mk Position.MatchingStep (x, y) = C.val) :
    graphMapBasis hm hle hw hw' C (B x) = B' y := by
  classical
  apply (B').ext_elem_iff.mpr
  intro z
  have he : Quot.mk Position.MatchingStep (x, z) = C.val ↔ y = z :=
    ⟨fun g => Position.right_unique hw' (C := C) h g, fun g => g ▸ h⟩
  rw [repr_graphMapBasis, Module.Basis.repr_self_apply]
  simp only [he]

/-- A graph map kills each basis vector outside its source interval. -/
theorem graphMap_apply_of_notMem (C : Position.AdmissibleComponent w w')
    (x : Position w) (h : ¬ ∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val) :
    graphMapBasis hm hle hw hw' C (B x) = 0 := by
  classical
  apply (B').ext_elem_iff.mpr
  intro y
  rw [repr_graphMapBasis, ite_eq_right (fun g => h ⟨y, g⟩), map_zero, zero_apply]

/-- The entry of a composite is the indicator of matching through a common middle cut. -/
theorem repr_graphMap_comp (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'') (x : Position w) (z : Position w'')
    [Decidable (∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val ∧
      Quot.mk Position.MatchingStep (y, z) = D.val)] :
    (B'').repr (((graphMapBasis hm hle hw' hw'' D).comp
      (graphMapBasis hm hle hw hw' C)) (B x)) z =
      if ∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val ∧
        Quot.mk Position.MatchingStep (y, z) = D.val then 1 else 0 := by
  classical
  rw [LinearMap.comp_apply]
  by_cases hx : ∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val
  · obtain ⟨y, hy⟩ := hx
    have he : (∃ t : Position w', Quot.mk Position.MatchingStep (x, t) = C.val ∧
        Quot.mk Position.MatchingStep (t, z) = D.val) ↔
        Quot.mk Position.MatchingStep (y, z) = D.val := by
      refine ⟨?_, fun g => ⟨y, hy, g⟩⟩
      rintro ⟨t, ht, g⟩
      obtain rfl := Position.right_unique hw' (C := C) hy ht
      exact g
    rw [graphMap_apply_of_mem hm hle hw hw' C x y hy, repr_graphMapBasis]
    simp only [he]
  · have hn : ¬ ∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val ∧
        Quot.mk Position.MatchingStep (y, z) = D.val := by
      rintro ⟨y, hy, -⟩
      exact hx ⟨y, hy⟩
    rw [graphMap_apply_of_notMem hm hle hw hw' C x hx, map_zero, map_zero,
      zero_apply, ite_eq_right hn]

/-- Structure constants in the graph map bases, evaluated at any representative
of the output component. This includes multiplication in the endomorphism algebra. -/
theorem graphMapBasis_repr_comp (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'') (E : Position.AdmissibleComponent w w'')
    (x : Position w) (z : Position w'')
    (h : Quot.mk Position.MatchingStep (x, z) = E.val)
    [Decidable (∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val ∧
      Quot.mk Position.MatchingStep (y, z) = D.val)] :
    (graphMapBasis hm hle hw hw'').repr
      ((graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C)) E =
      if ∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val ∧
        Quot.mk Position.MatchingStep (y, z) = D.val then 1 else 0 := by
  rw [graphMapBasis_repr_apply, homEquiv_apply hm hle hw hw'' _ E x z h,
    Module.Basis.coord_apply, repr_graphMap_comp]

private theorem ext_on_positions {g g' : X →ₗ[A] Y} (h : ∀ x, g (B x) = g' (B x)) :
    g = g' := by
  suffices g.restrictScalars k = g'.restrictScalars k from
    LinearMap.ext fun m => DFunLike.congr_fun this m
  apply (B).ext
  exact h

/-- A composite supported on a single overlap is its graph map. -/
theorem graphMap_comp_of_support (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'') (E : Position.AdmissibleComponent w w'')
    (h : ∀ (x : Position w) (z : Position w''), Quot.mk Position.MatchingStep (x, z) = E.val ↔
      ∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val ∧
        Quot.mk Position.MatchingStep (y, z) = D.val) :
    (graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C) =
      graphMapBasis hm hle hw hw'' E := by
  classical
  apply ext_on_positions hm hle hw hw''
  intro x
  apply (B'').ext_elem_iff.mpr
  intro z
  rw [repr_graphMap_comp, repr_graphMapBasis]
  simp only [h x z]

/-- Disjoint middle intervals give the zero map. -/
theorem graphMap_comp_of_disjoint (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'')
    (h : ¬ ∃ (x : Position w) (y : Position w') (z : Position w''),
      Quot.mk Position.MatchingStep (x, y) = C.val ∧
        Quot.mk Position.MatchingStep (y, z) = D.val) :
    (graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C) = 0 := by
  classical
  apply ext_on_positions hm hle hw hw''
  intro x
  apply (B'').ext_elem_iff.mpr
  intro z
  have hn : ¬ ∃ y : Position w', Quot.mk Position.MatchingStep (x, y) = C.val ∧
      Quot.mk Position.MatchingStep (y, z) = D.val := by
    rintro ⟨y, hy, hz⟩
    exact h ⟨x, y, z, hy, hz⟩
  rw [repr_graphMap_comp, ite_eq_right hn,
    LinearMap.zero_apply, map_zero, zero_apply]

/-- The diagonal overlap acts as the identity. -/
theorem graphMap_id_of_support (C : Position.AdmissibleComponent w w)
    (h : ∀ x y : Position w, Quot.mk Position.MatchingStep (x, y) = C.val ↔ x = y) :
    graphMapBasis hm hle hw hw C = LinearMap.id := by
  apply ext_on_positions hm hle hw hw
  intro x
  exact graphMap_apply_of_mem hm hle hw hw C x x ((h x x).mpr rfl)

end TauCeti.PathAlgebra.StringModule
