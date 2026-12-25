/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.ConvexSpace.SimplexHorn
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
import TauCeti.Geometry.Convex.ConvexSpace.Cube
import TauCeti.Topology.Homotopy.Lifting.Relative

/-!
# Lifting a simplex from a prescribed horn

A Serre fibration lifts homotopies on the product of a cube with any finite simplex, which is a
retract of a cube, hence on any finite simplex, and admits lifts relative to every horn. The horn
is a zero-set strong deformation retract, so the relative lifting theorem applies to this pair.

Homotopies are also lifted on the product of a cube and a finite simplex, so composition with a
Serre fibration is a Serre fibration between the spaces of maps out of a finite simplex.

## References

* J. Lurie, [*Kerodon*, Proposition 3.6.6.5](https://kerodon.net/tag/021V),
  for the use of the minimum non-apex weight in lifting relative to a horn.
  The retraction `hornRetraction` and the deformation `hornDeformationRetraction`
  are from `TauCeti.Geometry.Convex.ConvexSpace.SimplexHorn`.
-/

public section

open CategoryTheory Convexity Convexity.StdSimplex unitInterval

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

/-- A Serre fibration has the homotopy lifting property with respect to the product of a cube and a
finite simplex, which is a retract of a cube. -/
theorem hasHomotopyLiftingProperty_cube_prod_stdSimplex (hp : serreFibrations p) (n : ℕ)
    (ι : Type*) [Finite ι] :
    HasHomotopyLiftingProperty p ((Fin n → I) × StdSimplex ℝ ι) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    intro f H _
    exact ⟨f.comp ContinuousMap.snd, funext fun z ↦ (not_nonempty_iff.mpr h z.2.2.nonempty).elim,
      fun _ ↦ rfl⟩
  | inr h =>
    obtain ⟨a⟩ := h
    let := Fintype.ofFinite ι
    have hc := (mem_serreFibrations_iff_cube.mp hp (Fintype.card (Fin n ⊕ ι))).of_homeomorph
      ((Homeomorph.sumArrowHomeomorphProdArrow (ι := Fin n) (ι' := ι) (X := I)).symm.trans
        (Homeomorph.piCongrLeft (Y := fun _ ↦ I) (Fintype.equivFin (Fin n ⊕ ι))))
    exact hc.of_retract ((ContinuousMap.id _).prodMap cubeCoordinates)
      ((ContinuousMap.id _).prodMap (cubeRetraction a))
      fun x ↦ Prod.ext rfl (cubeRetraction_cubeCoordinates a x.2)

/-- A Serre fibration lifts homotopies parametrized by any finite simplex. -/
theorem hasHomotopyLiftingProperty_stdSimplex (hp : serreFibrations p) (ι : Type*) [Finite ι] :
    HasHomotopyLiftingProperty p (StdSimplex ℝ ι) :=
  (hasHomotopyLiftingProperty_cube_prod_stdSimplex hp 0 ι).of_homeomorph
    (Homeomorph.uniqueProd (Fin 0 → I) _).symm

/-- A Serre fibration admits lifts against the inclusion of any horn into a simplex. -/
theorem exists_lift_horn_of_mem_serreFibrations (hp : serreFibrations p)
    {ι : Type*} [Finite ι] [Nontrivial ι] (a : ι)
    (f : C(horn a, E)) (g : C(StdSimplex ℝ ι, B))
    (h : ∀ x : horn a, p (f x) = g x) :
    ∃ F : C(StdSimplex ℝ ι, E), p ∘ F = g ∧ ∀ x : horn a, F x = f x := by
  let := Fintype.ofFinite ι
  exact (hasHomotopyLiftingProperty_stdSimplex hp ι).zeroSetSDR_liftingInclusion
    (hornReturnTime a) (fun _ ↦ hornReturnTime_eq_zero_iff)
    (hornRetraction a) ⟨hornDeformationRetraction a⟩ f g h

/-- Composition with a Serre fibration is a Serre fibration between spaces of maps out of a finite
simplex. -/
theorem mem_serreFibrations_postcomp_stdSimplex (hp : serreFibrations p) (ι : Type) [Finite ι] :
    serreFibrations
      (_root_.TopCat.ofHom ⟨fun f : C(StdSimplex ℝ ι, E) ↦ p.hom.comp f, by fun_prop⟩) := by
  rw [mem_serreFibrations_iff_cube]
  exact fun n ↦ (hasHomotopyLiftingProperty_cube_prod_stdSimplex hp n ι).postcomp

end TauCeti.TopCat
