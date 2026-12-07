/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.Topology.CWComplex.Classical.Sphere.Subtype

/-!
# The circle has finite CW type

The unit circle `Circle` is the unit sphere of `ℂ` (`Circle.homeomorphSphere`), and an additive
circle `AddCircle p` of nonzero period is homeomorphic to it (`AddCircle.homeomorphCircle`).  The
minimal CW structure on spheres (`TauCeti.finiteCWType_sphere`) therefore gives both finite CW
type, and with `TauCeti.FiniteCWType.pi` so does every torus `∀ i, AddCircle (p i)` over a finite
index type.

The additive circle also carries an explicit CW structure on the whole space, with one `0`-cell at
`0` and one `1`-cell (`TauCeti.addCircleCWComplex`): the two-cell decomposition of the unit
circle of the Euclidean plane (`TauCeti.sphereSpaceCWComplex`), carried to `AddCircle p` by a
homeomorphism sending its pole to `0`. Its `0`-skeleton is `{0}`
(`TauCeti.skeletonLT_addCircleCWComplex_one`) and its `1`-skeleton is everything
(`TauCeti.skeletonLT_addCircleCWComplex_two`). This is the form of a CW structure on a base space
that Brown's twisted complexes and their Serre spectral sequences consume, with the base point
`0` as the `0`-cell.

## Main declarations

* `TauCeti.finiteCWType_circle`: `Circle` has finite CW type.
* `TauCeti.finiteCWType_addCircle`: `AddCircle p` has finite CW type for `p ≠ 0`.
* `TauCeti.addCircleCWComplex`: the CW structure on `AddCircle p` with one `0`-cell at `0` and one
  `1`-cell.
-/

public section

open Metric Set Topology Topology.RelCWComplex

namespace TauCeti

/-- The unit circle `Circle` has finite CW type, being the unit sphere of `ℂ`. -/
instance finiteCWType_circle : FiniteCWType Circle :=
  Circle.homeomorphSphere.finiteCWType

/-- An additive circle `AddCircle p` of nonzero period has finite CW type, being homeomorphic to
the unit circle. -/
instance finiteCWType_addCircle (p : ℝ) [NeZero p] : FiniteCWType (AddCircle p) :=
  (AddCircle.homeomorphCircle (NeZero.ne p)).finiteCWType

/-! ### The two-cell decomposition of the additive circle -/

section TwoCell

noncomputable section

variable (p : ℝ) [NeZero p]

/-- A homeomorphism from the unit circle of the Euclidean plane onto `AddCircle p` sending the pole
of its two-cell decomposition to `0`: the identification with `Circle` and then with `AddCircle p`,
followed by the translation that moves the image of the pole to `0`. -/
private def sphereHomeomorphAddCircle :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ AddCircle p :=
  let e := EuclideanSpace.sphereHomeomorphCircle.trans
    (AddCircle.homeomorphCircle (NeZero.ne p)).symm
  e.trans (Homeomorph.addRight (-e (spherePolePoint (n := 1) (Fintype.card_fin 2))))

private theorem sphereHomeomorphAddCircle_spherePolePoint :
    sphereHomeomorphAddCircle p (spherePolePoint (n := 1) (Fintype.card_fin 2)) = 0 := by
  simp [sphereHomeomorphAddCircle]

/-- **The CW structure on the additive circle** with one `0`-cell at `0` and one `1`-cell: the
two-cell decomposition of the unit circle of the Euclidean plane, carried to `AddCircle p` by a
homeomorphism sending its pole to `0`. -/
@[instance_reducible]
def addCircleCWComplex : CWComplex (univ : Set (AddCircle p)) :=
  letI := sphereSpaceCWComplex (n := 1) (Fintype.card_fin 2)
  letI := (sphereHomeomorphAddCircle p).isClosedEmbedding.relCWComplex
    (C := (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) (D := ∅)
    (C' := (univ : Set (AddCircle p))) (D' := ∅)
    (image_univ_of_surjective (sphereHomeomorphAddCircle p).surjective) (image_empty _)
  RelCWComplex.toCWComplex univ

/-- The skeleta of the CW structure on the additive circle are the images of the skeleta of the
two-cell decomposition of the unit circle of the Euclidean plane. -/
private theorem coe_skeletonLT_addCircleCWComplex (n : ℕ∞) :
    letI := addCircleCWComplex p
    (skeletonLT (univ : Set (AddCircle p)) n : Set (AddCircle p)) =
      letI := sphereSpaceCWComplex (n := 1) (Fintype.card_fin 2)
      sphereHomeomorphAddCircle p ''
        (skeletonLT (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) n) :=
  letI := sphereSpaceCWComplex (n := 1) (Fintype.card_fin 2)
  (sphereHomeomorphAddCircle p).isClosedEmbedding.coe_skeletonLT_relCWComplex
    (C := (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) (D := ∅)
    (C' := (univ : Set (AddCircle p))) (D' := ∅)
    (image_univ_of_surjective (sphereHomeomorphAddCircle p).surjective) (image_empty _) n

/-- The `0`-skeleton of the CW structure on the additive circle, `skeletonLT 1`, is the point
`0`. -/
theorem skeletonLT_addCircleCWComplex_one :
    letI := addCircleCWComplex p
    (skeletonLT (univ : Set (AddCircle p)) 1 : Set (AddCircle p)) = {0} := by
  rw [coe_skeletonLT_addCircleCWComplex,
    skeletonLT_sphereSpaceCWComplex (n := 1) (Fintype.card_fin 2) le_rfl le_rfl, image_singleton,
    sphereHomeomorphAddCircle_spherePolePoint]

/-- The `1`-skeleton of the CW structure on the additive circle, `skeletonLT 2`, is everything:
there are no cells of dimension greater than `1`. -/
theorem skeletonLT_addCircleCWComplex_two :
    letI := addCircleCWComplex p
    (skeletonLT (univ : Set (AddCircle p)) 2 : Set (AddCircle p)) = univ := by
  rw [coe_skeletonLT_addCircleCWComplex]
  exact (congrArg _ (skeletonLT_sphereSpaceCWComplex_eq_univ (n := 1) (Fintype.card_fin 2))).trans
    (image_univ_of_surjective (sphereHomeomorphAddCircle p).surjective)

end

end TwoCell

end TauCeti
