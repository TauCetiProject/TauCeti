/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.Simple
public import TauCeti.LinearAlgebra.Dual.Opposite.Transfer
public import TauCeti.RepresentationTheory.Species.Field

/-!
# Modulations and species over a field

A modulation equips a division-ring species with positive weights balancing its
relative valuation and a bimodule isomorphism between the two duals of each arrow.
The scalar identifications on both ends must be the identity.

For a species over `k`, the vertex dimensions supply the weights. Choose one
symmetric Frobenius functional per vertex and use it to identify both duals
of each arrow with the ground dual. Symmetry gives equivariance at each end.
This construction works over imperfect fields and for arbitrary vertex sets.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*,
Definitions 3.1 and 3.3, Lemma 3.5 and the construction on objects in
Proposition 3.6 (arXiv:1109.2107v1, Definitions 2.1 and 2.3, Lemma 2.5
and Proposition 2.6).
-/

public noncomputable section

open MulOpposite

namespace TauCeti

namespace Species.Arrow

variable {k : Type*} [Field k] (X : Arrow)
  [Algebra k X.left] [Algebra k X.right] [Module k X.carrier]
  [IsScalarTower k X.left X.carrier] [IsScalarTower k X.rightᵐᵒᵖ X.carrier]
  [FiniteDimensional k X.left] [FiniteDimensional k X.right]
  {φ : X.left →ₗ[k] k} {ψ : X.right →ₗ[k] k}
  (hφ : φ.IsSymmetricFrobeniusFunctional) (hψ : ψ.IsSymmetricFrobeniusFunctional)

/-- Identify the two bimodule duals via the ground dual, using a symmetric
Frobenius functional on each endpoint. The arrow need not be finite. -/
def dualIsoOfFrobenius : X.leftDual.Iso X.rightDual := by
  have hl : Function.Bijective (φ.smulPairing X.left) := by
    convert hφ.isFrobeniusFunctional.isPerfPair.bijective_right using 1
    ext x a
    simp
  have hr : Function.Bijective (ψ.smulPairing X.rightᵐᵒᵖ) := by
    convert (opLinearEquiv k (M := X.right)).symm.dualMap.bijective.comp
      hψ.isFrobeniusFunctional.isPerfPair.bijective_left using 1
    ext x a
    simp
  let L := φ.homTransferEquiv (M := X.carrier) hl
  let R := ψ.homTransferEquiv (M := X.carrier) hr
  refine
    { left := .refl _
      right := .refl _
      map := (L.trans R.symm).toAddEquiv
      map_left := ?_
      map_right := ?_ }
  · intro d f
    apply R.injective
    rw [ψ.homTransferEquiv_smul hr hψ.apply_mul_comm]
    ext m
    simp [L, R]
  · intro a f
    apply R.injective
    ext m
    simpa [L, R] using LinearMap.congr_fun
      (φ.homTransferEquiv_op_smul hl hφ.apply_mul_comm a f) m

@[simp]
theorem dualIsoOfFrobenius_left :
    (X.dualIsoOfFrobenius hφ hψ).left = RingEquiv.refl X.right := (rfl)

@[simp]
theorem dualIsoOfFrobenius_right :
    (X.dualIsoOfFrobenius hφ hψ).right = RingEquiv.refl X.left := (rfl)

/-- The comparison has the same value after applying the two endpoint functionals. -/
@[simp]
theorem apply_dualIsoOfFrobenius_map_apply (f : X.leftDual.carrier) (m : X.carrier) :
    ψ ((X.dualIsoOfFrobenius hφ hψ).map f m) = φ (f m) := by
  simp [dualIsoOfFrobenius]

/-- The inverse comparison also respects the two endpoint functionals. -/
@[simp]
theorem apply_dualIsoOfFrobenius_map_symm_apply (g : X.rightDual.carrier) (m : X.carrier) :
    φ ((X.dualIsoOfFrobenius hφ hψ).map.symm g m) = ψ (g m) := by
  simp [dualIsoOfFrobenius]

end Species.Arrow

/-- Modulation data for a species. The isomorphisms fix both division rings,
so they are bimodule isomorphisms over the original endpoints. -/
@[ext]
structure Species.Modulation {ι : Type*} (S : Species ι) where
  /-- Positive integer weights on the vertices. -/
  weight : ι → ℕ
  /-- Each weight is strictly positive. -/
  weight_pos : ∀ i, 0 < weight i
  /-- The weights symmetrize the relative valuation. -/
  balance : ∀ i j, weight i * (S.valuation i j).1 = weight j * (S.valuation i j).2
  /-- A comparison of the two duals for each arrow. -/
  dualIso : ∀ i j, (S.arrowAt i j).leftDual.Iso (S.arrowAt i j).rightDual
  /-- On the duals, the source acts on the left. -/
  dualIso_left : ∀ i j, (dualIso i j).left = RingEquiv.refl (S.D i)
  /-- On the duals, the target acts on the right. -/
  dualIso_right : ∀ i j, (dualIso i j).right = RingEquiv.refl (S.D j)

attribute [simp] Species.Modulation.dualIso_left Species.Modulation.dualIso_right

namespace FieldSpecies

variable {k ι : Type*} [Field k] (S : FieldSpecies k ι)

/-- Choose a single symmetric Frobenius functional for all arrows incident to a vertex. -/
def vertexFunctional (i : ι) : S.D i →ₗ[k] k :=
  ((isSymmetricFrobenius_iff k (S.D i)).mp
    (isSymmetricFrobenius_of_isSimpleRing k (S.D i))).choose

/-- The vertex functional gives a symmetric nondegenerate pairing. -/
theorem isSymmetricFrobeniusFunctional_vertexFunctional (i : ι) :
    (S.vertexFunctional i).IsSymmetricFrobeniusFunctional :=
  ((isSymmetricFrobenius_iff k (S.D i)).mp
    (isSymmetricFrobenius_of_isSimpleRing k (S.D i))).choose_spec

/-- Forget the ground field, retaining its dimensions as weights and the comparisons
of bimodule duals induced by the chosen vertex functionals. -/
def toModulation : S.toSpecies.Modulation where
  weight i := Module.finrank k (S.D i)
  weight_pos _ := Module.finrank_pos
  balance := S.valuation_balance
  dualIso i j := (S.arrowAt i j).dualIsoOfFrobenius
    (S.isSymmetricFrobeniusFunctional_vertexFunctional j)
    (S.isSymmetricFrobeniusFunctional_vertexFunctional i)
  dualIso_left _ _ := Species.Arrow.dualIsoOfFrobenius_left ..
  dualIso_right _ _ := Species.Arrow.dualIsoOfFrobenius_right ..

@[simp]
theorem toModulation_weight (i : ι) :
    S.toModulation.weight i = Module.finrank k (S.D i) := (rfl)

@[simp]
theorem toModulation_dualIso (i j : ι) :
    S.toModulation.dualIso i j = (S.arrowAt i j).dualIsoOfFrobenius
      (S.isSymmetricFrobeniusFunctional_vertexFunctional j)
      (S.isSymmetricFrobeniusFunctional_vertexFunctional i) := (rfl)

/-- Evaluate the right dual obtained from the modulation against the source functional. -/
@[simp↓]
theorem vertexFunctional_toModulation_dualIso_map_apply (i j : ι)
    (f : (S.arrowAt i j).leftDual.carrier) (m : S.M i j) :
    S.vertexFunctional i ((S.toModulation.dualIso i j).map f m) =
      S.vertexFunctional j (f m) := by
  rw [toModulation_dualIso]
  exact (S.arrowAt i j).apply_dualIsoOfFrobenius_map_apply
    (S.isSymmetricFrobeniusFunctional_vertexFunctional j)
    (S.isSymmetricFrobeniusFunctional_vertexFunctional i) f m

/-- Evaluate the inverse comparison against the target functional. -/
@[simp↓]
theorem vertexFunctional_toModulation_dualIso_map_symm_apply (i j : ι)
    (g : (S.arrowAt i j).rightDual.carrier) (m : S.M i j) :
    S.vertexFunctional j ((S.toModulation.dualIso i j).map.symm g m) =
      S.vertexFunctional i (g m) := by
  rw [← vertexFunctional_toModulation_dualIso_map_apply, AddEquiv.apply_symm_apply]

end FieldSpecies

end TauCeti
