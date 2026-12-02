/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Determinant.Endomorphism
public import TauCeti.Topology.VectorBundle.Orientation.LocalSystem
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Naturality

/-!
# Automorphisms of a vector bundle on the homology of its Thom pair

Let `E → B` be a real vector bundle of rank `r` with Thom pair `(E, E₀)`, and let
`φ b : E_b ≃ E_b` be a fibrewise automorphism whose total-space map is continuous, with map of
Thom pairs `Φ : (E, E₀) ⟶ (E, E₀)` (`TauCeti.thomPairMapOfFiberwise`). Over every commutative
ring `k`, `ℤ` included, and with no orientation of `E`, this file computes the action of `Φ` on
the relative homology `Hₙ(E, E₀; k)` from the signs of the determinants of the `φ b`:

* if every `φ b` has positive determinant, `Φ_*` is the identity
  (`TauCeti.singularHomologyMap_thomPairMapOfFiberwise_eq_id_of_det_pos`);
* if every `φ b` has negative determinant, `Φ_*` is `-1`
  (`TauCeti.singularHomologyMap_thomPairMapOfFiberwise_eq_neg_id_of_det_neg`);
* over a preconnected base one of the two holds
  (`TauCeti.singularHomologyMap_thomPairMapOfFiberwise_eq_id_or_eq_neg_id`).

The first statement does not come from a homotopy: an automorphism with positive determinants
need not be homotopic to the identity through automorphisms. On the trivial plane bundle over the
circle, the rotation by the angle `θ` on the fibre over `e^{iθ}` is such an automorphism, since the
loop of rotations generates the fundamental group of the group of matrices of positive determinant.

The proof reads `Φ_*` through the Thom isomorphism with orientation-twisted coefficients
`Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)`
(`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyIsoTwistedHomologyOfClass`), which is
natural along `φ` with the change of coefficients along the isomorphism `o(E) ≅ o(E)` induced by
`φ` on the bottom
(`thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise`, in
the namespace `TauCeti.VectorBundleOrientationCover`).
That isomorphism of orientation local systems is `1` on the fibre over `b` when `det (φ b) > 0`
and `-1` when `det (φ b) < 0`
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise_eq_refl_of_det_pos`,
`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise_hom_eq_neg_id_of_det_neg`).
Below the rank the homology of the Thom pair vanishes (`TauCeti.isZero_singularHomology_thomPair`).

For an oriented bundle and an orientation-preserving `φ`, the cohomology form of the first
statement is the naturality of the Thom class
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_thomClass`); the
statements here need no orientation, so they apply for instance to the negative normal bundle of a
Morse–Bott critical submanifold, which need not be orientable, when two choices of data identify
it with itself by a fibrewise automorphism.

## Main results

* `TauCeti.singularHomologyMap_thomPairMapOfFiberwise_eq_id_of_det_pos`: an automorphism with
  positive determinants acts trivially on the homology of the Thom pair.
* `TauCeti.singularHomologyMap_thomPairMapOfFiberwise_eq_neg_id_of_det_neg`: an automorphism
  with negative determinants acts by `-1`.
* `TauCeti.singularHomologyMap_thomPairMapOfFiberwise_eq_id_or_eq_neg_id`: over a preconnected
  base an automorphism acts by `1` or by `-1`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism) and §12 (the orientation double cover and twisted
  coefficients).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 3.H (local
  coefficients) and Section 4.D (the Thom isomorphism).
-/

public section

noncomputable section

open Bundle CategoryTheory Module
open TauCeti.LocalCoefficientSystem TauCeti.VectorBundleOrientationCover

namespace TauCeti

universe w

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {φ : ∀ b, E b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
  (k : Type w) [CommRing k]

/-- On the homology of the Thom pair, a fibrewise automorphism `φ` with map of Thom pairs `Φ` acts
as it acts on the homology twisted by the orientation local system: if the change of coefficients
along the isomorphism `o(E) ≅ o(E)` induced by `φ` is `c • 𝟙` for a scalar `c` of `ℤ`, then `Φ_*`
is `c • 𝟙` in every degree. -/
private theorem singularHomologyMap_thomPairMapOfFiberwise_eq_zsmul_id (c : ℤ)
    (hc : ∀ p, twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise
      k (Fintype.card_fin (finrank ℝ F)) (Fintype.card_fin _) hφ).inv p = c • 𝟙 _)
    (n : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
      (ModuleCat.of k k) n = c • 𝟙 _ := by
  -- Below the rank the homology of the Thom pair vanishes.
  rcases lt_or_ge n (finrank ℝ F) with hn | hn
  · exact (isZero_singularHomology_thomPair _ hn).eq_of_src _ _
  obtain ⟨p, rfl⟩ : ∃ p, n = p + finrank ℝ F := ⟨n - finrank ℝ F, by omega⟩
  -- Read `Φ_*` through the twisted Thom isomorphism `T` of the Thom class normalized by an
  -- orientation `ω` of the model fibre; it is natural along `φ`.
  have hι : Fintype.card (Fin (finrank ℝ F)) = finrank ℝ F := Fintype.card_fin _
  let ω : Orientation ℝ F (Fin (finrank ℝ F)) := (Module.finBasis ℝ F).orientation
  let T := thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k (twistedThomClass F E k hι ω)
    (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p
  have h :=
    thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise
      hι hφ k ω p
  rw [hc p, Preadditive.comp_zsmul, Category.comp_id] at h
  -- `T` is an isomorphism, so it cancels.
  exact (cancel_mono T.hom).1 (h.trans (by rw [Preadditive.zsmul_comp, Category.id_comp]))

/-- **An automorphism of positive determinant acts trivially on the homology of the Thom pair.**
Let `φ b : E_b ≃ E_b` be a fibrewise automorphism of a real vector bundle, with continuous
total-space map and map of Thom pairs `Φ : (E, E₀) ⟶ (E, E₀)`. If every `φ b` has positive
determinant, then `Φ_*` is the identity of `Hₙ(E, E₀; k)` in every degree `n`, over every
commutative ring `k` and with no orientation of `E`. -/
theorem singularHomologyMap_thomPairMapOfFiberwise_eq_id_of_det_pos
    (h : ∀ b, 0 < LinearMap.det ((φ b).toLinearEquiv : E b →ₗ[ℝ] E b)) (n : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
      (ModuleCat.of k k) n = 𝟙 _ := by
  refine (singularHomologyMap_thomPairMapOfFiberwise_eq_zsmul_id hφ k 1 (fun p ↦ ?_) n).trans
    (one_smul ℤ _)
  rw [signLocalSystemIsoOfFiberwise_eq_refl_of_det_pos _ hφ h, Iso.refl_inv,
    twistedHomologyCoefficientMap_id, one_smul]

/-- **An automorphism of negative determinant acts by `-1` on the homology of the Thom pair.**
Let `φ b : E_b ≃ E_b` be a fibrewise automorphism of a real vector bundle, with continuous
total-space map and map of Thom pairs `Φ : (E, E₀) ⟶ (E, E₀)`. If every `φ b` has negative
determinant, then `Φ_*` is `-1` on `Hₙ(E, E₀; k)` in every degree `n`, over every commutative ring
`k` and with no orientation of `E`. -/
theorem singularHomologyMap_thomPairMapOfFiberwise_eq_neg_id_of_det_neg
    (h : ∀ b, LinearMap.det ((φ b).toLinearEquiv : E b →ₗ[ℝ] E b) < 0) (n : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
      (ModuleCat.of k k) n = -𝟙 _ := by
  refine (singularHomologyMap_thomPairMapOfFiberwise_eq_zsmul_id hφ k (-1) (fun p ↦ ?_) n).trans
    (by rw [neg_smul, one_smul])
  rw [signLocalSystemIsoOfFiberwise_inv_eq_neg_id_of_det_neg _ hφ h,
    twistedHomologyCoefficientMap_neg, twistedHomologyCoefficientMap_id, neg_smul, one_smul]

/-- **Over a preconnected base, an automorphism acts by `±1` on the homology of the Thom pair.**
Let `φ b : E_b ≃ E_b` be a fibrewise automorphism of a real vector bundle over a preconnected
base, with continuous total-space map and map of Thom pairs `Φ : (E, E₀) ⟶ (E, E₀)`. Then either
`Φ_*` is the identity of `Hₙ(E, E₀; k)` in every degree `n`, or it is `-1` in every degree, over
every commutative ring `k` and with no orientation of `E`: the first when `φ` preserves the
orientations of the fibres, the second when it reverses them. -/
theorem singularHomologyMap_thomPairMapOfFiberwise_eq_id_or_eq_neg_id [PreconnectedSpace B] :
    (∀ n, TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
      (ModuleCat.of k k) n = 𝟙 _) ∨
      ∀ n, TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) n = -𝟙 _ :=
  (forall_det_pos_or_forall_det_neg_of_fiberwise hφ).imp
    (singularHomologyMap_thomPairMapOfFiberwise_eq_id_of_det_pos hφ k)
    (singularHomologyMap_thomPairMapOfFiberwise_eq_neg_id_of_det_neg hφ k)

end TauCeti
