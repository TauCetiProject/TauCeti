/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Huber.TensorProduct.Completion

/-!
# Base change of completed rational localisations

Let `A → B` be an adic homomorphism of Huber rings and `A⟨T/s⟩` a completed rational localisation
of `A`. This file identifies the completed tensor ring `A⟨T/s⟩ ⊗̂_A B` with the completed rational
localisation `B⟨T'/s⟩`, where the numerators `T'` are the images of those in `T`. Both rings have
the same universal property for targets that are complete Hausdorff nonarchimedean commutative
rings: a continuous homomorphism to such a ring is determined by its restriction to `B`, and a
continuous homomorphism from `B` extends when `s` becomes a unit and the fractions `t / s` become
power-bounded.

## Main definitions

* `TauCeti.Huber.CompletedTensor.ratLocBaseChangeEquiv`:
  the isomorphism `A⟨T/s⟩ ⊗̂_A B ≃+* B⟨T'/s⟩`.

## Main results

* `TauCeti.Huber.CompletedTensor.isHomeomorph_ratLocBaseChangeEquiv`: it is a homeomorphism.
* `TauCeti.Huber.CompletedTensor.continuous_ratLocBaseChangeEquiv`,
  `TauCeti.Huber.CompletedTensor.continuous_ratLocBaseChangeEquiv_symm`:
  the two directions are continuous.
* `TauCeti.Huber.CompletedTensor.ratLocBaseChangeEquiv_inl`,
  `TauCeti.Huber.CompletedTensor.ratLocBaseChangeEquiv_inr`:
  it is the base change of `A → B` on the left factor and the structure map on the right factor.
* `TauCeti.Huber.CompletedTensor.ratLocBaseChangeEquiv_symm_algebraMap`: the inverse on `B`.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217 (1994),
  §3, proof of Proposition 3.7.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition and Definition 5.51.
-/

public section

namespace TauCeti.Huber

namespace CompletedTensor

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace B] [IsTopologicalRing B]
  [IsAdicHom (algebraMap A B)]
  (P : PairOfDefinition A) (T : Finset A) (s : A)
  (hden : P.HasDenominatorPower T s (Localization.Away s))
  (P' : PairOfDefinition B) (T' : Finset B)
  (hden' : P'.HasDenominatorPower T' (algebraMap A B s) (Localization.Away (algebraMap A B s)))
  (hT : (T' : Set B) = algebraMap A B '' T)

/-- The base change `A⟨T/s⟩ → B⟨T'/s⟩` of the structure map `A → B`. -/
private noncomputable def leftHom : ratLoc P T s hden →+* ratLoc P' T' (algebraMap A B s) hden' :=
  P.completionLocMap T s (Localization.Away s) hden P' (algebraMap A B)
    (IsAdicHom.continuousAt_zero inferInstance) T' (algebraMap A B s) (Localization.Away _) hden'
    rfl fun t ht ↦ by
      rw [← Finset.mem_coe, hT]
      exact Set.mem_image_of_mem _ ht

/-- The base change of `A → B` to the localisations is continuous. -/
private theorem continuous_leftHom : Continuous (leftHom P T s hden P' T' hden' hT) :=
  P.continuous_completionLocMap ..

/-- The base change of `A → B` to the localisations lies over `A → B`. -/
private theorem leftHom_comp_algebraMap :
    (leftHom P T s hden P' T' hden' hT).comp (algebraMap A _) =
      (algebraMap B _).comp (algebraMap A B) := by
  rw [algebraMap_ratLoc, algebraMap_ratLoc]
  exact P.completionLocMap_comp_toCompletionLoc ..

include hT in
/-- The coprojection of `B` satisfies the universal property of `B⟨T'/s⟩`. -/
private theorem exists_ofRatLoc : ∃ g : ratLoc P' T' (algebraMap A B s) hden' →+*
      CompletedTensor A (ratLoc P T s hden) B,
    Continuous g ∧ g.comp (algebraMap B _) = inr A (ratLoc P T s hden) B := by
  have hinl (a : A) : inr A (ratLoc P T s hden) B (algebraMap A B a) =
      inl A (ratLoc P T s hden) B (algebraMap A _ a) :=
    (inr_algebraMap ..).trans (inl_algebraMap ..).symm
  have hu := isUnit_algebraMap_ratLoc P T s hden
  have hs : IsUnit (inr A (ratLoc P T s hden) B (algebraMap A B s)) :=
    hinl s ▸ hu.map (inl A (ratLoc P T s hden) B)
  rw [algebraMap_ratLoc]
  refine (P'.existsUnique_continuous_ringHom_completion_locTopology T' (algebraMap A B s)
    (Localization.Away _) hden' (continuous_inr A _ B).continuousAt hs fun t' ht' ↦ ?_).exists
  obtain ⟨t, ht, rfl⟩ : t' ∈ algebraMap A B '' T := hT ▸ ht'
  -- the fraction `t / s` is already power-bounded in `A⟨T/s⟩`, and the left coprojection is adic
  have hb : IsPowerBounded (algebraMap A (ratLoc P T s hden) t * ↑hu.unit⁻¹) := by
    simp only [algebraMap_ratLoc]
    exact P.isPowerBounded_toCompletionLoc_mul_unit_inv T s _ hden (mul_one s).symm
      (algebraMap_ratLoc P T s hden ▸ hu) ((mul_one t).symm ▸ ht)
  have hq : inr A (ratLoc P T s hden) B (algebraMap A B t) * ↑hs.unit⁻¹ =
      inl A (ratLoc P T s hden) B (algebraMap A _ t * ↑hu.unit⁻¹) := by
    rw [Units.mul_inv_eq_iff_eq_mul, IsUnit.unit_spec, hinl, hinl, ← map_mul, mul_assoc,
      hu.val_inv_mul, mul_one]
  rw [hq]
  exact (isAdicHom_inl A (ratLoc P T s hden) B).isPowerBounded_map hb

/-- **Base change of a completed rational localisation.** For an adic homomorphism `A → B` of
Huber rings, `A⟨T/s⟩ ⊗̂_A B` is the completed rational localisation `B⟨T'/s⟩` whose numerators are
the images of those in `T`. -/
noncomputable def ratLocBaseChangeEquiv :
    CompletedTensor A (ratLoc P T s hden) B ≃+* ratLoc P' T' (algebraMap A B s) hden' :=
  let fwd := lift (A := A) (leftHom P T s hden P' T' hden' hT) (algebraMap B _)
    (leftHom_comp_algebraMap P T s hden P' T' hden' hT)
    (continuous_leftHom P T s hden P' T' hden' hT) (continuous_algebraMap_ratLoc ..)
  have hinv := exists_ofRatLoc P T s hden P' T' hden' hT
  have hfwd : Continuous fwd := continuous_lift ..
  RingEquiv.ofRingHom fwd hinv.choose
    (by
      refine P'.completion_locTopology_ringHom_ext_of_continuous _ _ _ hden' _ _
        (hfwd.comp hinv.choose_spec.1) continuous_id ?_
      rw [← algebraMap_ratLoc, RingHom.comp_assoc, hinv.choose_spec.2, lift_comp_inr,
        RingHom.id_comp])
    (by
      have hc := hinv.choose_spec.1.comp hfwd
      have hr : (hinv.choose.comp fwd).comp (inr A _ B) = inr A _ B := by
        rw [RingHom.comp_assoc, lift_comp_inr, hinv.choose_spec.2]
      refine hom_ext hc continuous_id ?_ hr
      refine P.completion_locTopology_ringHom_ext_of_continuous _ _ _ hden _ _
        (hc.comp (continuous_inl ..)) (continuous_inl ..) ?_
      rw [← algebraMap_ratLoc, RingHom.id_comp, RingHom.comp_assoc, inl_comp_algebraMap,
        ← RingHom.comp_assoc, hr])

/-- The comparison is continuous. -/
@[fun_prop]
theorem continuous_ratLocBaseChangeEquiv :
    Continuous (ratLocBaseChangeEquiv P T s hden P' T' hden' hT) :=
  continuous_lift ..

/-- The inverse comparison is continuous. -/
@[fun_prop]
theorem continuous_ratLocBaseChangeEquiv_symm :
    Continuous (ratLocBaseChangeEquiv P T s hden P' T' hden' hT).symm :=
  (exists_ofRatLoc P T s hden P' T' hden' hT).choose_spec.1

/-- The comparison `A⟨T/s⟩ ⊗̂_A B ≃+* B⟨T'/s⟩` is a homeomorphism. -/
theorem isHomeomorph_ratLocBaseChangeEquiv :
    IsHomeomorph (ratLocBaseChangeEquiv P T s hden P' T' hden' hT) :=
  (Homeomorph.mk (ratLocBaseChangeEquiv P T s hden P' T' hden' hT).toEquiv
    (continuous_ratLocBaseChangeEquiv P T s hden P' T' hden' hT)
    (continuous_ratLocBaseChangeEquiv_symm P T s hden P' T' hden' hT)).isHomeomorph

/-- On the right factor the comparison is the structure map of `B⟨T'/s⟩`. -/
@[simp]
theorem ratLocBaseChangeEquiv_inr (b : B) :
    ratLocBaseChangeEquiv P T s hden P' T' hden' hT (inr A _ B b) = algebraMap B _ b :=
  lift_inr ..

/-- On the left factor the comparison is the base change `A⟨T/s⟩ → B⟨T'/s⟩` of `A → B`. -/
@[simp]
theorem ratLocBaseChangeEquiv_inl (x : ratLoc P T s hden) :
    ratLocBaseChangeEquiv P T s hden P' T' hden' hT (inl A _ B x) =
      P.completionLocMap T s (Localization.Away s) hden P' (algebraMap A B)
        (IsAdicHom.continuousAt_zero inferInstance) T' (algebraMap A B s) (Localization.Away _)
        hden' rfl (fun _ ht ↦ Finset.mem_coe.mp (hT ▸ Set.mem_image_of_mem _ ht)) x :=
  lift_inl ..

/-- The inverse comparison sends the image of `b` to `1 ⊗ b`. -/
@[simp]
theorem ratLocBaseChangeEquiv_symm_algebraMap (b : B) :
    (ratLocBaseChangeEquiv P T s hden P' T' hden' hT).symm (algebraMap B _ b) = inr A _ B b := by
  rw [RingEquiv.symm_apply_eq, ratLocBaseChangeEquiv_inr]

end CompletedTensor

end TauCeti.Huber
