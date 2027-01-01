/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Semisimple.BaseChange
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.BaseChange
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic

/-!
# Scalar extension of heredity chains

Suppose the radical quotient of the original algebra becomes semisimple after
scalar extension. The same holds for every quotient algebra, since its extended
radical quotient is a homomorphic image of the first one.
Under this hypothesis flat base change preserves heredity chains after repetitions
are removed. Faithful flatness ensures that every strict inclusion stays strict.

Over a field, a finite-dimensional radical quotient with separable centre satisfies
the hypothesis for arbitrary field extensions by
`TauCeti.isSemisimpleRing_tensorProduct_of_isSeparable_center`.
-/

public section

open scoped TensorProduct

namespace TwoSidedIdeal

variable (k K : Type*) {A : Type*} [CommRing k] [Ring K] [Ring A]
  [Algebra k K] [Algebra k A]
  [IsSemisimpleRing (K ⊗[k] (A ⧸ Ring.jacobson A))]

local notation "ι" => (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)

/-- A heredity step remains a heredity step under flat scalar extension if the two
extended ideals are distinct and the extended radical quotient is semisimple. -/
theorem IsHeredityStep.map_includeRight_of_ne [Module.Flat k K] {I J : TwoSidedIdeal A}
    (h : IsHeredityStep I J) (hne : I.map ι ≠ J.map ι) :
    IsHeredityStep (I.map ι) (J.map ι) := by
  rw [isHeredityStep_iff]
  refine ⟨lt_of_le_of_ne (map_mono _ h.lt.le) hne, ?_⟩
  let B := A ⧸ I
  let f := Quotient.mkₐ k I
  have : RingHomSurjective f.toRingHom := ⟨Quotient.mkₐ_surjective (R := k) I⟩
  let g := Ideal.quotientMapₐ (Ring.jacobson B) f (Ring.le_comap_jacobson f.toRingHom)
  have hg : Function.Surjective g :=
    Ideal.quotientMap_surjective (H := Ring.le_comap_jacobson f.toRingHom)
      (Quotient.mkₐ_surjective (R := k) I)
  have : IsSemisimpleRing (K ⊗[k] (B ⧸ Ring.jacobson B)) :=
    (Algebra.TensorProduct.map (AlgHom.id k K) g).toRingHom.isSemisimpleRing_of_surjective
      (Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hg)
  -- Compare the quotient by the extended ideal with the extension of the quotient.
  let q := Algebra.TensorProduct.map (AlgHom.id k K) (Ideal.Quotient.mkₐ k I.asIdeal)
  have hk : (I.map ι).asIdeal = RingHom.ker q.toRingHom := by
    rw [asIdeal_map_includeRight]
    exact (Ideal.ker_tensorProduct_map_id_quotient I.asIdeal).symm
  have hq : Function.Surjective q.toRingHom :=
    Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
      (Ideal.Quotient.mkₐ_surjective k I.asIdeal)
  let e := (Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hq)
  have he (a : A) : e (Ideal.Quotient.mk _ (ι a)) =
      (1 : K) ⊗ₜ[k] Ideal.Quotient.mk I.asIdeal a := by
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
    simp [q]
  -- The quotient by a two-sided ideal agrees with the quotient by its underlying left ideal.
  let e' : (K ⊗[k] A) ⧸ (I.map ι) ≃+* K ⊗[k] B := e
  rw [← e'.isLeftHeredity_map_equiv_iff, map_map_eq_span_image ι, map_span, Set.image_image]
  have hJ := h.isLeftHeredity_map_mk.map_includeRight k K (IsSemisimpleRing.jacobson_eq_bot _)
  rw [map_map_eq_span_image] at hJ
  refine Eq.mpr (congrArg IsLeftHeredity ?_) hJ
  refine congrArg span (Set.image_congr fun a _ ↦ ?_)
  rw [← Quotient.idealQuotientMk_asIdeal_eq_mk, ← Quotient.idealQuotientMk_asIdeal_eq_mk]
  exact he a

/-- Faithfully flat scalar extension preserves every heredity step when the
extended radical quotient is semisimple. -/
theorem IsHeredityStep.map_includeRight [Module.FaithfullyFlat k K] {I J : TwoSidedIdeal A}
    (h : IsHeredityStep I J) : IsHeredityStep (I.map ι) (J.map ι) := by
  refine h.map_includeRight_of_ne k K fun he ↦ h.lt.ne ?_
  have ht := congrArg (fun U : TwoSidedIdeal (K ⊗[k] A) ↦ U.asIdeal.restrictScalars k) he
  simp only [asIdeal_map_includeRight, Ideal.restrictScalars_rightTensorIdeal_eq_baseChange,
    Submodule.restrictScalars_inj, Submodule.baseChange_inj, asIdeal_inj] at ht
  exact ht

/-- When the extended radical quotient is semisimple, flat scalar extension gives a
heredity series between the extended endpoints even if successive ideals coincide. -/
theorem HereditySeries.exists_baseChange [Module.Flat k K] (s : HereditySeries A) :
    ∃ t : HereditySeries (K ⊗[k] A), t.head = s.head.map ι ∧ t.last = s.last.map ι := by
  induction s using RelSeries.inductionOn with
  | singleton I => exact ⟨RelSeries.singleton _ (I.map ι), by simp⟩
  | cons s I h ih =>
    obtain ⟨t, ht, ht'⟩ := ih
    rw [RelSeries.head_cons, RelSeries.last_cons]
    by_cases he : I.map ι = s.head.map ι
    · exact ⟨t, ht.trans he.symm, ht'⟩
    have step : IsHeredityStep (I.map ι) t.head := by
      rw [ht]
      exact IsHeredityStep.map_includeRight_of_ne k K h he
    exact ⟨t.cons _ step, t.head_cons .., (t.last_cons ..).trans ht'⟩

/-- Existence of a full heredity chain survives flat scalar extension
when the extended radical quotient is semisimple. -/
theorem _root_.TauCeti.HasHeredityChain.baseChange [Module.Flat k K]
    (h : TauCeti.HasHeredityChain A) : TauCeti.HasHeredityChain (K ⊗[k] A) := by
  obtain ⟨s, hs, hs'⟩ := TauCeti.hasHeredityChain_iff.mp h
  obtain ⟨t, ht, ht'⟩ := s.exists_baseChange k K
  refine TauCeti.hasHeredityChain_iff.mpr ⟨t, ?_, ?_⟩
  · rw [ht, hs, ← asIdeal_eq_bot, asIdeal_map_includeRight, bot_asIdeal,
      Ideal.rightTensorIdeal_def, Ideal.map_bot]
  · rw [ht', hs', ← asIdeal_eq_top, asIdeal_map_includeRight, top_asIdeal,
      Ideal.rightTensorIdeal_def, Ideal.map_top]

end TwoSidedIdeal

namespace TauCeti

/-- If the radical quotient is finite-dimensional with separable centre, any field extension
preserves the existence of a full heredity chain. -/
theorem HasHeredityChain.baseChange_of_isSeparable_center (k K : Type*) {A : Type*}
    [Field k] [Field K] [Ring A] [Algebra k K] [Algebra k A]
    [FiniteDimensional k (A ⧸ Ring.jacobson A)]
    [Algebra.IsSeparable k (Subalgebra.center k (A ⧸ Ring.jacobson A))]
    (h : HasHeredityChain A) : HasHeredityChain (K ⊗[k] A) := by
  have : IsArtinianRing (A ⧸ Ring.jacobson A) := IsArtinianRing.of_finite k _
  have : IsSemisimpleRing (A ⧸ Ring.jacobson A) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson A)
  exact h.baseChange k K

end TauCeti
