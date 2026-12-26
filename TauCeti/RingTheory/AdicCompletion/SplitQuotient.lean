/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Extended

/-!
# Completing a split principal quotient

When a principal quotient admits a linear section and a linear division of the
complement by the generator, the splitting carries over to adic completions.
This gives an algebra equivalence without finiteness or Noetherian assumptions.
-/

public section

namespace AdicCompletion

variable {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
  [Algebra A B] [Algebra A T] (I : Ideal A)

local notation "J" => I.map (algebraMap A B)
local notation "L" => I.map (algebraMap A T)

/-- Completing the multiplication operator along the base gives multiplication
by the image of the element in the completion along the extended ideal. -/
theorem mapAlgebraMapLinearEquiv_map_mulLeft (x : B) (z : AdicCompletion I B) :
    mapAlgebraMapLinearEquiv I B B (map I (LinearMap.mulLeft A x) z) =
      of J B x * mapAlgebraMapLinearEquiv I B B z := by
  have h : LinearMap.mulLeft A x = (LinearMap.mulLeft B x).restrictScalars A := rfl
  rw [h, mapAlgebraMapLinearEquiv_map_restrictScalars]
  refine ext fun n ↦ ?_
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ ((mapAlgebraMapLinearEquiv I B B z).val n)
  rw [val_mul, map_val_apply, ← hb, LinearMap.reduceModIdeal_apply, LinearMap.mulLeft_apply]
  rfl

/-- A principal quotient with linear section and linear division remains a
principal quotient after completion along an ideal of the base. -/
theorem exists_quotientEquiv_of_split (f : B →ₐ[A] T) (x : B) (hx : f x = 0)
    (s : T →ₗ[A] B) (t : B →ₗ[A] B) (hs : f.toLinearMap.comp s = LinearMap.id)
    (ht : s.comp f.toLinearMap + (LinearMap.mulLeft A x).comp t = LinearMap.id) :
    ∃ E : (AdicCompletion J B ⧸ Ideal.span {of J B x}) ≃ₐ[A] AdicCompletion L T,
      ∀ b, E (Ideal.Quotient.mk _ (of J B b)) = of L T (f b) := by
  have hf : J ≤ (L).comap f := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, f.comp_algebraMap]
  let F := mapₐ f hf
  have hn (z : AdicCompletion I B) : mapAlgebraMapLinearEquiv I T T (map I f.toLinearMap z) =
      F (mapAlgebraMapLinearEquiv I B B z) := mapAlgebraMapLinearEquiv_map_algHom I f hf z
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨z, rfl⟩ := (mapAlgebraMapLinearEquiv I T T).surjective y
    exact ⟨mapAlgebraMapLinearEquiv I B B (map I s z), by
      rw [← hn, map_comp_apply, hs, map_id, LinearMap.id_apply]⟩
  have hker : Ideal.span {of J B x} = RingHom.ker F.toRingHom := by
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ?_
    · change mapₐ f hf (of J B x) = 0
      rw [mapₐ_of, hx, _root_.map_zero]
    intro y hy
    obtain ⟨z, rfl⟩ := (mapAlgebraMapLinearEquiv I B B).surjective y
    have hz : map I f.toLinearMap z = 0 := by
      apply (mapAlgebraMapLinearEquiv I T T).injective
      rw [hn, _root_.map_zero]
      exact hy
    have he := LinearMap.congr_fun (congrArg (map I) ht) z
    rw [_root_.map_add, ← map_comp, ← map_comp, map_id, LinearMap.add_apply,
      LinearMap.comp_apply, hz, _root_.map_zero, zero_add, LinearMap.comp_apply,
      LinearMap.id_apply] at he
    refine Ideal.mem_span_singleton.mpr ⟨mapAlgebraMapLinearEquiv I B B (map I t z), ?_⟩
    rw [← mapAlgebraMapLinearEquiv_map_mulLeft, he]
  refine ⟨(Ideal.quotientEquivAlgOfEq A hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj), fun b ↦ ?_⟩
  exact mapₐ_of f hf b

end AdicCompletion
