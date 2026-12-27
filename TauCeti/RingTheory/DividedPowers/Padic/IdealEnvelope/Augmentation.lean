/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Functoriality
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.CompletedAugmentation
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra

/-!
# Augmentation of a completed divided-power envelope

A map killing the defining ideal extends to the completed envelope when its target
is p-adically complete and p is regular there. The extension kills the positive
divided powers, agrees with the principal augmentation in each presentation,
and commutes with maps of pairs.

For the crystalline augmentation `θ_cris` obtained when the ideal is the kernel of
Fontaine's map, see J.-M. Fontaine, *Le corps des périodes p-adiques*,
Astérisque 223 (1994), §2.2.
-/

public noncomputable section

open Ideal

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

variable (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] {I : Ideal A} {J : Ideal B}

local notation "D" => periodPDEnvelopeOfIdeal p I
local notation "Dhat" => Completion p I

variable {T : Type*} [CommRing T] [IsAdicComplete (span {(p : T)}) T]
  (f : A →+* T) (hf : I ≤ RingHom.ker f) (hp : IsRegular (p : T))

/-- The extension of `f : A →+* T` killing `I` to a map from the completed divided-power
envelope of `I` to the p-adically complete ring `T` with p regular. See `augment_algebraMap`. -/
def augment : Dhat →+* T :=
  letI : Algebra ℤ_[p] T := (f.comp (algebraMap ℤ_[p] A)).toAlgebra
  ((RingHom.id T).augmentPeriodPDEnvelopeCompletion (ξ := 0) rfl hp).comp
    ((presentation p (Ideal.span_singleton_zero (α := T)).symm).toRingHom.comp
      (map p f (J := ⊥) (fun _ hx ↦
        Ideal.mem_comap.mpr (Ideal.mem_bot.mpr (RingHom.mem_ker.mp (hf hx))))))

@[simp]
theorem augment_algebraMap (a : A) : augment p f hf hp (algebraMap A Dhat a) = f a := by
  let : Algebra ℤ_[p] T := (f.comp (algebraMap ℤ_[p] A)).toAlgebra
  simp [augment, IsScalarTower.algebraMap_apply T (periodPDEnvelope p T 0)
    (periodPDEnvelopeCompletion p T 0)]

/-- Augmentation kills every positive divided power of an element of the ideal. -/
@[simp]
theorem augment_algebraMap_inclusion_dp (x : I) {n : ℕ} (hn : n ≠ 0) :
    augment p f hf hp (algebraMap D Dhat (inclusion p I x (periodPDEnvelope.dp p A x n))) = 0 := by
  let : Algebra ℤ_[p] T := (f.comp (algebraMap ℤ_[p] A)).toAlgebra
  have hz (z : (⊥ : Ideal T)) :
      inclusion p ⊥ z (periodPDEnvelope.dp p T z n) = 0 := by
    obtain ⟨z, hz⟩ := z
    obtain rfl := Ideal.mem_bot.mp hz
    simp [hn]
  simp only [augment, RingHom.comp_apply, map_of, RingHom.mapPeriodPDEnvelopeOfIdeal_inclusion,
    RingHom.mapPeriodPDEnvelope_dp, hz, map_zero]

/-- The extended ideal of positive divided powers lies in the augmentation kernel. -/
theorem map_augmentationIdeal_le_ker_augment :
    (augmentationIdeal p I).map (algebraMap D Dhat) ≤ RingHom.ker (augment p f hf hp) := by
  rw [Ideal.map_le_iff_le_comap, augmentationIdeal_le_iff]
  exact fun x _ hn ↦ augment_algebraMap_inclusion_dp p f hf hp x hn

/-- On the algebraic envelope the augmentation has kernel exactly the positive
divided powers if the original map has kernel `I`. -/
theorem ker_augment_comp_algebraMap (hker : RingHom.ker f = I) :
    RingHom.ker ((augment p f hf hp).comp (algebraMap D Dhat)) = augmentationIdeal p I := by
  have hle := Ideal.map_le_iff_le_comap.mp (map_augmentationIdeal_le_ker_augment p f hf hp)
  refine le_antisymm (fun d hd ↦ ?_) hle
  obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem_augmentationIdeal p I d
  have hz : augment p f hf hp (algebraMap D Dhat (d - algebraMap A D a)) = 0 := hle ha
  have hd' : augment p f hf hp (algebraMap D Dhat d) = 0 := hd
  rw [map_sub, map_sub, hd', ← IsScalarTower.algebraMap_apply A D Dhat,
    augment_algebraMap, zero_sub, neg_eq_zero] at hz
  have hm := algebraMap_mem_augmentationIdeal p I (hker ▸ RingHom.mem_ker.mpr hz)
  simpa using add_mem ha hm

open Topology in
/-- For a surjection with kernel `I`, the completed augmentation kernel is the
p-adic closure of the extended ideal of positive divided powers. -/
theorem ker_augment (hs : Function.Surjective f) (hker : RingHom.ker f = I) :
    RingHom.ker (augment p f hf hp) =
      ((augmentationIdeal p I).map (algebraMap D Dhat)).topologicalClosure := by
  ext x
  change augment p f hf hp x = 0 ↔
    x ∈ closure ((augmentationIdeal p I).map (algebraMap D Dhat) : Set Dhat)
  rw [mem_closure_iff_nhds_basis ((isAdic p I).hasBasis_nhds x)]
  constructor
  · intro hx n _
    obtain ⟨d, hd⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (Submodule.fg_span_singleton (p : D)) n x
    rw [Ideal.map_pow, Ideal.map_span_natCast] at hd
    have ht : augment p f hf hp (algebraMap D Dhat d) ∈ span {(p : T)} ^ n := by
      simpa [hx] using neg_mem (Ideal.map_mem_pow_of_le_comap
        (augment p f hf hp) Ideal.span_natCast_le_comap hd)
    rw [span_singleton_pow, mem_span_singleton] at ht
    obtain ⟨t, ht⟩ := ht
    obtain ⟨a, rfl⟩ := hs t
    let y := d - (p : D) ^ n * algebraMap A D a
    have hy : y ∈ augmentationIdeal p I := by
      rw [← ker_augment_comp_algebraMap p f hf hp hker, RingHom.mem_ker]
      simp only [y, RingHom.comp_apply, map_sub, map_mul, map_pow, map_natCast,
        ← IsScalarTower.algebraMap_apply A D Dhat, augment_algebraMap, ht, sub_self]
    have hxy : x - algebraMap D Dhat y ∈ span {(p : Dhat)} ^ n := by
      unfold y
      rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm,
        map_mul, map_pow, map_natCast]
      exact add_mem hd (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (subset_span (by simp)) n))
    exact ⟨_, Ideal.mem_map_of_mem _ hy, _, neg_mem hxy, by simp only [neg_sub, add_sub_cancel]⟩
  · intro hx
    apply IsHausdorff.haus' (I := span {(p : T)})
    intro n
    obtain ⟨y, hy, d, hd, he⟩ := hx n trivial
    have hz := RingHom.mem_ker.mp (map_augmentationIdeal_le_ker_augment p f hf hp hy)
    have hxy : x - y ∈ span {(p : Dhat)} ^ n := by
      rw [← he]
      simpa using neg_mem hd
    simpa [SModEq.sub_mem, hz] using
      Ideal.map_mem_pow_of_le_comap (augment p f hf hp) Ideal.span_natCast_le_comap hxy

/-- The augmentation is determined by its values on the base ring. -/
theorem augment_unique (g : Dhat →+* T) (hg : ∀ a, g (algebraMap A Dhat a) = f a) :
    g = augment p f hf hp := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p hp.left
  exact fun a ↦ (hg a).trans (augment_algebraMap p f hf hp a).symm

/-- A surjective base map induces a surjective augmentation. -/
theorem augment_surjective (hs : Function.Surjective f) :
    Function.Surjective (augment p f hf hp) := by
  intro t
  obtain ⟨a, rfl⟩ := hs t
  exact ⟨algebraMap A Dhat a, augment_algebraMap p f hf hp a⟩

/-- For a surjection with kernel `I`, the completed envelope modulo the closure of the
extended augmentation ideal is canonically isomorphic to the target. -/
def quotientAugmentationIdealEquiv (hs : Function.Surjective f) (hker : RingHom.ker f = I) :
    (Dhat ⧸ ((augmentationIdeal p I).map (algebraMap D Dhat)).topologicalClosure) ≃+* T :=
  (Ideal.quotEquivOfEq (ker_augment p f hker.ge hp hs hker).symm).trans
    (RingHom.quotientKerEquivOfSurjective (augment_surjective p f hker.ge hp hs))

/-- The quotient equivalence sends the class of an element to its augmentation. -/
@[simp]
theorem quotientAugmentationIdealEquiv_mk (hs : Function.Surjective f)
    (hker : RingHom.ker f = I) (x : Dhat) :
    quotientAugmentationIdealEquiv p f hp hs hker (Ideal.Quotient.mk _ x) =
      augment p f hker.ge hp x := by
  simp [quotientAugmentationIdealEquiv]

/-- The augmentation agrees with the principal augmentation in every presentation. -/
theorem augment_presentation {ξ : A} (h : I = span {ξ}) (x : Dhat) :
    f.augmentPeriodPDEnvelopeCompletion
      (RingHom.mem_ker.mp (hf (I.span_singleton_le_iff_mem.mp h.ge))) hp (presentation p h x) =
        augment p f hf hp x := by
  refine RingHom.congr_fun (f := (f.augmentPeriodPDEnvelopeCompletion
    (RingHom.mem_ker.mp (hf (I.span_singleton_le_iff_mem.mp h.ge))) hp).comp
      (presentation p h).toRingHom) (g := augment p f hf hp) ?_ x
  apply augment_unique
  simp [IsScalarTower.algebraMap_apply A (periodPDEnvelope p A ξ)
    (periodPDEnvelopeCompletion p A ξ)]

/-- Augmentation is natural in a commuting square of maps of pairs. -/
theorem augment_map {U : Type*} [CommRing U] [IsAdicComplete (span {(p : U)}) U]
    (g : B →+* U) (hg : J ≤ RingHom.ker g) (hq : IsRegular (p : U))
    (u : A →+* B) (hu : I ≤ J.comap u) (v : T →+* U) (h : g.comp u = v.comp f) (x : Dhat) :
    augment p g hg hq (map p u hu x) = v (augment p f hf hp x) := by
  have he : (augment p g hg hq).comp (map p u hu) = v.comp (augment p f hf hp) := by
    apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p hq.left
    simpa only [RingHom.comp_apply, map_algebraMap, augment_algebraMap] using
      fun a ↦ RingHom.congr_fun h a
  exact RingHom.congr_fun he x

end TauCeti.periodPDEnvelopeOfIdeal.Completion
