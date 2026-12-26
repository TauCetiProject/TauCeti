/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CochainComplex
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Semilinear maps on commuting Koszul complexes

A semilinear map intertwining the coefficient operators gives a morphism
to the restricted complex. A bijection of coefficients gives a chain
isomorphism, without any finiteness requirement on the index type.
-/

public section

noncomputable section

open CategoryTheory

universe v

namespace TauCeti

variable {R S ι : Type*} [CommRing R] [CommRing S] [LinearOrder ι]
  {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {D : ι → Module.End R M} {E : ι → Module.End S N}
  (hD : Pairwise fun i j ↦ Commute (D i) (D j))
  (hE : Pairwise fun i j ↦ Commute (E i) (E j))
  {σ : R →+* S} (u : M →ₛₗ[σ] N) (hu : ∀ i x, E i (u x) = u (D i x))

omit [LinearOrder ι] in
/-- Apply a semilinear map on the coefficients of cochains in a fixed degree. -/
def koszulCochainsIntMap (n : ℤ) :
    koszulCochainsInt R ι M n →ₛₗ[σ] koszulCochainsInt S ι N n where
  toFun x := ⟨u ∘ x.val, mem_koszulCochainsInt.mpr fun J h ↦ by
    rw [Function.comp_apply, mem_koszulCochainsInt.mp x.property J h, map_zero]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add u _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smulₛₗ u _ _)

include hu in
lemma koszulCochainDifferential_comp_semilinear (ω : Finset ι → M) :
    koszulCochainDifferential E (u ∘ ω) = u ∘ koszulCochainDifferential D ω := by
  ext J
  simp only [koszulCochainDifferential_apply, Function.comp_apply, hu, map_sum, map_zsmul_unit]

/-- Semilinear comparison, linear over the source after restricting scalars. -/
def koszulSemilinearMap :
    koszulCochainComplex D hD ⟶
      ((ModuleCat.restrictScalars σ).mapHomologicalComplex _).obj (koszulCochainComplex E hE) :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.semilinearMapAddEquiv σ _ _
    (koszulCochainsIntMap u n)) fun n ↦ by
      refine ConcreteCategory.ext_apply fun x ↦ ?_
      change koszulCochainsIntMap u (n + 1) ((koszulCochainComplex D hD).d n (n + 1) x) =
        (koszulCochainComplex E hE).d n (n + 1) (koszulCochainsIntMap u n x)
      apply Subtype.ext
      erw [koszulCochainComplex_d_apply E hE rfl]
      change u ∘ Subtype.val ((koszulCochainComplex D hD).d n (n + 1) x) = _
      rw [koszulCochainComplex_d_apply D hD rfl]
      exact (koszulCochainDifferential_comp_semilinear u hu _).symm

lemma koszulSemilinearMap_f_apply (n : ℤ) (x : (koszulCochainComplex D hD).X n) :
    (koszulSemilinearMap hD hE u hu).f n x = koszulCochainsIntMap u n x :=
  (rfl)

lemma koszulSemilinearMap_f_apply_val (n : ℤ) (x : (koszulCochainComplex D hD).X n)
    (J : Finset ι) :
    Subtype.val (show koszulCochainsInt S ι N n from
      ((koszulSemilinearMap hD hE u hu).f n).hom x) J = u (x.val J) :=
  (rfl)

lemma isIso_koszulSemilinearMap (hb : Function.Bijective u) :
    IsIso (koszulSemilinearMap hD hE u hu) := by
  suffices ∀ n, IsIso ((koszulSemilinearMap hD hE u hu).f n) from
    HomologicalComplex.Hom.isIso_of_components _
  intro n
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (koszulCochainsIntMap (ι := ι) u n)
  constructor
  · intro x y h
    exact Subtype.ext (funext fun J ↦ hb.1 (congrFun (congrArg Subtype.val h) J))
  · intro y
    obtain ⟨g, hg⟩ := hb.2.hasRightInverse
    refine ⟨⟨g ∘ y.val, mem_koszulCochainsInt.mpr fun J h ↦ ?_⟩,
      Subtype.ext (funext fun J ↦ hg (y.val J))⟩
    apply hb.1
    rw [Function.comp_apply, hg, map_zero]
    exact mem_koszulCochainsInt.mp y.property J h

end TauCeti
