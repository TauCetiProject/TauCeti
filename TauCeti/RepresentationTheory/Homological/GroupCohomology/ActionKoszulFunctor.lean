/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CoinducedKoszul

/-!
# Functoriality of alternating evaluation

The action Koszul complex for a fixed family of commuting elements is a
functor on representations. Alternating evaluation is a natural transformation
from Mathlib's inhomogeneous cochains functor.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory _root_.groupCohomology

universe u

variable {ι : Type} [LinearOrder ι] {k G : Type u} [CommRing k] [Group G]
  (g : ι → G) (hg : Pairwise fun i j ↦ Commute (g i) (g j))
  {A B : Rep k G}

/-- Applying an intertwiner to the coefficients of an action Koszul cochain. -/
@[expose] def actionKoszulMap (φ : A ⟶ B) : actionKoszul A g hg ⟶ actionKoszul B g hg where
  f n := ModuleCat.ofHom ((φ.hom.toLinearMap.compLeft (Finset ι)).restrict
    (p := koszulCochainsInt k ι A.V (n : ℤ)) (q := koszulCochainsInt k ι B.V (n : ℤ))
    (fun _ h ↦ comp_mem_koszulCochainsInt φ.hom.toLinearMap h))
  comm' := by
    rintro i j (rfl : i + 1 = j)
    ext x : 2
    apply Subtype.ext
    change ((actionKoszul B g hg).d i (i + 1) _).val =
      φ.hom ∘ ((actionKoszul A g hg).d i (i + 1) x).val
    rw [actionKoszul_d_apply, actionKoszul_d_apply]
    change koszulCochainDifferential _ (φ.hom ∘ x.val) = _
    funext J
    simp only [koszulCochainDifferential_apply, Function.comp_apply, map_sum, map_zsmul_unit,
      LinearMap.sub_apply, one_apply_eq_self, map_sub, Rep.hom_comm_apply]

theorem actionKoszulMap_apply (φ : A ⟶ B) (n : ℕ) (x : (actionKoszul A g hg).X n) :
    ((actionKoszulMap g hg φ).f n x).val = φ.hom ∘ x.val := rfl

variable (k) in
/-- Koszul cochains for a fixed commuting family, functorial in the representation. -/
@[expose, simps]
def actionKoszulFunctor : Rep k G ⥤ CochainComplex (ModuleCat k) ℕ where
  obj A := actionKoszul A g hg
  map φ := actionKoszulMap g hg φ
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

instance : (actionKoszulFunctor k g hg).PreservesZeroMorphisms where
  map_zero _ _ := by ext; rfl

@[reassoc]
theorem alternatingMap_naturality (φ : A ⟶ B) :
    cochainsMap (MonoidHom.id G) φ ≫ alternatingMap B g hg =
      alternatingMap A g hg ≫ actionKoszulMap g hg φ := by
  ext n f : 3
  apply Subtype.ext
  funext J
  change ((alternatingMap B g hg).f n (φ.hom ∘ f)).val J =
    ((actionKoszulMap g hg φ).f n ((alternatingMap A g hg).f n f)).val J
  rw [actionKoszulMap_apply, Function.comp_apply, alternatingMap_apply, alternatingMap_apply]
  exact alternatingEval_map g φ.hom f J

variable (k) in
/-- The natural comparison from group cochains. -/
@[expose, simps]
def alternatingComparison : cochainsFunctor k G ⟶ actionKoszulFunctor k g hg where
  app A := alternatingMap A g hg
  naturality _ _ φ := alternatingMap_naturality g hg φ

end TauCeti
