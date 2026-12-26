/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CupDGAlgebra
public import TauCeti.Algebra.Homology.DG.Algebra.CochainComplex

/-!
# The complex underlying the twisted Koszul algebra

The map that forgets multiplication is an isomorphism from the native
complex of the DG algebra to the Koszul complex of the differences.
-/

public section

noncomputable section

open CategoryTheory Function

namespace TauCeti.KoszulCupAlgebra

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
  (γ : ι → A ≃ₐ[R] A) (hγ : Pairwise (Commute on γ)) [LinearOrder ι] [Fintype ι]

/-- The cochain identification on homogeneous components. -/
def degreeEquiv (n : ℤ) : grading γ hγ n ≃ₗ[R] koszulCochainsInt R ι A n := by
  refine (cochain γ hγ).ofSubmodules _ _ ?_
  ext b
  obtain ⟨a, rfl⟩ := (cochain γ hγ).surjective b
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, mem_grading]

lemma degreeEquiv_apply (n : ℤ) (a : grading γ hγ n) :
    (degreeEquiv γ hγ n a).val = cochain γ hγ a.val :=
  (rfl)

local notation "K" => koszulCochainComplex (koszulDifference γ) (koszulDifference_commute γ hγ)
local notation "L" => IsDGAlgebra.nativeCochainComplex (isDGAlgebra γ hγ)

theorem nativeCochainComplex_X (n : ℤ) : (L).X n = ModuleCat.of R (grading γ hγ n) :=
  gradedCochainComplex_X _

/-- The native complex of the twisted DG algebra is the ordinary Koszul complex. -/
def complexIso : L ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ eqToIso (nativeCochainComplex_X γ hγ n) ≪≫ (degreeEquiv γ hγ n).toModuleIso)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      simp only [koszulCochainComplex, Iso.trans_hom, eqToIso.hom,
        IsDGAlgebra.nativeCochainComplex, gradedCochainComplex_d, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, CochainComplex.of_d]
      congr 1
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun a ↦ Subtype.ext ?_
      change koszulCochainDifferential (koszulDifference γ) (degreeEquiv γ hγ i a).val =
        (degreeEquiv γ hγ (i + 1) ⟨differential γ hγ a.val,
          (isDGAlgebra γ hγ).map_mem a.property⟩).val
      rw [degreeEquiv_apply, degreeEquiv_apply, cochain_differential]

theorem complexIso_hom_f (i : ℤ) :
    (complexIso γ hγ).hom.f i = eqToHom (nativeCochainComplex_X γ hγ i) ≫
      (degreeEquiv γ hγ i).toModuleIso.hom :=
  (rfl)

end TauCeti.KoszulCupAlgebra
