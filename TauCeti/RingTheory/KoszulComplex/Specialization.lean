/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Semilinear
public import TauCeti.Algebra.Homology.Adjunction
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient

/-!
# Specialization of a commuting Koszul complex

Reduction of the coefficients modulo a principal ideal computes the degreewise
base change. The proof uses the support condition on integer Koszul cochains,
so there is no finiteness assumption on the family of operators.
-/

public section

noncomputable section

open CategoryTheory ModuleCat

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] {f : R}

private lemma isIso_extend_of_quotient {X : ModuleCat.{u} R}
    {Y : ModuleCat.{u} (R ⧸ Ideal.span {f})}
    (g : X ⟶ (restrictScalars (Ideal.Quotient.mk (Ideal.span {f}))).obj Y)
    (hg : Function.Surjective g.hom)
    (hk : ∀ x, g.hom x = 0 → ∃ y, f • y = x) :
    IsIso (((extendRestrictScalarsAdj (Ideal.Quotient.mk (Ideal.span {f}))).homEquiv X Y).symm
      g) := by
  let a := extendRestrictScalarsAdj.{u} (Ideal.Quotient.mk (Ideal.span {f}))
  let h := (a.homEquiv X Y).symm g
  let k := (restrictScalars (Ideal.Quotient.mk (Ideal.span {f}))).map h
  have e : a.unit.app X ≫ k = g := by
    exact (a.homEquiv_unit X Y h).symm.trans (Equiv.apply_symm_apply _ _)
  have : IsIso k := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · apply (injective_iff_map_eq_zero k.hom).mpr
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.extendRestrictScalarsAdj_mk_unit_app_surjective _ X x
      obtain ⟨z, hz⟩ := hk y (by rw [← e]; exact hx)
      rw [Ideal.extendRestrictScalarsAdj_mk_unit_app_eq_zero_iff,
        Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨z, trivial, hz⟩
    · intro x
      obtain ⟨y, rfl⟩ := hg x
      exact ⟨a.unit.app X y, ConcreteCategory.congr_hom e y⟩
  exact isIso_of_reflects_iso h (restrictScalars (Ideal.Quotient.mk (Ideal.span {f})))

variable {ι : Type} {M N : Type u} [LinearOrder ι] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module (R ⧸ Ideal.span {f}) N]
  {D : ι → Module.End R M} {E : ι → Module.End (R ⧸ Ideal.span {f}) N}
  (hD : Pairwise fun i j ↦ Commute (D i) (D j))
  (hE : Pairwise fun i j ↦ Commute (E i) (E j))
  (u : M →ₛₗ[(Ideal.Quotient.mk (Ideal.span {f}))] N) (hu : ∀ i x, E i (u x) = u (D i x))

/-- The comparison over the quotient ring induced by a coefficient quotient. -/
def koszulSpecializationMap :
    ((extendScalars (Ideal.Quotient.mk (Ideal.span {f}))).mapHomologicalComplex _).obj
        (koszulCochainComplex D hD) ⟶
      koszulCochainComplex E hE :=
  (Adjunction.homEquiv
    ((extendRestrictScalarsAdj (Ideal.Quotient.mk (Ideal.span {f}))).mapHomologicalComplex _)
    _ _).symm
    (koszulSemilinearMap hD hE u hu)

lemma isIso_koszulSpecializationMap (hs : Function.Surjective u)
    (hk : ∀ x, u x = 0 → ∃ y, f • y = x) :
    IsIso (koszulSpecializationMap hD hE u hu) := by
  suffices ∀ n, IsIso ((koszulSpecializationMap hD hE u hu).f n) from
    HomologicalComplex.Hom.isIso_of_components _
  intro n
  rw [koszulSpecializationMap, Adjunction.mapHomologicalComplex_homEquiv_symm_f]
  apply isIso_extend_of_quotient
  · intro y
    change koszulCochainsInt (R ⧸ Ideal.span {f}) ι N n at y
    choose g hg using hs
    refine ⟨⟨fun J ↦ if (J.card : ℤ) = n then g (y.val J) else 0, ?_⟩, ?_⟩
    · exact mem_koszulCochainsInt.mpr fun J h ↦ ite_eq_right h
    · apply Subtype.ext
      funext J
      erw [koszulSemilinearMap_f_apply_val]
      change u (if (J.card : ℤ) = n then g (y.val J) else 0) = y.val J
      split
      · exact hg _
      · rename_i h
        rw [map_zero, mem_koszulCochainsInt.mp y.property J h]
  · intro x hx
    have he (J : Finset ι) : u (x.val J) = 0 :=
      (koszulSemilinearMap_f_apply_val hD hE u hu n x J).symm.trans
        (congrFun (congrArg Subtype.val hx) J)
    choose g hg using fun J ↦ hk _ (he J)
    refine ⟨⟨fun J ↦ if (J.card : ℤ) = n then g J else 0, ?_⟩, ?_⟩
    · exact mem_koszulCochainsInt.mpr fun J h ↦ ite_eq_right h
    · refine Subtype.ext (funext fun J ↦ ?_)
      change f • (if (J.card : ℤ) = n then g J else 0) = x.val J
      split
      · exact hg _
      · rename_i h
        rw [smul_zero, mem_koszulCochainsInt.mp x.property J h]

end TauCeti
