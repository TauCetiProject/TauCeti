/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Decalage
public import TauCeti.Algebra.Category.ModuleCat.Localization

/-!
# The comparison from normalized Koszul cochains after localization

Return to the original signed Koszul complex by multiplying the component
indexed by `J` by `f ^ J.card`. Inverting `f` makes this a chain isomorphism.
-/

public section

noncomputable section

open CategoryTheory ModuleCat CochainComplex Finset

universe v w

namespace TauCeti

variable {R : Type*} [CommRing R] {f : R}

private lemma localized_inclusion {X : ModuleCat.{v} R} [Small.{v} R]
    (P : Submodule R X) (hp : ∀ x : X, f • x ∈ P) (k : ℕ)
    (T : Submonoid R) (ht : f ∈ T) :
    IsIso ((localizedModuleFunctor T).map (ofHom (f ^ k • P.subtype))) := by
  let i := ofHom (f ^ k • P.subtype)
  let j := ofHom ((f • (LinearMap.id : X →ₗ[R] X)).codRestrict P hp)
  let F := localizedModuleFunctor.{v} T
  have hij : i ≫ j = f ^ (k + 1) • 𝟙 _ := by
    ext x
    change f • (f ^ k • x.val) = f ^ (k + 1) • x.val
    rw [pow_succ', mul_smul]
  have hji : j ≫ i = f ^ (k + 1) • 𝟙 _ := by
    ext x
    change f ^ k • (f • x) = f ^ (k + 1) • x
    rw [pow_succ, mul_smul]
  have hi : IsIso (F.map i ≫ F.map j) := by
    rw [← F.map_comp, hij]
    exact isIso_localizedModuleMap_smul_id _ (T.pow_mem ht _)
  have hj : IsIso (F.map j ≫ F.map i) := by
    rw [← F.map_comp, hji]
    exact isIso_localizedModuleMap_smul_id _ (T.pow_mem ht _)
  have := mono_of_mono (F.map i) (F.map j)
  have := epi_of_epi (F.map j) (F.map i)
  exact Balanced.isIso_of_mono_of_epi (F.map i)

variable {ι : Type w} [LinearOrder ι] {M : Type v} [AddCommGroup M] [Module R M]
  (D : ι → Module.End R M) (hD : Pairwise fun i j ↦ Commute (D i) (D j))
  (hf : IsSMulRegular M f)

local notation "K" => koszulCochainComplex D hD
local notation "ηK" => principalDecalage K f (isSMulRegular_koszulCochainComplex_X D hD hf)

/-- The integral comparison, multiplying each coefficient by the corresponding
power of the parameter. -/
def fromKoszulDecalage : ηK ⟶ K :=
  CochainComplex.ofHom (fun n ↦ ofHom (f ^ n.toNat • ((K).decalageSubmodule f n).subtype))
    fun n ↦ by
      refine ConcreteCategory.ext_apply fun x ↦ ?_
      change f ^ (n + 1).toNat • Subtype.val ((ηK).d n (n + 1) x) =
        (K).d n (n + 1) (f ^ n.toNat • x.val)
      by_cases hn : 0 ≤ n
      · rw [map_smul, ← smul_principalDecalage_d (isSMulRegular_koszulCochainComplex_X D hD hf),
          show (n + 1).toNat = n.toNat + 1 by omega, pow_succ, mul_smul]
      · have hz : x = 0 := Subtype.ext (Subtype.ext (funext fun J ↦
          mem_koszulCochainsInt.mp x.val.property J (by omega)))
        rw [hz, map_zero]
        simp

lemma fromKoszulDecalage_f_apply (n : ℤ) (x : (ηK).X n) (J : Finset ι) :
    ((fromKoszulDecalage D hD hf).f n x).val J = f ^ #J • x.val.val J := by
  change f ^ n.toNat • x.val.val J = _
  by_cases h : (#J : ℤ) = n
  · rw [show n.toNat = #J by omega]
  · rw [mem_koszulCochainsInt.mp x.val.property J h, smul_zero, smul_zero]

lemma isIso_localized_fromKoszulDecalage [Small.{max w v} R] (T : Submonoid R) (ht : f ∈ T) :
    IsIso (((localizedModuleFunctor T).mapHomologicalComplex _).map
      (fromKoszulDecalage D hD hf)) := by
  suffices ∀ n, IsIso ((((localizedModuleFunctor T).mapHomologicalComplex _).map
      (fromKoszulDecalage D hD hf)).f n) from HomologicalComplex.Hom.isIso_of_components _
  intro n
  exact localized_inclusion ((K).decalageSubmodule f n) (smul_mem_decalageSubmodule f) n.toNat T ht

end TauCeti
