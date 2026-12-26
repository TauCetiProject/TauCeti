/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DividedMap
public import TauCeti.RingTheory.KoszulComplex.CochainComplex

/-!
# Divided comparison maps on commuting Koszul complexes

A coefficient map that intertwines each operator up to the same factor `f`
induces a chain map into the principal décalage of the target.
-/

public section

noncomputable section

open CategoryTheory CochainComplex Finset

universe u v

namespace TauCeti

variable {R : Type u} [CommRing R] {ι : Type*} [LinearOrder ι]
  {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {D : ι → Module.End R M} {E : ι → Module.End R N}
  (hD : Pairwise fun i j ↦ Commute (D i) (D j))
  (hE : Pairwise fun i j ↦ Commute (E i) (E j))
  {f : R} (hf : IsSMulRegular N f) (u : M →ₗ[R] N)
  (hu : ∀ i x, E i (u x) = f • u (D i x))

include hu in
lemma koszulCochainDifferential_comp_scaled (ω : Finset ι → M) :
    koszulCochainDifferential E (u ∘ ω) = f • (u ∘ koszulCochainDifferential D ω) := by
  ext J
  simp only [koszulCochainDifferential_apply, Function.comp_apply, Pi.smul_apply, hu,
    map_sum, map_zsmul_unit, smul_sum, smul_comm f]

private def onCochains (n : ℤ) :
    koszulCochainsInt R ι M n →ₗ[R] koszulCochainsInt R ι N n where
  toFun x := ⟨u ∘ x.val, comp_mem_koszulCochainsInt u x.property⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add u _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smul u _ _)

/-- Apply the coefficient map on each summand and divide the target differential. -/
def koszulPrincipalDecalageLift :
    koszulCochainComplex D hD ⟶ (koszulCochainComplex E hE).principalDecalage f
      (isSMulRegular_koszulCochainComplex_X _ _ hf) :=
  principalDecalageLift _ (onCochains u) fun n x ↦ by
    apply Subtype.ext
    rw [koszulCochainComplex_d_apply _ _ rfl]
    change f • (u ∘ Subtype.val ((koszulCochainComplex D hD).d n (n + 1) x)) = _
    rw [koszulCochainComplex_d_apply _ _ rfl]
    exact (koszulCochainDifferential_comp_scaled u hu _).symm

@[simp]
lemma koszulPrincipalDecalageLift_f_apply (n : ℤ) (x : (koszulCochainComplex D hD).X n)
    (J : Finset ι) :
    ((koszulPrincipalDecalageLift hD hE hf u hu).f n x).val.val J = u (x.val J) := by
  erw [koszulPrincipalDecalageLift, principalDecalageLift_f_apply]
  rfl

end TauCeti
