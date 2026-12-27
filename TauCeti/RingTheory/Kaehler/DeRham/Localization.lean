/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange

/-!
# The de Rham algebra of a localization

Let `A` be an `R`-algebra and `B` the localization of `A` at a submonoid `S`. The pullback of
differential forms `⋀_A Ω[A⁄R] → ⋀_B Ω[B⁄R]` exhibits the de Rham algebra of `B` as the localization
of that of `A` at `S`: two forms on `A` agree on `B` exactly when some `s ∈ S` identifies them, and
every form on `B` is `s⁻¹` times a form on `A`. For the module of differentials itself this is
Mathlib's `KaehlerDifferential.isLocalizedModule_map`.

If `A` is a domain with `Ω[A⁄R]` projective, for instance a formally smooth `R`-algebra, it follows
that a form on `A` is determined by its restriction to the fraction field.

## Main results

* `TauCeti.KaehlerDeRham.map_eq_map_iff_exists_smul_eq`: when two forms on `A` agree on `S⁻¹A`.
* `TauCeti.KaehlerDeRham.exists_smul_eq_map`: every form on `S⁻¹A` is a fraction of a form on `A`.
* `TauCeti.KaehlerDeRham.map_injective_of_isFractionRing`: injectivity of the pullback to the
  fraction field.

## References

* The Stacks Project, Tag 00RT, for the localization of the module of differentials.
-/

public section

open KaehlerDifferential TensorProduct

namespace TauCeti.KaehlerDeRham
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

variable (R A B) in
/-- The pullback of forms, `A`-linearly. -/
private noncomputable def linearMap : ExteriorAlgebra A Ω[A⁄R] →ₗ[A] ExteriorAlgebra B Ω[B⁄R] where
  __ := (map (IsScalarTower.toAlgHom R A B)).toAlgHom.toLinearMap
  map_smul' a x := (map_smul (IsScalarTower.toAlgHom R A B) a x).trans (algebraMap_smul B a _)

private theorem linearMap_apply (x : ExteriorAlgebra A Ω[A⁄R]) :
    linearMap R A B x = map (IsScalarTower.toAlgHom R A B) x :=
  rfl

variable (S : Submonoid A) [IsLocalization S B]

private theorem isLocalizedModule_linearMap : IsLocalizedModule S (linearMap R A B) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  let e := tensorKaehlerEquivOfFormallyEtale R A B
  have he : Function.Bijective (ExteriorAlgebra.map e.toLinearMap) :=
    ⟨ExteriorAlgebra.map_injective ⟨e.symm.toLinearMap, by ext; simp⟩,
      ExteriorAlgebra.map_surjective_iff.mpr e.surjective⟩
  rw [isLocalizedModule_iff_isBaseChange S B]
  refine .of_equiv ((ExteriorAlgebra.baseChangeEquiv A Ω[A⁄R] B).trans
    (AlgEquiv.ofBijective _ he)).toLinearEquiv fun x ↦ ?_
  simp only [linearMap_apply, AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply,
    AlgEquiv.coe_ofBijective]
  induction x using inductionOn with
  | algebraMap a => simp
  | ι_D a =>
    rw [map_ι, mapSemilinear_D]
    simp [ExteriorAlgebra.baseChangeEquiv_apply, e]
  | mul x y hx hy =>
    simp only [← Algebra.TensorProduct.includeRight_apply, map_mul] at hx hy ⊢
    rw [hx, hy]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

/-- Two forms on `A` have the same pullback to the localization `B = S⁻¹A` exactly when they agree
after multiplication by some element of `S`. -/
theorem map_eq_map_iff_exists_smul_eq {x y : ExteriorAlgebra A Ω[A⁄R]} :
    map (IsScalarTower.toAlgHom R A B) x = map (IsScalarTower.toAlgHom R A B) y ↔
      ∃ s : S, s • x = s • y := by
  have := isLocalizedModule_linearMap (R := R) (B := B) S
  exact IsLocalizedModule.eq_iff_exists S (linearMap R A B)

/-- Every form on the localization `B = S⁻¹A` becomes the pullback of a form on `A` after
multiplication by some element of `S`. -/
theorem exists_smul_eq_map (ω : ExteriorAlgebra B Ω[B⁄R]) :
    ∃ (s : S) (x : ExteriorAlgebra A Ω[A⁄R]),
      algebraMap A B s • ω = map (IsScalarTower.toAlgHom R A B) x := by
  have := isLocalizedModule_linearMap (R := R) (B := B) S
  obtain ⟨⟨x, s⟩, h⟩ := IsLocalizedModule.surj S (linearMap R A B) ω
  exact ⟨s, x, (algebraMap_smul B (s : A) ω).trans h⟩

/-- **Forms on a domain embed in the forms on its fraction field** when the module of differentials
is projective. -/
theorem map_injective_of_isFractionRing {K : Type*} [Field K] [Algebra R K] [Algebra A K]
    [IsScalarTower R A K] [IsFractionRing A K] [Module.Projective A Ω[A⁄R]] :
    Function.Injective (map (IsScalarTower.toAlgHom R A K)) := by
  have : IsDomain A := IsDomain.of_faithfulSMul A K
  intro x y h
  obtain ⟨s, hs⟩ := (map_eq_map_iff_exists_smul_eq (nonZeroDivisors A)).1 h
  exact smul_right_injective _ (nonZeroDivisors.ne_zero s.property) hs

end TauCeti.KaehlerDeRham
