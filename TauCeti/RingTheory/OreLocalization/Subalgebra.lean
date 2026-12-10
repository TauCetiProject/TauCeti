/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.OreLocalization.Ring
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Ore localizations of subalgebras

If one subalgebra is generated from another by adjoining inverses of a left Ore set, then
`Subalgebra.oreLocalizationEquiv` identifies it with the Ore localization of the smaller
subalgebra. These equivalences commute with inclusions of denominator submonoids and target
subalgebras.
-/

public section

open scoped OreLocalization

namespace Subalgebra

section OreLocalizationEquiv

variable {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  {A A' : Subalgebra R B} (hAA' : A ≤ A') (S : Submonoid A) [OreLocalization.OreSet S]

private noncomputable def oreLocalizationLift
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s)) : OreLocalization S A →ₐ[R] A' :=
  OreLocalization.universalAlgHom (Subalgebra.inclusion hAA')
    (IsUnit.liftRight ((Subalgebra.inclusion hAA').toMonoidHom.comp S.subtype) hunit)
    (fun s ↦ (hunit s).unit_spec.symm)

private theorem coe_oreLocalizationLift_apply
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s)) (a : A) (s : S) :
    (↑(oreLocalizationLift hAA' S hunit (a /ₒ s)) : B) =
      (↑(Units.map A'.val.toMonoidHom (hunit s).unit)⁻¹ : B) * (a : B) := by
  have hφ : oreLocalizationLift hAA' S hunit (a /ₒ s) =
      ((hunit s).unit⁻¹ : A'ˣ) * Subalgebra.inclusion hAA' a :=
    OreLocalization.universalAlgHom_apply _ _ _ a s
  rw [hφ, MulMemClass.coe_mul, coe_inclusion]
  exact congrArg (· * (a : B))
    ((Units.coe_map_inv A'.val.toMonoidHom _).trans (A'.val_apply _)).symm

private theorem coe_oreLocalizationLift_one_oreDiv_of_mul_eq_one
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s)) (s : S) {b : B}
    (hb : ((s : A) : B) * b = 1) :
    (oreLocalizationLift hAA' S hunit ((1 : A) /ₒ s) : B) = b := by
  rw [coe_oreLocalizationLift_apply, OneMemClass.coe_one, mul_one]
  exact (Units.map A'.val.toMonoidHom (hunit s).unit).inv_eq_of_mul_eq_one_right (by simpa using hb)

private theorem oreLocalizationLift_surjective
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) :
    Function.Surjective (oreLocalizationLift hAA' S hunit) := by
  let φ := oreLocalizationLift hAA' S hunit
  have hle : A' ≤ (A'.val.comp φ).range := by
    refine hgen.trans (sup_le ?_ (Algebra.adjoin_le ?_))
    · intro a ha
      refine (AlgHom.mem_range _).mpr ⟨OreLocalization.numeratorHom ⟨a, ha⟩, ?_⟩
      simp [φ, oreLocalizationLift]
    · rintro b ⟨s, hb⟩
      exact (AlgHom.mem_range _).mpr
        ⟨(1 : A) /ₒ s, coe_oreLocalizationLift_one_oreDiv_of_mul_eq_one hAA' S hunit s hb⟩
  intro a'
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).mp (hle a'.property)
  exact ⟨x, Subtype.ext hx⟩

/-- If `A ≤ A'` are `R`-subalgebras of `B` and `A'` is generated over `A` by right inverses of a
left Ore set `S ⊆ A` whose elements become units in `A'`, then `A[S⁻¹]` is canonically
`R`-algebra isomorphic to `A'`. -/
noncomputable def oreLocalizationEquiv
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) :
    OreLocalization S A ≃ₐ[R] A' :=
  AlgEquiv.ofBijective (oreLocalizationLift hAA' S hunit)
    ⟨OreLocalization.universalAlgHom_injective _ _ _ (Subalgebra.inclusion_injective hAA'),
      oreLocalizationLift_surjective hAA' S hunit hgen⟩

@[simp]
theorem oreLocalizationEquiv_numeratorHom
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) (a : A) :
    oreLocalizationEquiv hAA' S hunit hgen (a /ₒ (1 : S)) =
      Subalgebra.inclusion hAA' a :=
  OreLocalization.universalAlgHom_numeratorHom _ _ _ a

@[simp]
theorem oreLocalizationEquiv_symm_inclusion
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) (a : A) :
    (oreLocalizationEquiv hAA' S hunit hgen).symm (Subalgebra.inclusion hAA' a) =
      OreLocalization.numeratorHom a :=
  (oreLocalizationEquiv hAA' S hunit hgen).symm_apply_eq.mpr
    (oreLocalizationEquiv_numeratorHom hAA' S hunit hgen a).symm

/-- The inverse of the included denominator multiplies the included numerator on the left. -/
theorem oreLocalizationEquiv_apply
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1})
    (a : A) (s : S) :
    oreLocalizationEquiv hAA' S hunit hgen (a /ₒ s) =
      ((hunit s).unit⁻¹ : A'ˣ) * Subalgebra.inclusion hAA' a :=
  OreLocalization.universalAlgHom_apply _ _ _ a s

/-- If the denominator has ambient unit value `u`, the ambient value of the image of
the fraction is `u⁻¹` times the numerator. -/
theorem coe_oreLocalizationEquiv_apply_of_unit
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1})
    (a : A) (s : S) {u : Bˣ} (hu : (u : B) = ((s : A) : B)) :
    (↑(oreLocalizationEquiv hAA' S hunit hgen (a /ₒ s)) : B) = ↑u⁻¹ * (a : B) := by
  have heq : Units.map A'.val.toMonoidHom (hunit s).unit = u := by
    apply Units.ext
    rw [Units.coe_map]
    calc
      _ = (↑((hunit s).unit) : B) := A'.val_apply _
      _ = (s : B) := by rw [(hunit s).unit_spec, coe_inclusion]
      _ = (u : B) := hu.symm
  exact (coe_oreLocalizationLift_apply hAA' S hunit a s).trans (by rw [heq])

/-- Any `R`-algebra homomorphism `A[S⁻¹] →ₐ[R] A'` agreeing with `Subalgebra.inclusion hAA'` on
numerators coincides with `oreLocalizationEquiv`. -/
theorem oreLocalizationEquiv_unique
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1})
    (φ : OreLocalization S A →ₐ[R] A')
    (hφ : ∀ a : A, φ (OreLocalization.numeratorHom a) = Subalgebra.inclusion hAA' a) :
    φ = (oreLocalizationEquiv hAA' S hunit hgen).toAlgHom :=
  OreLocalization.universalAlgHom_unique _ _ _ φ hφ

/-- Enlarging the localized submonoid and target subalgebra commutes with `oreLocalizationEquiv`
via `OreLocalization.algMapOfLE` and `Subalgebra.inclusion`. -/
theorem oreLocalizationEquiv_comp_algMapOfLE {A₁ A₂ : Subalgebra R B}
    (hAA₁ : A ≤ A₁) (hA₁₂ : A₁ ≤ A₂)
    {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁] [OreLocalization.OreSet S₂]
    (hS₁₂ : S₁ ≤ S₂)
    (hunit₁ : ∀ s : S₁, IsUnit (Subalgebra.inclusion hAA₁ s))
    (hgen₁ : A₁ ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S₁, ((s : A) : B) * b = 1})
    (hunit₂ : ∀ s : S₂, IsUnit (Subalgebra.inclusion (hAA₁.trans hA₁₂) s))
    (hgen₂ : A₂ ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S₂, ((s : A) : B) * b = 1}) :
    (oreLocalizationEquiv (hAA₁.trans hA₁₂) S₂ hunit₂ hgen₂).toAlgHom.comp
        (OreLocalization.algMapOfLE R hS₁₂) =
      (Subalgebra.inclusion hA₁₂).comp
        (oreLocalizationEquiv hAA₁ S₁ hunit₁ hgen₁).toAlgHom := by
  apply OreLocalization.algHom_ext
  apply AlgHom.ext
  intro a
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, OreLocalization.numeratorAlgHom_apply,
    OreLocalization.numeratorHom_apply, OreLocalization.algMapOfLE_apply, map_one,
    oreLocalizationEquiv_numeratorHom]
  exact (Subalgebra.inclusion_inclusion hAA₁ hA₁₂ a).symm

end OreLocalizationEquiv

end Subalgebra
