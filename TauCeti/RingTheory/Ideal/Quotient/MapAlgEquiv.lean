/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotients along a map through which the residue map factors

Let `φ : A → B` be a map of `R`-algebras and `I` an ideal of `A`. If the residue map `A → A ⧸ I`
factors through `φ`, and `R`-algebra maps `B → B ⧸ I B` are determined by their restrictions to `A`,
then the induced map `A ⧸ I → B ⧸ I B` is an isomorphism (`AlgHom.quotientMapAlgEquivOfLift`).

This is the argument computing the infinitesimal neighbourhoods of a subdomain of a maximal spectrum
from its universal property (`TauCeti.IsSubdomainMap.quotientAlgEquiv`).
-/

public section

variable {R A B : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

namespace AlgHom

/-- If the residue map `A → A ⧸ I` factors through `φ : A → B` as `χ ∘ φ`, and `R`-algebra maps
`B → B ⧸ I B` are determined by their restrictions to `A`, then `φ` induces an isomorphism
`A ⧸ I ≃ B ⧸ I B`, with inverse induced by `χ`. -/
def quotientMapAlgEquivOfLift (φ : A →ₐ[R] B) (I : Ideal A) (χ : B →ₐ[R] A ⧸ I)
    (hχ : χ.comp φ = Ideal.Quotient.mkₐ R I)
    (hext : ∀ χ₁ χ₂ : B →ₐ[R] B ⧸ I.map (φ : A →+* B), χ₁.comp φ = χ₂.comp φ → χ₁ = χ₂) :
    (A ⧸ I) ≃ₐ[R] B ⧸ I.map (φ : A →+* B) :=
  -- `χ` vanishes on `I B`, since `χ ∘ φ` vanishes on `I`.
  have hχI (b : B) (hb : b ∈ I.map (φ : A →+* B)) : χ b = 0 := by
    refine (Ideal.map_le_iff_le_comap.mpr (fun a ha ↦ ?_) hb : b ∈ RingHom.ker (χ : B →+* A ⧸ I))
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply, hχ,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  AlgEquiv.ofAlgHom (Ideal.quotientMapₐ _ φ Ideal.le_comap_map) (Ideal.Quotient.liftₐ _ χ hχI)
    (Ideal.Quotient.algHom_ext R <| hext _ _ <| by
      -- Both composites `B → B ⧸ I B` restrict along `φ` to the residue map of `φ`.
      simp only [AlgHom.comp_assoc, AlgHom.id_comp]
      rw [← AlgHom.comp_assoc (Ideal.Quotient.liftₐ _ χ hχI), Ideal.Quotient.liftₐ_comp, hχ,
        Ideal.quotient_map_comp_mkₐ])
    (Ideal.Quotient.algHom_ext R <| by
      rw [AlgHom.comp_assoc, Ideal.quotient_map_comp_mkₐ, ← AlgHom.comp_assoc,
        Ideal.Quotient.liftₐ_comp, hχ, AlgHom.id_comp])

@[simp]
theorem quotientMapAlgEquivOfLift_mk (φ : A →ₐ[R] B) (I : Ideal A) (χ : B →ₐ[R] A ⧸ I)
    (hχ : χ.comp φ = Ideal.Quotient.mkₐ R I)
    (hext : ∀ χ₁ χ₂ : B →ₐ[R] B ⧸ I.map (φ : A →+* B), χ₁.comp φ = χ₂.comp φ → χ₁ = χ₂) (a : A) :
    φ.quotientMapAlgEquivOfLift I χ hχ hext (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (I.map (φ : A →+* B)) (φ a) :=
  (rfl)

@[simp]
theorem quotientMapAlgEquivOfLift_symm_mk (φ : A →ₐ[R] B) (I : Ideal A) (χ : B →ₐ[R] A ⧸ I)
    (hχ : χ.comp φ = Ideal.Quotient.mkₐ R I)
    (hext : ∀ χ₁ χ₂ : B →ₐ[R] B ⧸ I.map (φ : A →+* B), χ₁.comp φ = χ₂.comp φ → χ₁ = χ₂) (b : B) :
    (φ.quotientMapAlgEquivOfLift I χ hχ hext).symm (Ideal.Quotient.mk (I.map (φ : A →+* B)) b) =
      χ b :=
  (rfl)

end AlgHom
