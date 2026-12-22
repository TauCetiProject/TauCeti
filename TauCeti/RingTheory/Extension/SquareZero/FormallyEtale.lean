/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Lifting
public import TauCeti.RingTheory.Extension.SquareZero.Basic

/-!
# Unique natural lifts of formally étale algebras along square-zero extensions

Unique natural lifts of `A`-algebra maps `K →ₐ[A] B` from a formally étale `A`-algebra `K` along
square-zero extensions (`TauCeti.SquareZeroExtension`), built directly on
`Algebra.FormallySmooth.liftOfSurjective`, `Algebra.FormallyUnramified.ext'`, and
`Algebra.FormallyEtale.existsUnique_lift_of_surjective`.

## Main definitions and results

* `TauCeti.SquareZeroExtension.existsUnique_lift_of_formallyEtale`, `liftOfFormallyEtale`,
  `π_comp_liftOfFormallyEtale`, `π_liftOfFormallyEtale`, `liftOfFormallyEtale_unique`,
  `comp_liftOfFormallyEtale`: unique natural lifts along a `SquareZeroExtension`.
* `TauCeti.SquareZeroExtension.existsUnique_lift_of_isSeparable`: specialization to a separable
  field extension `K / F` over a localization `F` of `A` (such as `ℤ_p → ℚ_p → ℚ_p^alg`).

## References

* `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `src/Lib/PadicComparison/HodgeTate/GenericFibre.lean`
  (`New.Variety.PadicTest.existsUnique_lift_thickening`, `New.Variety.PadicTest.uniqueLift`,
  `New.Variety.PadicTest.mapThickening_uniqueLift`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

noncomputable section

namespace TauCeti.SquareZeroExtension

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]

section CommRing

variable {K : Type*} [CommRing K] [Algebra A K] [Algebra.FormallyEtale A K]

/-- Unique lift of `s : K →ₐ[A] B` along `E.π : E.Ring →ₐ[A] B` for formally étale `K`. -/
theorem existsUnique_lift_of_formallyEtale
    (E : SquareZeroExtension A B M) (s : K →ₐ[A] B) :
    ∃! ρ : K →ₐ[A] E.Ring, E.π.comp ρ = s :=
  Algebra.FormallyEtale.existsUnique_lift_of_surjective E.π E.π_surjective ⟨2, E.sq_ker_π⟩ s

/-- The unique lift `K →ₐ[A] E.Ring` of `s : K →ₐ[A] B` along a square-zero extension `E`. -/
def liftOfFormallyEtale (E : SquareZeroExtension A B M) (s : K →ₐ[A] B) : K →ₐ[A] E.Ring :=
  Algebra.FormallySmooth.liftOfSurjective s E.π E.π_surjective ⟨2, E.sq_ker_π⟩

/-- Composing `E.liftOfFormallyEtale s` with `E.π` recovers `s`. -/
@[simp] theorem π_comp_liftOfFormallyEtale (E : SquareZeroExtension A B M) (s : K →ₐ[A] B) :
    E.π.comp (E.liftOfFormallyEtale s) = s :=
  AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply s E.π E.π_surjective ⟨2, E.sq_ker_π⟩)

/-- Evaluation of `E.π` on `E.liftOfFormallyEtale s x`. -/
@[simp] theorem π_liftOfFormallyEtale (E : SquareZeroExtension A B M) (s : K →ₐ[A] B) (x : K) :
    E.π (E.liftOfFormallyEtale s x) = s x :=
  Algebra.FormallySmooth.liftOfSurjective_apply s E.π E.π_surjective ⟨2, E.sq_ker_π⟩ x

/-- Any `A`-algebra map `ρ : K →ₐ[A] E.Ring` lifting `s` equals `E.liftOfFormallyEtale s`. -/
theorem liftOfFormallyEtale_unique (E : SquareZeroExtension A B M)
    {s : K →ₐ[A] B} {ρ : K →ₐ[A] E.Ring} (hρ : E.π.comp ρ = s) :
    ρ = E.liftOfFormallyEtale s :=
  Algebra.FormallyUnramified.ext' (E.π : E.Ring →+* B) ⟨2, E.sq_ker_π⟩ ρ
    (E.liftOfFormallyEtale s) fun z ↦
      (AlgHom.congr_fun hρ z).trans (E.π_liftOfFormallyEtale s z).symm

/-- **Naturality of formally étale lifts.** A commutative square `(fE, fB)` between square-zero
extensions carries `E₁.liftOfFormallyEtale s` to `E₂.liftOfFormallyEtale (fB.comp s)`. -/
theorem comp_liftOfFormallyEtale {B₂ M₂ : Type*} [CommRing B₂] [Algebra A B₂]
    [AddCommGroup M₂] [Module B₂ M₂] (E₁ : SquareZeroExtension A B M)
    (E₂ : SquareZeroExtension A B₂ M₂) (fE : E₁.Ring →ₐ[A] E₂.Ring) (fB : B →ₐ[A] B₂)
    (hsq : E₂.π.comp fE = fB.comp E₁.π) (s : K →ₐ[A] B) :
    fE.comp (E₁.liftOfFormallyEtale s) = E₂.liftOfFormallyEtale (fB.comp s) :=
  E₂.liftOfFormallyEtale_unique <| by
    rw [← AlgHom.comp_assoc, hsq, AlgHom.comp_assoc, E₁.π_comp_liftOfFormallyEtale]

end CommRing

/-- Specialization to a separable field extension `K / F` where `F` is a localization of `A`
(for example `ℤ_p → ℚ_p → ℚ_p^alg`): every `s : K →ₐ[A] B` lifts uniquely along `E.π`. -/
theorem existsUnique_lift_of_isSeparable {F K : Type*} [Field F] [Field K]
    [Algebra A F] [Algebra A K] [Algebra F K] [IsScalarTower A F K] {S : Submonoid A}
    [IsLocalization S F] [Algebra.IsSeparable F K] (E : SquareZeroExtension A B M)
    (s : K →ₐ[A] B) : ∃! ρ : K →ₐ[A] E.Ring, E.π.comp ρ = s :=
  Algebra.FormallyEtale.existsUnique_lift_of_isSeparable (F := F) (S := S)
    E.π E.π_surjective ⟨2, E.sq_ker_π⟩ s

end TauCeti.SquareZeroExtension
