/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Ops
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Character twists of period-admissible representations and linear extensions

Twisting an `R`-linear representation `ρ : Representation F G V` by a scalar character `μ : G → R`
(`ρ' g v = μ g • ρ g v`) via the surjective `G`-equivariant pairing `(a, v) ↦ a • v` gives:

* `TauCeti.eval₂_comp_C_mul_X`: `(Q.comp (C c * X)).eval₂ f β = Q.eval₂ f (f c * β)`.
* `Representation.coeffBaseChange`: `R →+* Module.End B (B ⊗[F] V)` from `R`-scalar multiplication.
* `Representation.commute_coeffBaseChange_periodLinearExt`: `coeffBaseChange` commutes with
  `periodLinearExt` for `R`-linear `ρ` and `f`.
* `Representation.periodComparison_surjective_of_characterTwist`: admissibility passes from `ρ` and
  `ρ_μ` to `ρ'`.
* `Representation.periodLinearExt_of_characterTwist`: `periodLinearExt ρ' = coeffBaseChange c *
  periodLinearExt ρ` when `periodLinearExt ρ_μ (1 ⊗ 1) = 1 ⊗ c`.
* `Representation.eval₂_periodLinearExt_eq_zero_of_characterTwist`: if `X - C c` kills
  `periodLinearExt ρ_μ` and `Q (c X)` kills `periodLinearExt ρ`, then `Q` kills
  `periodLinearExt ρ'`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque **223**
  (1994), Exp. III.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Ch. 5.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Characters.lean` (`New.GaloisRep.twistPairing_decompRep`,
`New.GaloisRep.isAdmissible_twist`, `New.GaloisRep.eval₂_comp_C_mul_X`,
`New.GaloisRep.PolyKillsAt.twist`).
-/

public section

open Module TensorProduct Polynomial
open scoped TensorProduct Polynomial

/-- Evaluating `Q.comp (C c * X)` at an element `β` that commutes with the image of `f` equals
evaluating `Q` at `f c * β`. -/
theorem TauCeti.eval₂_comp_C_mul_X {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S} {β : S}
    (hcomm : ∀ a : R, Commute (f a) β) (Q : R[X]) (c : R) :
    (Q.comp (C c * X)).eval₂ f β = Q.eval₂ f (f c * β) := by
  let φ : R[X] →+* S := eval₂RingHom' f β hcomm
  have hφC : φ.comp C = f := RingHom.ext fun a ↦ eval₂_C f β
  calc
    (Q.comp (C c * X)).eval₂ f β = Q.eval₂ (φ.comp C) (φ (C c * X)) := Q.hom_eval₂ C φ (C c * X)
    _ = Q.eval₂ f (f c * β) := by simp [hφC, map_mul φ, φ]

namespace Representation

/-- The ring homomorphism `R →+* Module.End B (B ⊗[F] V)` extending `R`-scalar multiplication on
`V` by `B`-linearity. -/
noncomputable def coeffBaseChange (F B R V : Type*) [CommSemiring F] [CommSemiring B]
    [Algebra F B] [CommSemiring R] [Algebra F R] [AddCommMonoid V] [Module F V] [Module R V]
    [IsScalarTower F R V] : R →+* Module.End B (B ⊗[F] V) where
  toFun a := (Algebra.lsmul F F V a).baseChange B
  map_one' := by ext v; simp
  map_mul' a b := by ext v; simp
  map_zero' := by ext v; simp
  map_add' a b := by ext v; simp

@[simp]
theorem coeffBaseChange_apply_tmul {F B R V : Type*} [CommSemiring F] [CommSemiring B]
    [Algebra F B] [CommSemiring R] [Algebra F R] [AddCommMonoid V] [Module F V] [Module R V]
    [IsScalarTower F R V] (a : R) (b : B) (v : V) :
    coeffBaseChange F B R V a (b ⊗ₜ[F] v) = b ⊗ₜ[F] (a • v) := by
  simp [coeffBaseChange]

section CharacterTwist

variable {F G : Type*} (B E : Type*) {R V : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [AddCommGroup V] [Module F V]

/-- If `ρ` and `f` are `R`-linear, then `coeffBaseChange F B R V a` commutes with the `B`-linea
extension of `φ ⊗ f`. -/
theorem commute_coeffBaseChange_periodLinearExt [CommSemiring R] [Algebra F R] [Module R V]
    [IsScalarTower F R V] (ρ : Representation F G V)
    (hbij : Function.Bijective (ρ.periodComparison B E)) (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v)
    (hfR : ∀ (a : R) (v : V), f (a • v) = a • f v) (a : R) :
    Commute (coeffBaseChange F B R V a)
      (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem)) := by
  let g : ρ.IntertwiningMap ρ :=
    { toLinearMap := Algebra.lsmul F F V a
      isIntertwining' := fun x ↦ LinearMap.ext fun v ↦ (hρR x a v).symm }
  exact commute_baseChange_periodLinearExt (B := B) (E := E) ρ hbij φ f g hφE hmem
    (LinearMap.ext fun v ↦ (hfR a v).symm)

variable [CommRing R] [Algebra F R] [Module R V] [IsScalarTower F R V]
  {ρ_μ : Representation F G R} {ρ ρ' : Representation F G V} {μ : G → R}

/-- Admissibility (`Function.Surjective (periodComparison B E)`) passes from `ρ` and the scala
character `ρ_μ` (`ρ_μ g a = μ g * a`) to the twist `ρ'` (`ρ' g v = μ g • ρ g v`). -/
theorem periodComparison_surjective_of_characterTwist (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparison B E))
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (ρ'.periodComparison B E) :=
  periodComparison_surjective_of_bilinear B E (Algebra.lsmul F F V).toLinearMap
    (fun g a v ↦ by simp [hμ, hρ', hρR]) (fun v ↦ ⟨(1 : R) ⊗ₜ[F] v, by simp⟩) hsurj_μ hsurj

/-- On `ρ' = μ • ρ`, if `periodLinearExt` on `ρ_μ` sends `1 ⊗ 1` to `1 ⊗ c`, then
`periodLinearExt` on `ρ'` equals `coeffBaseChange F B R V c * periodLinearExt ρ`. -/
theorem periodLinearExt_of_characterTwist (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hbij_μ : Function.Bijective (ρ_μ.periodComparison B E))
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (ρ'.periodComparison B E))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    (hmem_μ : ∀ x ∈ ρ_μ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f_μ x ∈ ρ_μ.periodInvariants B E)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hmem' : ∀ x ∈ ρ'.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f' x ∈ ρ'.periodInvariants B E) {c : R}
    (hc : ρ_μ.periodLinearExt B E hbij_μ (ρ_μ.periodInvariantsEnd B E φ f_μ hφE hmem_μ)
      ((1 : B) ⊗ₜ[F] (1 : R)) = (1 : B) ⊗ₜ[F] c) :
    ρ'.periodLinearExt B E hbij' (ρ'.periodInvariantsEnd B E φ f' hφE hmem') =
      coeffBaseChange F B R V c *
        ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) := by
  have hcomp := LinearMap.liftBaseChange_comp_periodLinearExt (B := B) (E := E)
    (Algebra.lsmul F F V).toLinearMap (fun g a v ↦ by simp [hμ, hρ', hρR])
    hbij_μ hbij hbij' φ f_μ f f' hφE hf hmem_μ hmem hmem'
  ext v
  have hv := (LinearMap.congr_fun₂ hcomp ((1 : B) ⊗ₜ[F] (1 : R)) ((1 : B) ⊗ₜ[F] v)).symm
  simpa [hc, coeffBaseChange, mul_apply_eq_comp] using hv

/-- If `X - C c` annihilates `periodLinearExt` on the character `ρ_μ` and `Q.comp (C c * X)`
annihilates `periodLinearExt` on `ρ`, then `Q` annihilates `periodLinearExt` on `ρ' = μ • ρ`. -/
theorem eval₂_periodLinearExt_eq_zero_of_characterTwist (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hbij_μ : Function.Bijective (ρ_μ.periodComparison B E))
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (ρ'.periodComparison B E))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    (hfR : ∀ (a : R) (v : V), f (a • v) = a • f v)
    (hmem_μ : ∀ x ∈ ρ_μ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f_μ x ∈ ρ_μ.periodInvariants B E)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hmem' : ∀ x ∈ ρ'.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f' x ∈ ρ'.periodInvariants B E) {c : R} {Q : R[X]}
    (hkill_μ : (X - C c).eval₂ (coeffBaseChange F B R R)
      (ρ_μ.periodLinearExt B E hbij_μ (ρ_μ.periodInvariantsEnd B E φ f_μ hφE hmem_μ)) = 0)
    (hkill : (Q.comp (C c * X)).eval₂ (coeffBaseChange F B R V)
      (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem)) = 0) :
    Q.eval₂ (coeffBaseChange F B R V)
      (ρ'.periodLinearExt B E hbij' (ρ'.periodInvariantsEnd B E φ f' hφE hmem')) = 0 := by
  have hc : ρ_μ.periodLinearExt B E hbij_μ (ρ_μ.periodInvariantsEnd B E φ f_μ hφE hmem_μ)
      ((1 : B) ⊗ₜ[F] (1 : R)) = (1 : B) ⊗ₜ[F] c := by
    simpa [sub_eq_zero] using LinearMap.congr_fun hkill_μ ((1 : B) ⊗ₜ[F] (1 : R))
  rw [periodLinearExt_of_characterTwist B E hμ hρR hρ' hbij_μ hbij hbij' φ f_μ f f' hφE hf
    hmem_μ hmem hmem' hc, ← TauCeti.eval₂_comp_C_mul_X
    (commute_coeffBaseChange_periodLinearExt B E ρ hbij φ f hφE hmem hρR hfR), hkill]

end CharacterTwist

end Representation
