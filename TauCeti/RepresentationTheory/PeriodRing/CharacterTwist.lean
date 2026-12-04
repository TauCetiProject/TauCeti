/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Ops
import TauCeti.Algebra.Polynomial.Eval.Degree
import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Character twists of period-admissible representations and linear extensions

Twisting an `R`-linear representation `ρ : Representation F G V` by a scalar character `μ : G → R`
(`ρ' g v = μ g • ρ g v`) via the surjective `G`-equivariant pairing `(a, v) ↦ a • v` gives:

* `Representation.lsmul_characterTwist_equivariant`: `Algebra.lsmul F F V` is `G`-equivariant from
  `(ρ_μ, ρ)` to the twist `ρ'`.
* `Representation.periodComparison_surjective_of_characterTwist`: admissibility passes from `ρ` and
  `ρ_μ` to `ρ'`.
* `Representation.periodLinearExt_of_characterTwist`: `periodLinearExt ρ' =
  (Algebra.lsmul F F V c).baseChange B * periodLinearExt ρ` when
  `periodLinearExt ρ_μ (1 ⊗ 1) = 1 ⊗ c`.
* `Representation.eval₂_periodLinearExt_eq_zero_of_characterTwist`: if `X - C c` kills
  `periodLinearExt ρ_μ` and `Q (c X)` kills `periodLinearExt ρ`, then `Q` kills
  `periodLinearExt ρ'`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Ch. 5.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Characters.lean` (`New.GaloisRep.twistPairing_decompRep`,
`New.GaloisRep.isAdmissible_twist`, `New.GaloisRep.PolyKillsAt.twist`).
-/

public section

open Module TensorProduct Polynomial
open scoped TensorProduct Polynomial

namespace Representation

section CharacterTwist

variable {F G : Type*} (B E : Type*) {R V : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [AddCommGroup V] [Module F V] [CommRing R] [Algebra F R] [Module R V] [IsScalarTower F R V]
  {ρ_μ : Representation F G R} {ρ ρ' : Representation F G V} {μ : G → R}

/-- Scalar multiplication `(a, v) ↦ a • v` is `G`-equivariant from `(ρ_μ, ρ)` to the character
twist `ρ'` (`ρ' g v = μ g • ρ g v`). -/
theorem lsmul_characterTwist_equivariant (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (g : G) (a : R) (v : V) :
    Algebra.lsmul F F V (ρ_μ g a) (ρ g v) = ρ' g (Algebra.lsmul F F V a v) := by
  simp [hμ, hρ', hρR]

/-- Admissibility (`Function.Surjective (periodComparison B E)`) passes from `ρ` and the scalar
character `ρ_μ` (`ρ_μ g a = μ g * a`) to the twist `ρ'` (`ρ' g v = μ g • ρ g v`). -/
theorem periodComparison_surjective_of_characterTwist (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparison B E))
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (ρ'.periodComparison B E) :=
  periodComparison_surjective_of_bilinear B E (Algebra.lsmul F F V).toLinearMap
    (lsmul_characterTwist_equivariant hμ hρR hρ') (fun v ↦ ⟨(1 : R) ⊗ₜ[F] v, by simp⟩)
    hsurj_μ hsurj

/-- On `ρ' = μ • ρ`, if `periodLinearExt` on `ρ_μ` sends `1 ⊗ 1` to `1 ⊗ c`, then
`periodLinearExt` on `ρ'` equals `(Algebra.lsmul F F V c).baseChange B * periodLinearExt ρ`. -/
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
      (Algebra.lsmul F F V c).baseChange B *
        ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) := by
  have hcomp := LinearMap.liftBaseChange_comp_periodLinearExt (B := B) (E := E)
    (Algebra.lsmul F F V).toLinearMap (lsmul_characterTwist_equivariant hμ hρR hρ')
    hbij_μ hbij hbij' φ f_μ f f' hφE hf hmem_μ hmem hmem'
  have hpair (a : R) :
      ((LinearMap.baseChangeHom F B V V ∘ₗ (Algebra.lsmul F F V).toLinearMap).liftBaseChange B)
        ((1 : B) ⊗ₜ[F] a) = (Algebra.lsmul F F V a).baseChange B := by
    simp
  refine LinearMap.ext fun x ↦ ?_
  have hx := (LinearMap.congr_fun₂ hcomp ((1 : B) ⊗ₜ[F] (1 : R)) x).symm
  simpa [hc, hpair, LinearMap.baseChange_one, mul_apply_eq_comp] using hx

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
    (hmem_μ : ∀ x ∈ ρ_μ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f_μ x ∈ ρ_μ.periodInvariants B E)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hmem' : ∀ x ∈ ρ'.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f' x ∈ ρ'.periodInvariants B E) {c : R} {Q : R[X]}
    (hkill_μ : (X - C c).eval₂
      ((Module.End.baseChangeHom F B R).comp (Algebra.lsmul F F R)).toRingHom
      (ρ_μ.periodLinearExt B E hbij_μ (ρ_μ.periodInvariantsEnd B E φ f_μ hφE hmem_μ)) = 0)
    (hkill : (Q.comp (C c * X)).eval₂
      ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
      (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem)) = 0) :
    Q.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
      (ρ'.periodLinearExt B E hbij' (ρ'.periodInvariantsEnd B E φ f' hφE hmem')) = 0 := by
  have hβ_μ : ρ_μ.periodLinearExt B E hbij_μ (ρ_μ.periodInvariantsEnd B E φ f_μ hφE hmem_μ) =
      (Algebra.lsmul F F R c).baseChange B := by
    simpa [sub_eq_zero] using hkill_μ
  have hcomp := LinearMap.liftBaseChange_comp_periodLinearExt (B := B) (E := E)
    (Algebra.lsmul F F V).toLinearMap (lsmul_characterTwist_equivariant hμ hρR hρ')
    hbij_μ hbij hbij' φ f_μ f f' hφE hf hmem_μ hmem hmem'
  have hpair (a : R) :
      ((LinearMap.baseChangeHom F B V V ∘ₗ (Algebra.lsmul F F V).toLinearMap).liftBaseChange B)
        ((1 : B) ⊗ₜ[F] a) = (Algebra.lsmul F F V a).baseChange B := by
    simp
  have hstep (a : R) (x : B ⊗[F] V) :
      ρ'.periodLinearExt B E hbij' (ρ'.periodInvariantsEnd B E φ f' hφE hmem')
          ((Algebra.lsmul F F V a).baseChange B x) =
        (Algebra.lsmul F F V (c * a)).baseChange B
          (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) x) := by
    have hx := (LinearMap.congr_fun₂ hcomp ((1 : B) ⊗ₜ[F] a) x).symm
    simpa [hβ_μ, hpair] using hx
  have hpow (n : ℕ) :
      ρ'.periodLinearExt B E hbij' (ρ'.periodInvariantsEnd B E φ f' hφE hmem') ^ n =
        (Algebra.lsmul F F V (c ^ n)).baseChange B *
          ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) ^ n := by
    induction n with
    | zero => simp [LinearMap.baseChange_one]
    | succ n ih =>
      refine LinearMap.ext fun x ↦ ?_
      simp only [pow_succ', mul_apply_eq_comp, ih, hstep]
  have hcoeff (a : R) :
      ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom a =
        (Algebra.lsmul F F V a).baseChange B := by
    simp
  have heval (P : R[X]) :
      P.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
          (ρ'.periodLinearExt B E hbij' (ρ'.periodInvariantsEnd B E φ f' hφE hmem')) =
        (P.comp (C c * X)).eval₂
          ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
          (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem)) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [add_comp, eval₂_add, hp, hq]
    | monomial n a =>
      rw [monomial_comp_C_mul_X, eval₂_monomial, eval₂_monomial, hpow, ← hcoeff, ← mul_assoc,
        ← map_mul]
  rw [heval, hkill]

end CharacterTwist

end Representation
