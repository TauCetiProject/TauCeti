/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Uniqueness
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Functoriality of `A_max` and `B⁺_max`, and the period ring `B_max`

Let `S`, `S'` be perfect rings of characteristic `p`, with `ε : S` and `ε' : S'`, and write
`ξ = xi p ε`, `ξ' = xi p ε'`. A ring homomorphism `σ : W(S) →+* W(S')` with `σ(ξ) ∈ (p, ξ')`
carries `W(S)[ξ/p]` into `W(S')[ξ'/p]` inside `W(S)[1/p] → W(S')[1/p]`, since it sends `ξ / p` to
`a + b (ξ' / p)` when `σ(ξ) = a p + b ξ'`. Completing `p`-adically and then inverting `p` extends
`σ` to `A_max` and to `B⁺_max`. This covers the Witt vector Frobenius, for which
`φ(ξ) ∈ (p, ξ)` (`TauCeti.Perfectoid.frobenius_xi_mem_span`), and every `σ` with `ξ' ∣ σ(ξ)`, for
instance the Galois action on `A_inf` once it is available.

Finally `B_max` is `B⁺_max[1/μ]`, where `μ = [ε] - 1`.

## Main definitions and results

* `TauCeti.Perfectoid.AMaxPre.map`, `TauCeti.Perfectoid.AMax.map`,
  `TauCeti.Perfectoid.BMaxPlus.map`: the extensions of `σ` to `W(S)[ξ/p]`, `A_max` and `B⁺_max`,
  with their values on `W(S)` and on `ξ / p` (`AMax.map_algebraMap`,
  `AMax.natCast_mul_map_xiDivP`, `BMaxPlus.map_algebraMap_wittVector`).
* `TauCeti.Perfectoid.AMax.map_id`, `TauCeti.Perfectoid.AMax.map_comp` and the same for
  `AMaxPre` and `BMaxPlus`: functoriality.
* `TauCeti.Perfectoid.AMaxPre.frobenius_eq_map`, `TauCeti.Perfectoid.AMax.frobenius_eq_map`,
  `TauCeti.Perfectoid.BMaxPlus.frobenius_eq_map`: the Frobenius endomorphisms are the extensions of
  the Witt vector Frobenius, so `map_comp` applies to composites with them.
* `TauCeti.Perfectoid.BMax`, `TauCeti.Perfectoid.BMax.isUnit_algebraMap_mu`: Colmez's period ring
  `B_max = B⁺_max[1/μ]`, in which `μ` is a unit.

## Provenance

The ring `B_max = B⁺_max[1/μ]` and the extension of ring maps along `σ(ξ) ∈ (p, ξ')` follow
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.Bmax`), whose code was not
consulted.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
* X. Caruso, *An introduction to `p`-adic period rings*, arXiv:1908.08424 (2019).
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {S' : Type*} [CommRing S'] [CharP S' p] [PerfectRing S' p]
  {S'' : Type*} [CommRing S''] [CharP S'' p] [PerfectRing S'' p]
  {ε : S} {ε' : S'} {ε'' : S''}

namespace AMaxPre

variable {p} (σ : WittVector p S →+* WittVector p S')
  (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})

include hσ in
/-- The map `W(S)[1/p] → W(S')[1/p]` induced by `σ` carries `W(S)[ξ/p]` into `W(S')[ξ'/p]`
when `σ(ξ) ∈ (p, ξ')`. -/
theorem awayNatCastMap_mem {x : Localization.Away (p : WittVector p S)} (hx : x ∈ AMaxPre p ε) :
    Localization.awayNatCastMap p σ x ∈ AMaxPre p ε' := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hσ
  rw [AMaxPre, Ideal.affineBlowup_span_pair_eq_adjoin] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases Set.mem_singleton_iff.mp hy with rfl
    set f := algebraMap (WittVector p S') (Localization.Away (p : WittVector p S'))
    have h : Localization.awayNatCastMap p σ
          (xiDivP p ε : Localization.Away (p : WittVector p S)) =
        f a + f b * (xiDivP p ε' : Localization.Away (p : WittVector p S')) := by
      apply (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : WittVector p S')) (p : WittVector p S')).mul_left_cancel
      calc f (p : WittVector p S') * Localization.awayNatCastMap p σ
            (xiDivP p ε : Localization.Away (p : WittVector p S))
          = Localization.awayNatCastMap p σ
              (algebraMap (WittVector p S) (Localization.Away (p : WittVector p S)) p *
                (xiDivP p ε).val) := by simp [f]
        _ = f (σ (xi p ε)) := by
            rw [coe_xiDivP, TauCeti.Localization.algebraMap_mul_divBy,
              Localization.awayNatCastMap_algebraMap]
        _ = f (p : WittVector p S') *
              (f a + f b * (xiDivP p ε' : Localization.Away (p : WittVector p S'))) := by
            rw [← hab, map_add, map_mul, map_mul, coe_xiDivP,
              ← TauCeti.Localization.algebraMap_mul_divBy
                (S := Localization.Away (p : WittVector p S')) (xi p ε') (p : WittVector p S')]
            ring
    simpa only [Subalgebra.mem_toSubring, ← coe_xiDivP, h] using
      add_mem (algebraMap_mem (AMaxPre p ε') a)
        (mul_mem (algebraMap_mem (AMaxPre p ε') b) (xiDivP p ε').property)
  | algebraMap r =>
    simp [Localization.awayNatCastMap_algebraMap]
  | add _ _ _ _ ih₁ ih₂ =>
    simpa only [map_add] using add_mem ih₁ ih₂
  | mul _ _ _ _ ih₁ ih₂ =>
    simpa only [map_mul] using mul_mem ih₁ ih₂

/-- The extension of `σ : W(S) →+* W(S')` with `σ(ξ) ∈ (p, ξ')` to
`W(S)[ξ/p] →+* W(S')[ξ'/p]`, the restriction of `Localization.awayNatCastMap p σ`. -/
noncomputable def map : AMaxPre p ε →+* AMaxPre p ε' :=
  ((Localization.awayNatCastMap p σ).comp (AMaxPre p ε).val.toRingHom).codRestrict
    (AMaxPre p ε').toSubring fun x ↦ awayNatCastMap_mem σ hσ x.property

/-- Coercion of `AMaxPre.map` into `W(S')[1/p]`. -/
@[simp]
theorem coe_map (x : AMaxPre p ε) :
    ((map σ hσ x : AMaxPre p ε') : Localization.Away (p : WittVector p S')) =
      Localization.awayNatCastMap p σ x := by
  rfl

@[simp]
theorem map_algebraMap (a : WittVector p S) :
    map σ hσ (algebraMap (WittVector p S) (AMaxPre p ε) a) =
      algebraMap (WittVector p S') (AMaxPre p ε') (σ a) := by
  ext
  simp

/-- `p` times the image of `ξ / p` is `σ(ξ)`. -/
@[simp]
theorem natCast_mul_map_xiDivP :
    (p : AMaxPre p ε') * map σ hσ (xiDivP p ε) =
      algebraMap (WittVector p S') (AMaxPre p ε') (σ (xi p ε)) := by
  rw [← map_natCast (map σ hσ) p, ← map_mul, natCast_mul_xiDivP, map_algebraMap]

@[simp]
theorem map_id (h : RingHom.id (WittVector p S) (xi p ε) ∈
      Ideal.span {(p : WittVector p S), xi p ε}) :
    map (RingHom.id (WittVector p S)) h = RingHom.id (AMaxPre p ε) := by
  ext
  simp

theorem map_comp (τ : WittVector p S' →+* WittVector p S'')
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''})
    (hτσ : τ.comp σ (xi p ε) ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    map (τ.comp σ) hτσ = (map τ hτ).comp (map σ hσ) := by
  ext
  simp [Localization.awayNatCastMap_comp]

variable (p) in
/-- `AMaxPre.frobenius` is the extension of the Witt vector Frobenius. -/
theorem frobenius_eq_map (ε : S) :
    frobenius p ε = map WittVector.frobenius (frobenius_xi_mem_span p ε) := by
  ext x
  rw [coe_frobenius, coe_map]

end AMaxPre

namespace AMax

variable {p} (σ : WittVector p S →+* WittVector p S')
  (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})

/-- The extension of `σ : W(S) →+* W(S')` with `σ(ξ) ∈ (p, ξ')` to `A_max →+* A'_max`, induced by
`AMaxPre.map` on `p`-adic completions. -/
noncomputable def map : AMax p ε →+* AMax p ε' :=
  AdicCompletion.liftOfComplete (J := Ideal.span {(p : AMax p ε')})
    ((algebraMap (AMaxPre p ε') (AMax p ε')).comp (AMaxPre.map σ hσ))
    (by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, map_natCast]
      exact Ideal.subset_span rfl)

/-- `AMax.map` extends `AMaxPre.map`. -/
@[simp]
theorem map_algebraMap_pre (x : AMaxPre p ε) :
    map σ hσ (algebraMap (AMaxPre p ε) (AMax p ε) x) =
      algebraMap (AMaxPre p ε') (AMax p ε') (AMaxPre.map σ hσ x) :=
  AdicCompletion.liftOfComplete_algebraMap _ _ x

@[simp]
theorem map_algebraMap (a : WittVector p S) :
    map σ hσ (algebraMap (WittVector p S) (AMax p ε) a) =
      algebraMap (WittVector p S') (AMax p ε') (σ a) := by
  simp [IsScalarTower.algebraMap_apply (WittVector p S) (AMaxPre p ε) (AMax p ε),
    IsScalarTower.algebraMap_apply (WittVector p S') (AMaxPre p ε') (AMax p ε')]

/-- `p` times the image of `ξ / p` is `σ(ξ)`. -/
@[simp]
theorem natCast_mul_map_xiDivP :
    (p : AMax p ε') * map σ hσ (xiDivP p ε) =
      algebraMap (WittVector p S') (AMax p ε') (σ (xi p ε)) := by
  rw [← map_natCast (map σ hσ) p, ← map_mul, natCast_mul_xiDivP, map_algebraMap]

@[simp]
theorem map_id (h : RingHom.id (WittVector p S) (xi p ε) ∈
      Ideal.span {(p : WittVector p S), xi p ε}) :
    map (RingHom.id (WittVector p S)) h = RingHom.id (AMax p ε) :=
  ringHom_ext_of_isSMulRegular p ε (isSMulRegular_natCast p ε) fun a ↦ by simp

theorem map_comp (τ : WittVector p S' →+* WittVector p S'')
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''})
    (hτσ : τ.comp σ (xi p ε) ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    map (τ.comp σ) hτσ = (map τ hτ).comp (map σ hσ) :=
  ringHom_ext_of_isSMulRegular p ε (isSMulRegular_natCast p ε'') fun a ↦ by simp

variable (p) in
/-- `AMax.frobenius` is the extension of the Witt vector Frobenius. -/
theorem frobenius_eq_map (ε : S) :
    frobenius p ε = map WittVector.frobenius (frobenius_xi_mem_span p ε) :=
  ringHom_ext_of_isSMulRegular p ε (isSMulRegular_natCast p ε) fun a ↦ by
    simp [WittVector.frobeniusEquiv_apply]

end AMax

namespace BMaxPlus

variable {p} (σ : WittVector p S →+* WittVector p S')
  (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})

/-- The extension of `σ : W(S) →+* W(S')` with `σ(ξ) ∈ (p, ξ')` to `B⁺_max →+* B'⁺_max`, the
localization of `AMax.map` away from `p`. -/
noncomputable def map : BMaxPlus p ε →+* BMaxPlus p ε' :=
  Localization.awayNatCastMap p (AMax.map σ hσ)

/-- Defining equation of `BMaxPlus.map` via `Localization.awayNatCastMap`. -/
theorem map_def : map σ hσ = Localization.awayNatCastMap p (AMax.map σ hσ) := by
  rfl

@[simp]
theorem map_algebraMap (x : AMax p ε) :
    map σ hσ (algebraMap (AMax p ε) (BMaxPlus p ε) x) =
      algebraMap (AMax p ε') (BMaxPlus p ε') (AMax.map σ hσ x) :=
  Localization.awayNatCastMap_algebraMap p (AMax.map σ hσ) x

@[simp]
theorem map_algebraMap_wittVector (a : WittVector p S) :
    map σ hσ (algebraMap (WittVector p S) (BMaxPlus p ε) a) =
      algebraMap (WittVector p S') (BMaxPlus p ε') (σ a) := by
  simp [IsScalarTower.algebraMap_apply (WittVector p S) (AMax p ε) (BMaxPlus p ε),
    IsScalarTower.algebraMap_apply (WittVector p S') (AMax p ε') (BMaxPlus p ε')]

/-- `BMaxPlus.map` fixes `1 / p`. -/
@[simp]
theorem map_invSelf :
    map σ hσ (IsLocalization.Away.invSelf (S := BMaxPlus p ε) (p : AMax p ε)) =
      IsLocalization.Away.invSelf (p : AMax p ε') :=
  Localization.awayNatCastMap_invSelf p (AMax.map σ hσ)

@[simp]
theorem map_id (h : RingHom.id (WittVector p S) (xi p ε) ∈
      Ideal.span {(p : WittVector p S), xi p ε}) :
    map (RingHom.id (WittVector p S)) h = RingHom.id (BMaxPlus p ε) := by
  rw [map_def, AMax.map_id, Localization.awayNatCastMap_id]

theorem map_comp (τ : WittVector p S' →+* WittVector p S'')
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''})
    (hτσ : τ.comp σ (xi p ε) ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    map (τ.comp σ) hτσ = (map τ hτ).comp (map σ hσ) := by
  rw [map_def, map_def, map_def, AMax.map_comp σ hσ τ hτ hτσ, Localization.awayNatCastMap_comp]

variable (p) in
/-- `BMaxPlus.frobenius` is the extension of the Witt vector Frobenius. -/
theorem frobenius_eq_map (ε : S) :
    frobenius p ε = map WittVector.frobenius (frobenius_xi_mem_span p ε) := by
  rw [frobenius_def, map_def, AMax.frobenius_eq_map]

end BMaxPlus

/-- Colmez's period ring `B_max = B⁺_max[1/μ]`, where `μ = [ε] - 1`. -/
noncomputable abbrev BMax (ε : S) :=
  Localization.Away (algebraMap (WittVector p S) (BMaxPlus p ε) (mu p ε))

/-- The period `μ = [ε] - 1` is a unit of `B_max`. -/
theorem BMax.isUnit_algebraMap_mu (ε : S) :
    IsUnit (algebraMap (WittVector p S) (BMax p ε) (mu p ε)) := by
  simpa only [← IsScalarTower.algebraMap_apply] using IsLocalization.Away.algebraMap_isUnit
    (S := BMax p ε) (algebraMap (WittVector p S) (BMaxPlus p ε) (mu p ε))

end TauCeti.Perfectoid
