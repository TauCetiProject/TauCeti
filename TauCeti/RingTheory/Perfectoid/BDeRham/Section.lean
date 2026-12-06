/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Filtration
public import TauCeti.RingTheory.Perfectoid.BDeRham.Thickening

/-!
# Fraction-field property, functoriality, and étale sections of `B_dR⁺`

For a `p`-adically complete commutative ring `R` in which `p` is not a unit, we establish three
structural properties of Mathlib's native de Rham period rings `BDeRhamPlus R p` and `BDeRham R p`:

1. `bDeRham_isFractionRing`: for a `p`-adically complete valuation subring `R` of an algebraically
   closed characteristic-zero field `C`, `BDeRham R p` is a fraction field of `BDeRhamPlus R p`.
2. `bDeRhamPlusMap`: functoriality of `BDeRhamPlus` in `f : R →+* S`, compatible with composition,
   `toBDeRhamPlus`, and `fontaineThetaBDeRhamPlus`.
3. `existsUnique_lift_bDeRhamPlus`, `bDeRhamPlusMap_apply_eq_of_formallyUnramified`, and
   `algebraMap_mem_bDeRhamFil_zero_and_not_mem_one`: unique natural (hence Galois-equivariant)
   sections of `θ` from formally étale algebras into `BDeRhamPlus R p`, landing in `Fil⁰ \ Fil¹`.

## Provenance

Adapted from `New.Period.BdR`, `New.Period.actBdRPlus`, `New.Period.thetaBdR_algebraMap_padicAlgCl`,
and `New.Period.BdR.smul_algebraMap_padicAlgCl` in
`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache
2.0, Copyright 2026 Anthropic, PBC), generalized to Mathlib's native `BDeRhamPlus` and `BDeRham`.
-/

public section

open Ideal WittVector
open scoped nonZeroDivisors

namespace TauCeti

section FractionField

/-- If `BDeRhamPlus R p` is a domain and `BDeRham R p` is a field, then `BDeRham R p` is a
fraction field of `BDeRhamPlus R p`. -/
theorem bDeRham_isFractionRing_of_isField (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
    [IsDomain (BDeRhamPlus R p)] (hF : IsField (BDeRham R p)) :
    IsFractionRing (BDeRhamPlus R p) (BDeRham R p) := by
  let M : Submonoid (BDeRhamPlus R p) :=
    Submonoid.closure (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
      {a | RingHom.ker (fontaineThetaInvertP R p) = span {a}})
  have : Nontrivial (BDeRham R p) := ⟨hF.exists_pair_ne⟩
  have hM : M ≤ (BDeRhamPlus R p)⁰ := fun m hm ↦ mem_nonZeroDivisors_iff_ne_zero.mpr fun hm0 ↦ by
    have hu := IsLocalization.map_units (M := M) (BDeRham R p) ⟨m, hm⟩
    simp only [hm0, map_zero, isUnit_zero_iff] at hu
    exact zero_ne_one hu
  have hinj := IsLocalization.injective (M := M) (BDeRham R p) hM
  refine ⟨fun a ↦ ?_, fun z ↦ ?_, fun hx ↦ ⟨1, by simp [hinj hx]⟩⟩
  · exact isUnit_iff_exists_inv.mpr <| hF.mul_inv_cancel fun h0 ↦
      nonZeroDivisors.ne_zero a.property (hinj (h0.trans (map_zero _).symm))
  · obtain ⟨⟨r, m⟩, hm⟩ := IsLocalization.surj M z
    exact ⟨⟨r, ⟨m, hM m.property⟩⟩, hm⟩

/-- For a `p`-adically complete valuation subring `R` of an algebraically closed
characteristic-zero field `C`, Mathlib's `BDeRham R p` is a fraction field of `BDeRhamPlus R p`. -/
theorem bDeRham_isFractionRing (p : ℕ) [Fact p.Prime] (C : Type*) [Field C] [CharZero C]
    [IsAlgClosed C] (R : ValuationSubring C) [Fact ¬IsUnit (p : R)]
    [IsAdicComplete (span {(p : R)}) R] :
    IsFractionRing (BDeRhamPlus R p) (BDeRham R p) := by
  obtain ⟨hD, -⟩ := bDeRhamPlus_isDiscreteValuationRing p C R
  exact bDeRham_isFractionRing_of_isField R p (bDeRham_isField p C R)

end FractionField

section Functoriality

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

/-- Reducing `AdicCompletion.evalₐ` from level `n` to level `m ≤ n` along `Ideal.Quotient.factorPow`
recovers `AdicCompletion.evalₐ` at level `m`. -/
@[simp]
theorem factorPow_evalₐ_bDeRhamPlus {m n : ℕ} (hle : m ≤ n) (x : BDeRhamPlus R p) :
    Ideal.Quotient.factorPow (RingHom.ker (fontaineThetaInvertP R p)) hle
      (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x) =
      AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) m x := by
  unfold BDeRhamPlus at x
  rw [← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _)),
    ← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _))]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [AdicCompletion.eval_apply, AdicCompletion.eval_apply, ← x.property hle, ← hy]; rfl

/-- Projecting an element of `BDeRhamPlus R p` to the `n`-th Fontaine thickening (`n ≠ 0`) and then
to `R[1/p]` recovers `fontaineThetaBDeRhamPlus R p`. -/
@[simp]
theorem fontaineThickeningProj_evalₐ (n : ℕ) (hn : n ≠ 0) (x : BDeRhamPlus R p) :
    fontaineThickeningProj R p n hn
      (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x) =
      fontaineThetaBDeRhamPlus R p x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x)
  rw [← hy, fontaineThickeningProj_mk]
  let x' : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
    (Localization.Away (p : WittVector p (PreTilt R p))) := x
  let oy : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
    (Localization.Away (p : WittVector p (PreTilt R p))) :=
    AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ y
  let oyB : BDeRhamPlus R p := oy
  have hker : x - oyB ∈ RingHom.ker (fontaineThetaBDeRhamPlus R p) := by
    rw [ker_fontaineThetaBDeRhamPlus]
    have h1 : AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) 1 (x' - oy) = 0 := by
      rw [map_sub, ← factorPow_evalₐ_bDeRhamPlus p (Nat.one_le_iff_ne_zero.mpr hn) x, ← hy,
        AdicCompletion.evalₐ_of]; simp [Ideal.Quotient.factorPow]
    exact (AdicCompletion.factorₐ_evalₐ_one _ (x' - oy)).symm.trans (by rw [h1, map_zero])
  rw [RingHom.mem_ker, map_sub, fontaineThetaBDeRhamPlus_of, sub_eq_zero] at hker
  exact hker.symm

/-- `fontaineThickeningMap` commutes with `Ideal.Quotient.factorPow`. -/
theorem factorPow_comp_fontaineThickeningMap (f : R →+* S) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (RingHom.ker (fontaineThetaInvertP S p)) hle).comp
        (fontaineThickeningMap p n f) =
      (fontaineThickeningMap p m f).comp
        (Ideal.Quotient.factorPow (RingHom.ker (fontaineThetaInvertP R p)) hle) :=
  Ideal.Quotient.ringHom_ext (by ext y; simp [Ideal.Quotient.factorPow])

/-- The functorial ring homomorphism `BDeRhamPlus R p →+* BDeRhamPlus S p` induced by
`f : R →+* S`. -/
noncomputable def bDeRhamPlusMap (f : R →+* S) : BDeRhamPlus R p →+* BDeRhamPlus S p :=
  AdicCompletion.liftRingHom (RingHom.ker (fontaineThetaInvertP S p))
    (fun n ↦ (fontaineThickeningMap p n f).comp
      (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n).toRingHom)
    fun hle ↦ RingHom.ext fun x ↦
      (RingHom.congr_fun (factorPow_comp_fontaineThickeningMap p f hle) _).trans
        (congrArg _ (factorPow_evalₐ_bDeRhamPlus p hle x))

@[simp]
theorem evalₐ_bDeRhamPlusMap (f : R →+* S) (n : ℕ) (x : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP S p)) n (bDeRhamPlusMap p f x) =
      fontaineThickeningMap p n f
        (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x) :=
  AdicCompletion.evalₐ_liftRingHom (RingHom.ker (fontaineThetaInvertP S p))
    (fun k ↦ (fontaineThickeningMap p k f).comp
      (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) k).toRingHom)
    (fun hle ↦ RingHom.ext fun u ↦
      (RingHom.congr_fun (factorPow_comp_fontaineThickeningMap p f hle) _).trans
        (congrArg _ (factorPow_evalₐ_bDeRhamPlus p hle u))) n x

@[simp]
theorem bDeRhamPlusMap_toBDeRhamPlus (f : R →+* S) (w : WittVector p (PreTilt R p)) :
    bDeRhamPlusMap p f (toBDeRhamPlus R p w) =
      toBDeRhamPlus S p (WittVector.map (PreTilt.map p f) w) :=
  AdicCompletion.ext_evalₐ fun n ↦ by
    rw [evalₐ_bDeRhamPlusMap, toBDeRhamPlus_eq_of, toBDeRhamPlus_eq_of, AdicCompletion.evalₐ_of,
      AdicCompletion.evalₐ_of, fontaineThickeningMap_mk, Localization.awayNatCastMap_algebraMap]

@[simp]
theorem bDeRhamPlusMap_id :
    bDeRhamPlusMap p (RingHom.id R) = RingHom.id (BDeRhamPlus R p) :=
  RingHom.ext fun _ ↦ AdicCompletion.ext_evalₐ fun _ ↦ by simp

/-- `bDeRhamPlusMap` respects composition of ring homomorphisms. -/
theorem bDeRhamPlusMap_comp {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)]
    [IsAdicComplete (span {(p : T)}) T] (g : S →+* T) (f : R →+* S) :
    bDeRhamPlusMap p (g.comp f) = (bDeRhamPlusMap p g).comp (bDeRhamPlusMap p f) :=
  RingHom.ext fun _ ↦ AdicCompletion.ext_evalₐ fun _ ↦ by simp [fontaineThickeningMap_comp]

/-- `fontaineThetaBDeRhamPlus` is natural with respect to `bDeRhamPlusMap`. -/
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusMap (f : R →+* S) (x : BDeRhamPlus R p) :
    fontaineThetaBDeRhamPlus S p (bDeRhamPlusMap p f x) =
      Localization.awayNatCastMap p f (fontaineThetaBDeRhamPlus R p x) := by
  rw [← fontaineThickeningProj_evalₐ p 1 one_ne_zero, evalₐ_bDeRhamPlusMap, ← RingHom.comp_apply,
    fontaineThickeningProj_comp_fontaineThickeningMap, RingHom.comp_apply,
    fontaineThickeningProj_evalₐ]

end Functoriality

section Lifting

variable {A K R : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing R] (p : ℕ)
  [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Algebra A (Localization.Away (p : WittVector p (PreTilt R p)))]
  [Algebra A (BDeRhamPlus R p)]
  [IsScalarTower A (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)]

/-- The `n`-th evaluation projection `BDeRhamPlus R p →ₐ[A] fontaineThickening R p n`. -/
noncomputable def bDeRhamPlusEvalₐ (A : Type*) [CommRing A]
    [Algebra A (Localization.Away (p : WittVector p (PreTilt R p)))] [Algebra A (BDeRhamPlus R p)]
    [IsScalarTower A (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)]
    (n : ℕ) : BDeRhamPlus R p →ₐ[A] fontaineThickening R p n :=
  { (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n).toRingHom with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A (Localization.Away (p : WittVector p (PreTilt R p)))
          (BDeRhamPlus R p), IsScalarTower.algebraMap_apply A
          (Localization.Away (p : WittVector p (PreTilt R p))) (fontaineThickening R p n)]
      exact (AdicCompletion.evalₐ _ n).commutes _ }

@[simp]
theorem bDeRhamPlusEvalₐ_apply (n : ℕ) (x : BDeRhamPlus R p) :
    bDeRhamPlusEvalₐ p A n x =
      AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x :=
  (rfl)

/-- Functoriality (and Galois equivariance) of lifts from a formally unramified `A`-algebra `K`
into `BDeRhamPlus`. -/
theorem bDeRhamPlusMap_apply_eq_of_formallyUnramified {S : Type*} [CommRing S]
    [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S] [Algebra.FormallyUnramified A K]
    [Algebra A (Localization.Away (p : WittVector p (PreTilt S p)))] [Algebra A (BDeRhamPlus S p)]
    [IsScalarTower A (Localization.Away (p : WittVector p (PreTilt S p))) (BDeRhamPlus S p)]
    (f : R →+* S)
    (hfA : ∀ a : A, Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f))
      (algebraMap A (Localization.Away (p : WittVector p (PreTilt R p))) a) =
        algebraMap A (Localization.Away (p : WittVector p (PreTilt S p))) a)
    (ρR : K →ₐ[A] BDeRhamPlus R p) (ρS : K →ₐ[A] BDeRhamPlus S p)
    (hproj : ∀ z : K, Localization.awayNatCastMap p f (fontaineThetaBDeRhamPlus R p (ρR z)) =
      fontaineThetaBDeRhamPlus S p (ρS z)) (z : K) :
    bDeRhamPlusMap p f (ρR z) = ρS z := by
  apply AdicCompletion.ext_evalₐ; intro n; rw [evalₐ_bDeRhamPlusMap]
  cases n with
  | zero =>
    have : Subsingleton (fontaineThickening S p 0) := by simp [fontaineThickening]
    exact Subsingleton.elim _ _
  | succ n =>
    exact fontaineThickeningMap_apply_eq_of_formallyUnramified p (n + 1) (Nat.succ_ne_zero n) f
      (fun a ↦ by
        rw [IsScalarTower.algebraMap_apply A (Localization.Away (p : WittVector p (PreTilt R p)))
            (fontaineThickening R p (n + 1)), IsScalarTower.algebraMap_apply A
            (Localization.Away (p : WittVector p (PreTilt S p))) (fontaineThickening S p (n + 1)),
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, fontaineThickeningMap_mk,
          hfA])
      ((bDeRhamPlusEvalₐ p A (n + 1)).comp ρR) ((bDeRhamPlusEvalₐ p A (n + 1)).comp ρS)
      (fun w ↦ by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, bDeRhamPlusEvalₐ_apply, bDeRhamPlusEvalₐ_apply,
          fontaineThickeningProj_evalₐ, fontaineThickeningProj_evalₐ]
        exact hproj w) z

/-- When `θ[1/p]` is surjective and compatible with `A`, every `A`-algebra map from a formally
étale `A`-algebra `K` into `R[1/p]` lifts uniquely along `fontaineThetaBDeRhamPlus R p`. -/
theorem existsUnique_lift_bDeRhamPlus [Algebra.FormallyEtale A K]
    [Algebra A (Localization.Away (p : R))]
    (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThetaInvertP R p (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) :
    ∃! ρ : K →ₐ[A] BDeRhamPlus R p, ∀ z : K, fontaineThetaBDeRhamPlus R p (ρ z) = s z := by
  have hsub0 : Subsingleton (fontaineThickening R p 0) := by simp [fontaineThickening]
  let huniq (n : ℕ) (hn : n ≠ 0) := existsUnique_lift_fontaineThickening p n hn hsurj (fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A (Localization.Away (p : WittVector p (PreTilt R p)))
      (fontaineThickening R p n), Ideal.Quotient.algebraMap_eq, fontaineThickeningProj_mk, hcomp]) s
  let liftN : (n : ℕ) → K →ₐ[A] fontaineThickening R p n
    | 0 =>
      { toFun := 0, map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ ↦ Subsingleton.elim _ _,
        map_zero' := rfl, map_add' := fun _ _ ↦ Subsingleton.elim _ _,
        commutes' := fun _ ↦ Subsingleton.elim _ _ }
    | n + 1 => (huniq (n + 1) (Nat.succ_ne_zero n)).choose
  have hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (RingHom.ker (fontaineThetaInvertP R p)) hle).comp
        (liftN n).toRingHom = (liftN m).toRingHom := fun {m n} hle ↦ by
    cases m with
    | zero => exact RingHom.ext fun _ ↦ Subsingleton.elim _ _
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        exact congrArg AlgHom.toRingHom ((huniq (m + 1) (Nat.succ_ne_zero m)).choose_spec.right
          ((Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hle)).comp (liftN (n + 1))) fun z ↦ by
            obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (liftN (n + 1) z)
            have hproj := (huniq (n + 1) (Nat.succ_ne_zero n)).choose_spec.left z
            rw [← hy, fontaineThickeningProj_mk] at hproj
            simpa only [AlgHom.comp_apply, ← hy, Ideal.Quotient.factorₐ_apply,
              Ideal.Quotient.factor_mk, fontaineThickeningProj_mk] using hproj)
  let ρHom : K →+* BDeRhamPlus R p :=
    AdicCompletion.liftRingHom _ (fun n ↦ (liftN n).toRingHom) hcompat
  have hρev (n : ℕ) (z : K) : AdicCompletion.evalₐ _ n (ρHom z) = liftN n z :=
    AdicCompletion.evalₐ_liftRingHom _ _ hcompat n z
  let ρ : K →ₐ[A] BDeRhamPlus R p :=
    { ρHom with
      commutes' := fun a ↦ AdicCompletion.ext_evalₐ fun n ↦ by
        rw [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_ofClass, hρev, AlgHom.commutes, ← bDeRhamPlusEvalₐ_apply p (A := A)]
        exact ((bDeRhamPlusEvalₐ p A n).commutes a).symm }
  have hρ : ∀ z : K, fontaineThetaBDeRhamPlus R p (ρ z) = s z := fun z ↦ by
    rw [← fontaineThickeningProj_evalₐ p 1 one_ne_zero]
    exact (congrArg _ (hρev 1 z)).trans ((huniq 1 one_ne_zero).choose_spec.left z)
  exact ⟨ρ, hρ, fun ρ' hρ' ↦ AlgHom.ext fun z ↦ by
    simpa using bDeRhamPlusMap_apply_eq_of_formallyUnramified p (RingHom.id R)
      (fun _ ↦ by simp) ρ' ρ (fun w ↦ by simp [hρ' w, hρ w]) z⟩

/-- An element of `BDeRhamPlus R p` whose image under `fontaineThetaBDeRhamPlus R p` is nonzero
maps into `Fil⁰ \ Fil¹` in `BDeRham R p`. -/
theorem algebraMap_mem_bDeRhamFil_zero_and_not_mem_one {t : BDeRhamPlus R p}
    (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))
    (htker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t})
    (hinj : Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p)))
    {y : BDeRhamPlus R p} (hy : fontaineThetaBDeRhamPlus R p y ≠ 0) :
    algebraMap (BDeRhamPlus R p) (BDeRham R p) y ∈ bDeRhamFil ht 0 ∧
      algebraMap (BDeRhamPlus R p) (BDeRham R p) y ∉ bDeRhamFil ht 1 :=
  ⟨(bDeRhamFil_zero ht).symm ▸ ⟨y, rfl⟩,
    mt (algebraMap_mem_bDeRhamFil_one_iff_fontaineThetaBDeRhamPlus_eq_zero ht htker hinj y).mp hy⟩

end Lifting

end TauCeti
