/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Isocrystal
public import TauCeti.Algebra.Group.Action.TwistedConj
import TauCeti.RingTheory.OrderOfVanishing

/-!
# General linear isocrystals and twisted conjugacy over `WittVector` fraction fields

For a prime `p` and a perfect integral domain `k` of characteristic `p`, let `K(p, k)` be the
fraction field of the ring of `p`-typical Witt vectors `WittVector p k`, equipped with the
arithmetic Witt Frobenius automorphism `φ(p, k) = WittVector.FractionRing.frobenius p k`.

Applying `φ(p, k)` coordinatewise gives a `φ(p, k)`-semilinear equivalence
`TauCeti.wittCoefficientFrobenius p k n` on `Fin n → K(p, k)`. Composing it with the linear
automorphism attached to `b : Matrix.GeneralLinearGroup (Fin n) K(p, k)` yields the concrete
isocrystal structure `TauCeti.wittGLIsocrystal p k b`. Every `n`-dimensional isocrystal over
`K(p, k)` is isomorphic to `TauCeti.wittGLIsocrystal p k b` for some `b`, and two matrices define
isomorphic isocrystals precisely when they are `φ(p, k)`-conjugate (`c = g * b * (map φ g)⁻¹`,
`TauCeti.wittGLSigmaSetoid` and `TauCeti.wittGL_isocrystal_classes`).

For `GL₁`, when `k` is a perfect field of characteristic `p`, the discrete valuation on `K(p, k)`
along `WittVector p k` is `φ(p, k)`-invariant (`TauCeti.wittUnitValuation_frobenius`) and descends
to `TauCeti.wittGmValuation`, sending `[p^m]` to `m` and `[1]` to `0`. When `k` is algebraically
closed, `WittVector.exists_frobenius_solution_fractionRing` upgrades this descent to a bijection
between the `φ(p, k)`-conjugacy classes of `K(p, k)ˣ` and `ℤ`
(`TauCeti.wittGmTwistedConjClassesEquivInt`).

## Main definitions

* `TauCeti.wittCoefficientFrobenius`: coordinatewise arithmetic Witt Frobenius on `Fin n → K(p, k)`.
* `TauCeti.wittGLIsocrystal`: the native `WittVector.Isocrystal` on `Fin n → K(p, k)` with
  Frobenius `x ↦ b *ᵥ φ(x)`.
* `TauCeti.wittGLSigmaSetoid`: the `σ`-conjugacy setoid `c = g * b * (map φ g)⁻¹` on
  `Matrix.GeneralLinearGroup (Fin n) K(p, k)`.
* `TauCeti.quotientWittGLSigmaSetoidEquiv`: identification of `Quotient (wittGLSigmaSetoid p k n)`
  with `(Matrix.GeneralLinearGroup.map φ(p, k)).TwistedConjClasses`.
* `TauCeti.wittPrimeUnit`: `p` as a unit of `K(p, k)`.
* `TauCeti.wittUnitValuation`, `TauCeti.wittGmValuation`: the `p`-adic valuation on `K(p, k)ˣ` and
  its descent to `(Units.map φ(p, k)).TwistedConjClasses`.
* `TauCeti.wittGmTwistedConjClassesEquivInt`: for algebraically closed `k`, the bijection
  `(Units.map φ(p, k)).TwistedConjClasses ≃ ℤ`.

## Main results

* `TauCeti.isocrystalEquiv_wittGLIsocrystal_iff`:
  `wittGLIsocrystal p k b ≃ᶠⁱ wittGLIsocrystal p k c` if and only if `b` and `c` are
  `φ(p, k)`-conjugate.
* `TauCeti.wittGL_isocrystal_classes`: every `n`-dimensional isocrystal over `K(p, k)` determines
  a unique `σ`-conjugacy class in `Matrix.GeneralLinearGroup (Fin n) K(p, k)`.
-/

public section
noncomputable section

open Module MonoidHom WittVector
open scoped Isocrystal WithZero

namespace TauCeti

section Perfect

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- Arithmetic Witt Frobenius applied to every coordinate of the standard vector space
`Fin n → K(p, k)`. -/
def wittCoefficientFrobenius (n : ℕ) :
    (Fin n → K(p, k)) ≃ᶠˡ[p, k] (Fin n → K(p, k)) where
  toFun x i := FractionRing.frobenius p k (x i)
  invFun x i := (FractionRing.frobenius p k).symm (x i)
  left_inv x := funext fun i ↦ (FractionRing.frobenius p k).symm_apply_apply (x i)
  right_inv x := funext fun i ↦ (FractionRing.frobenius p k).apply_symm_apply (x i)
  map_add' x y := funext fun i ↦ map_add (FractionRing.frobenius p k) (x i) (y i)
  map_smul' a x := funext fun i ↦ map_mul (FractionRing.frobenius p k) a (x i)

@[simp]
theorem wittCoefficientFrobenius_apply (n : ℕ) (x : Fin n → K(p, k)) (i : Fin n) :
    wittCoefficientFrobenius p k n x i = FractionRing.frobenius p k (x i) :=
  (rfl)

@[simp]
theorem wittCoefficientFrobenius_symm_apply (n : ℕ) (x : Fin n → K(p, k)) (i : Fin n) :
    (wittCoefficientFrobenius p k n).symm x i = (FractionRing.frobenius p k).symm (x i) :=
  (rfl)

/-- Coordinatewise Frobenius intertwines `Matrix.GeneralLinearGroup.toLin g` with
`Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map φ(p, k) g)`. -/
theorem wittCoefficientFrobenius_toLin {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K(p, k)) (x : Fin n → K(p, k)) :
    wittCoefficientFrobenius p k n ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv x) =
      (Matrix.GeneralLinearGroup.toLin
        (Matrix.GeneralLinearGroup.map φ(p, k) g)).toLinearEquiv
        (wittCoefficientFrobenius p k n x) := by
  ext i
  simp [Matrix.mulVec, dotProduct]
  rfl

/-- The native isocrystal structure on `Fin n → K(p, k)` with Frobenius `b ∘ σ`, applying
coordinatewise Frobenius first. -/
abbrev wittGLIsocrystal {n : ℕ}
    (b : Matrix.GeneralLinearGroup (Fin n) K(p, k)) :
    Isocrystal p k (Fin n → K(p, k)) where
  frob := (wittCoefficientFrobenius p k n).trans
    (Matrix.GeneralLinearGroup.toLin b).toLinearEquiv

@[simp]
theorem wittGLIsocrystal_frobenius_apply {n : ℕ}
    (b : Matrix.GeneralLinearGroup (Fin n) K(p, k)) (x : Fin n → K(p, k)) :
    @Isocrystal.frobenius p _ k _ _ _ (Fin n → K(p, k)) _ (wittGLIsocrystal p k b) x =
      (Matrix.GeneralLinearGroup.toLin b).toLinearEquiv (wittCoefficientFrobenius p k n x) :=
  (rfl)

/-- Arithmetic `σ`-conjugacy: `c = g * b * (map φ(p, k) g)⁻¹` on the native general linear
group `Matrix.GeneralLinearGroup (Fin n) K(p, k)`. -/
def wittGLSigmaSetoid (n : ℕ) : Setoid (Matrix.GeneralLinearGroup (Fin n) K(p, k)) where
  r b c := ∃ g, c = g * b * (Matrix.GeneralLinearGroup.map (FractionRing.frobenius p k) g)⁻¹
  iseqv := {
    refl := fun b ↦ ⟨1, by simp⟩
    symm := by
      rintro b c ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      simp [mul_assoc]
    trans := by
      rintro b c d ⟨g, rfl⟩ ⟨h, rfl⟩
      refine ⟨h * g, ?_⟩
      simp [mul_assoc]
  }

theorem wittGLSigmaSetoid_iff {n : ℕ}
    (b c : Matrix.GeneralLinearGroup (Fin n) K(p, k)) :
    (wittGLSigmaSetoid p k n).r b c ↔
      ∃ g, c = g * b * (Matrix.GeneralLinearGroup.map (FractionRing.frobenius p k) g)⁻¹ :=
  Iff.rfl

/-- `Quotient (wittGLSigmaSetoid p k n)` is equivalent to the twisted conjugacy classes of
`Matrix.GeneralLinearGroup.map φ(p, k)`. -/
def quotientWittGLSigmaSetoidEquiv (n : ℕ) :
    Quotient (wittGLSigmaSetoid p k n) ≃
      (Matrix.GeneralLinearGroup.map (n := Fin n)
        (FractionRing.frobenius p k : K(p, k) →+* K(p, k))).TwistedConjClasses where
  toFun := Quotient.lift
    (TwistedConjClasses.mk
      (Matrix.GeneralLinearGroup.map (n := Fin n)
        (FractionRing.frobenius p k : K(p, k) →+* K(p, k))))
    fun _ _ ⟨g, h⟩ ↦ (TwistedConjClasses.mk_eq_mk_iff _).2 ⟨g, h.symm⟩
  invFun := TwistedConjClasses.lift
    (Matrix.GeneralLinearGroup.map (n := Fin n)
      (FractionRing.frobenius p k : K(p, k) →+* K(p, k)))
    (Quotient.mk (wittGLSigmaSetoid p k n))
    fun g b ↦ Eq.symm (Quotient.sound (s := wittGLSigmaSetoid p k n) ⟨g, rfl⟩)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ b => exact TwistedConjClasses.lift_mk _ _ _ b
  right_inv q := by
    induction q with
    | h b =>
      rw [TwistedConjClasses.lift_mk]
      rfl

@[simp]
theorem quotientWittGLSigmaSetoidEquiv_mk (n : ℕ)
    (b : Matrix.GeneralLinearGroup (Fin n) K(p, k)) :
    quotientWittGLSigmaSetoidEquiv p k n (Quotient.mk (wittGLSigmaSetoid p k n) b) =
      TwistedConjClasses.mk _ b :=
  (rfl)

@[simp]
theorem quotientWittGLSigmaSetoidEquiv_symm_mk (n : ℕ)
    (b : Matrix.GeneralLinearGroup (Fin n) K(p, k)) :
    (quotientWittGLSigmaSetoidEquiv p k n).symm (TwistedConjClasses.mk _ b) =
      Quotient.mk (wittGLSigmaSetoid p k n) b :=
  TwistedConjClasses.lift_mk _ _ _ b

/-- Two matrices define isomorphic `wittGLIsocrystal`s precisely when they lie in the same
`σ`-conjugacy class. -/
theorem isocrystalEquiv_wittGLIsocrystal_iff {n : ℕ}
    (b c : Matrix.GeneralLinearGroup (Fin n) K(p, k)) :
    Nonempty (@IsocrystalEquiv p _ k _ _ _ (Fin n → K(p, k)) _
        (wittGLIsocrystal p k b) (Fin n → K(p, k)) _ (wittGLIsocrystal p k c)) ↔
      (wittGLSigmaSetoid p k n).r b c := by
  constructor
  · rintro ⟨e⟩
    let eLin : (Fin n → K(p, k)) ≃ₗ[K(p, k)] (Fin n → K(p, k)) :=
      @IsocrystalEquiv.toLinearEquiv p _ k _ _ _ (Fin n → K(p, k)) _ (wittGLIsocrystal p k b)
        (Fin n → K(p, k)) _ (wittGLIsocrystal p k c) e
    let g : Matrix.GeneralLinearGroup (Fin n) K(p, k) :=
      Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv eLin)
    refine ⟨g, eq_mul_inv_iff_mul_eq.2 ?_⟩
    apply Matrix.GeneralLinearGroup.toLin.injective
    apply Units.ext
    apply LinearMap.ext
    intro x
    have heq := @IsocrystalEquiv.frob_equivariant p _ k _ _ _ (Fin n → K(p, k)) _
      (wittGLIsocrystal p k b) (Fin n → K(p, k)) _ (wittGLIsocrystal p k c) e
      ((wittCoefficientFrobenius p k n).symm x)
    have hge : ∀ z, (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv z = eLin z :=
      fun z ↦ by simp [g]
    rw [wittGLIsocrystal_frobenius_apply, wittGLIsocrystal_frobenius_apply, ← hge,
      wittCoefficientFrobenius_toLin, ← hge,
      (wittCoefficientFrobenius p k n).apply_symm_apply] at heq
    rw [show (Matrix.GeneralLinearGroup.map φ(p, k) g) =
      Matrix.GeneralLinearGroup.map (FractionRing.frobenius p k) g from rfl] at heq
    simpa [LinearMap.GeneralLinearGroup.toLinearEquiv_mul] using heq
  · rintro ⟨g, hgc⟩
    refine ⟨@IsocrystalEquiv.mk p _ k _ _ _ (Fin n → K(p, k)) _ (wittGLIsocrystal p k b)
      (Fin n → K(p, k)) _ (wittGLIsocrystal p k c)
      (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv fun x ↦ ?_⟩
    rw [wittGLIsocrystal_frobenius_apply, wittGLIsocrystal_frobenius_apply,
      wittCoefficientFrobenius_toLin]
    have hmul : c * Matrix.GeneralLinearGroup.map φ(p, k) g = g * b := by
      have hmap : Matrix.GeneralLinearGroup.map φ(p, k) g =
          Matrix.GeneralLinearGroup.map
            (FractionRing.frobenius p k : K(p, k) →+* K(p, k)) g := rfl
      rw [hgc, hmap, inv_mul_cancel_right]
    have hcongr := congrArg (fun m ↦ (Matrix.GeneralLinearGroup.toLin m).toLinearEquiv
      (wittCoefficientFrobenius p k n x)) hmul
    simpa [LinearMap.GeneralLinearGroup.toLinearEquiv_mul] using hcongr

private def isocrystalEquivSymm {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    (i₁ : Isocrystal p k V₁) (i₂ : Isocrystal p k V₂)
    (e : @IsocrystalEquiv p _ k _ _ _ V₁ _ i₁ V₂ _ i₂) :
    @IsocrystalEquiv p _ k _ _ _ V₂ _ i₂ V₁ _ i₁ :=
  letI := i₁
  letI := i₂
  { toLinearEquiv := e.toLinearEquiv.symm
    frob_equivariant := fun y ↦ by
      have h := congrArg e.toLinearEquiv.symm (e.frob_equivariant (e.toLinearEquiv.symm y))
      simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using h.symm }

private def isocrystalEquivTrans {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    [AddCommGroup V₃] (i₁ : Isocrystal p k V₁) (i₂ : Isocrystal p k V₂)
    (i₃ : Isocrystal p k V₃)
    (e₁ : @IsocrystalEquiv p _ k _ _ _ V₁ _ i₁ V₂ _ i₂)
    (e₂ : @IsocrystalEquiv p _ k _ _ _ V₂ _ i₂ V₃ _ i₃) :
    @IsocrystalEquiv p _ k _ _ _ V₁ _ i₁ V₃ _ i₃ :=
  letI := i₁
  letI := i₂
  letI := i₃
  { toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
    frob_equivariant := fun x ↦ by
      simp only [LinearEquiv.trans_apply, e₂.frob_equivariant, e₁.frob_equivariant] }

end Perfect

section PerfectDomain

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p]

/-- Every finite-dimensional isocrystal over `K(p, k)` determines a unique `σ`-conjugacy class
in `Matrix.GeneralLinearGroup (Fin n) K(p, k)`. -/
theorem wittGL_isocrystal_classes {n : ℕ} (V : Type*) [AddCommGroup V]
    [iV : Isocrystal p k V] [FiniteDimensional K(p, k) V]
    (hdim : Module.finrank K(p, k) V = n) :
    ∃ b : Matrix.GeneralLinearGroup (Fin n) K(p, k),
      ∀ c : Matrix.GeneralLinearGroup (Fin n) K(p, k),
        Nonempty (@IsocrystalEquiv p _ k _ _ _ (Fin n → K(p, k)) _
          (wittGLIsocrystal p k c) V _ iV) ↔
          (wittGLSigmaSetoid p k n).r b c := by
  let f : (Fin n → K(p, k)) ≃ₗ[K(p, k)] V :=
    LinearEquiv.ofFinrankEq (Fin n → K(p, k)) V (by simp [hdim])
  let ψ : (Fin n → K(p, k)) ≃ₗ[K(p, k)] (Fin n → K(p, k)) :=
    { toFun x := f.symm (Φ(p, k) (f ((wittCoefficientFrobenius p k n).symm x)))
      invFun x := wittCoefficientFrobenius p k n (f.symm ((Φ(p, k)).symm (f x)))
      left_inv x := by
        dsimp only
        rw [LinearEquiv.apply_symm_apply, (Φ(p, k)).symm_apply_apply, LinearEquiv.symm_apply_apply,
          (wittCoefficientFrobenius p k n).apply_symm_apply]
      right_inv x := by
        dsimp only
        rw [(wittCoefficientFrobenius p k n).symm_apply_apply, LinearEquiv.apply_symm_apply,
          (Φ(p, k)).apply_symm_apply, LinearEquiv.symm_apply_apply]
      map_add' x y := by simp
      map_smul' a x := by
        have hsymm : ((wittCoefficientFrobenius p k n).symm (a • x)) =
            (FractionRing.frobenius p k).symm a • (wittCoefficientFrobenius p k n).symm x :=
          map_smulₛₗ (wittCoefficientFrobenius p k n).symm a x
        have ha : φ(p, k) ((FractionRing.frobenius p k).symm a) = a :=
          (FractionRing.frobenius p k).apply_symm_apply a
        rw [hsymm, map_smul, map_smulₛₗ, ha, map_smul, RingHom.id_apply] }
  let b : Matrix.GeneralLinearGroup (Fin n) K(p, k) :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv ψ)
  have e₀ : @IsocrystalEquiv p _ k _ _ _ (Fin n → K(p, k)) _ (wittGLIsocrystal p k b) V _ iV := by
    refine @IsocrystalEquiv.mk p _ k _ _ _ (Fin n → K(p, k)) _ (wittGLIsocrystal p k b) V _ iV
      f fun x ↦ ?_
    rw [wittGLIsocrystal_frobenius_apply]
    have hb : ∀ z, (Matrix.GeneralLinearGroup.toLin b).toLinearEquiv z =
        f.symm (Φ(p, k) (f ((wittCoefficientFrobenius p k n).symm z))) := fun z ↦ by
      simp [b]
      rfl
    rw [hb, (wittCoefficientFrobenius p k n).symm_apply_apply, f.apply_symm_apply]
  refine ⟨b, fun c ↦ ?_⟩
  rw [← isocrystalEquiv_wittGLIsocrystal_iff p k b c]
  constructor
  · rintro ⟨ec⟩
    exact ⟨isocrystalEquivTrans p k (wittGLIsocrystal p k b) iV (wittGLIsocrystal p k c) e₀
      (isocrystalEquivSymm p k (wittGLIsocrystal p k c) iV ec)⟩
  · rintro ⟨ebc⟩
    exact ⟨isocrystalEquivTrans p k (wittGLIsocrystal p k c) (wittGLIsocrystal p k b) iV
      (isocrystalEquivSymm p k (wittGLIsocrystal p k b) (wittGLIsocrystal p k c) ebc) e₀⟩

end PerfectDomain

section Field

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]

/-- The prime `p` viewed as a unit of `K(p, k)`. -/
def wittPrimeUnit : K(p, k)ˣ :=
  Units.mk0 (p : K(p, k)) (WittVector.FractionRing.p_ne_zero p k)

@[simp]
theorem coe_wittPrimeUnit : ((wittPrimeUnit p k : K(p, k)ˣ) : K(p, k)) = (p : K(p, k)) :=
  (rfl)

end Field

section FieldPerfect

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- The discrete order of vanishing along `WittVector p k` on `K(p, k)` is invariant under
arithmetic Witt Frobenius `φ(p, k)`. -/
@[simp]
theorem ordFrac_frobenius (a : K(p, k)) :
    Ring.ordFrac (WittVector p k) (φ(p, k) a) = Ring.ordFrac (WittVector p k) a :=
  TauCeti.Ring.ordFrac_map_of_ringEquiv (WittVector.frobeniusEquiv p k) φ(p, k)
    (fun r ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r) a

/-- The `p`-adic valuation on `K(p, k)ˣ`, normalized so that `p` maps to
`Multiplicative.ofAdd 1`. -/
def wittUnitValuation : K(p, k)ˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (Ring.ordFrac (WittVector p k)).toMonoidHom)

@[simp]
theorem coe_wittUnitValuation_apply (u : K(p, k)ˣ) :
    ((wittUnitValuation p k u : Multiplicative ℤ) : ℤᵐ⁰) =
      Ring.ordFrac (WittVector p k) (u : K(p, k)) := by
  simp [wittUnitValuation, WithZero.unitsWithZeroEquiv]

/-- Arithmetic Witt Frobenius preserves `wittUnitValuation`. -/
@[simp]
theorem wittUnitValuation_frobenius (u : K(p, k)ˣ) :
    wittUnitValuation p k (Units.map (φ(p, k) : K(p, k) →* K(p, k)) u) =
      wittUnitValuation p k u := by
  apply WithZero.coe_injective
  rw [coe_wittUnitValuation_apply, coe_wittUnitValuation_apply]
  exact ordFrac_frobenius p k (u : K(p, k))

/-- The unit `p` has `wittUnitValuation` equal to `Multiplicative.ofAdd 1`. -/
@[simp]
theorem wittUnitValuation_wittPrimeUnit :
    wittUnitValuation p k (wittPrimeUnit p k) = Multiplicative.ofAdd 1 := by
  apply WithZero.coe_injective
  rw [coe_wittUnitValuation_apply, coe_wittPrimeUnit,
    ← map_natCast (algebraMap (WittVector p k) K(p, k)) p,
    Ring.ordFrac_irreducible (WittVector.irreducible p), WithZero.exp_eq_coe_ofAdd]

/-- `wittUnitValuation` descends uniquely to the `φ(p, k)`-conjugacy classes of `K(p, k)ˣ`. -/
def wittGmValuation :
    (Units.map (φ(p, k) : K(p, k) →* K(p, k))).TwistedConjClasses → ℤ :=
  TwistedConjClasses.lift (Units.map (φ(p, k) : K(p, k) →* K(p, k)))
    (fun u ↦ (wittUnitValuation p k u).toAdd) fun g b ↦ by
      simp

@[simp]
theorem wittGmValuation_mk (u : K(p, k)ˣ) :
    wittGmValuation p k (TwistedConjClasses.mk _ u) = (wittUnitValuation p k u).toAdd :=
  TwistedConjClasses.lift_mk _ _ _ u

theorem wittGmValuation_one :
    wittGmValuation p k (TwistedConjClasses.mk _ 1) = 0 := by
  simp

/-- For every integer `m`, the class of `p ^ m` in the Witt units quotient has slope `m`. -/
theorem wittGmValuation_wittPrimeUnit_zpow (m : ℤ) :
    wittGmValuation p k (TwistedConjClasses.mk _ (wittPrimeUnit p k ^ m)) = m := by
  simp

/-- The classes of `1` and `p` in the Witt units quotient are distinct. -/
theorem mk_one_ne_mk_wittPrimeUnit :
    TwistedConjClasses.mk (Units.map (φ(p, k) : K(p, k) →* K(p, k))) 1 ≠
      TwistedConjClasses.mk _ (wittPrimeUnit p k) := by
  intro h
  have hval := congrArg (wittGmValuation p k) h
  have h1 : wittPrimeUnit p k = wittPrimeUnit p k ^ (1 : ℤ) := (zpow_one _).symm
  rw [wittGmValuation_one, h1, wittGmValuation_wittPrimeUnit_zpow] at hval
  exact zero_ne_one hval

end FieldPerfect

section AlgClosed

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]

/-- When `k` is algebraically closed, `wittGmValuation` induces a bijection from the
`φ(p, k)`-conjugacy classes of `K(p, k)ˣ` onto `ℤ`. -/
def wittGmTwistedConjClassesEquivInt :
    (Units.map (φ(p, k) : K(p, k) →* K(p, k))).TwistedConjClasses ≃ ℤ :=
  Equiv.ofBijective (wittGmValuation p k) <| by
    have class_eq_p_zpow : ∀ u : K(p, k)ˣ, ∃ m : ℤ,
        TwistedConjClasses.mk (Units.map (φ(p, k) : K(p, k) →* K(p, k))) u =
          TwistedConjClasses.mk _ (wittPrimeUnit p k ^ m) := by
      intro u
      obtain ⟨b, hb, m, hmb⟩ := WittVector.exists_frobenius_solution_fractionRing p u.ne_zero
      refine ⟨m, (TwistedConjClasses.mk_eq_mk_iff _).2 ⟨(Units.mk0 b hb)⁻¹, ?_⟩⟩
      ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_zpow_eq_zpow_val,
        coe_wittPrimeUnit, Units.coe_map, MonoidHom.coe_ofClass, map_inv, inv_inv]
      have hφ : (φ(p, k) : K(p, k) →+* K(p, k)) b =
          IsFractionRing.ringEquivOfRingEquiv (WittVector.frobeniusEquiv p k) b :=
        (rfl)
      rw [mul_assoc, hφ, mul_comm (u : K(p, k)), hmb, mul_comm ((p : K(p, k)) ^ m),
        inv_mul_cancel_left₀ hb]
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun m ↦ ⟨TwistedConjClasses.mk _ (wittPrimeUnit p k ^ m), by simp⟩⟩
    induction q₁ with | h u₁ =>
    induction q₂ with | h u₂ =>
    obtain ⟨m₁, hm₁⟩ := class_eq_p_zpow u₁
    obtain ⟨m₂, hm₂⟩ := class_eq_p_zpow u₂
    have hm : m₁ = m₂ := by
      simpa [hm₁, hm₂] using hq
    rw [hm₁, hm₂, hm]

@[simp]
theorem wittGmTwistedConjClassesEquivInt_apply
    (q : (Units.map (φ(p, k) : K(p, k) →* K(p, k))).TwistedConjClasses) :
    wittGmTwistedConjClassesEquivInt p k q = wittGmValuation p k q :=
  (rfl)

@[simp]
theorem wittGmTwistedConjClassesEquivInt_symm_apply (m : ℤ) :
    (wittGmTwistedConjClassesEquivInt p k).symm m =
      TwistedConjClasses.mk _ (wittPrimeUnit p k ^ m) := by
  apply (wittGmTwistedConjClassesEquivInt p k).injective
  simp

end AlgClosed

end TauCeti
