/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Filtration
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois
public import TauCeti.RingTheory.Perfectoid.BDeRham.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.NumberTheory.Padics.Complex.TateTwist

/-!
# The associated graded of the de Rham filtration

Let `C` be an algebraically closed field of characteristic zero with a `p`-adically complete
valuation subring `R`, and let `t` generate the kernel of Fontaine's map
`θ : B_dR⁺ = BDeRhamPlus R p → C`. Then `B_dR⁺` is a discrete valuation ring with uniformizer `t`,
its fraction field is `B_dR = BDeRham R p`, and `B_dR` is filtered by the `B_dR⁺`-submodules
`Filⁱ = tⁱ B_dR⁺` for `i ∈ ℤ` (`TauCeti.bDeRhamFil`). This file identifies the graded pieces
`grⁱ = Filⁱ ⧸ Filⁱ⁺¹` (`TauCeti.bDeRhamGr`): `B_dR⁺ ⧸ (t) ≃ C` through `θ`, and `grⁱ ≃ C` by
`tⁱ b ↦ θ(b)` for every `i ∈ ℤ`.

A group acting on `R` acts on `B_dR` preserving the filtration, hence acts on each `grⁱ`
(`TauCeti.bDeRhamGrSMul`). For `C = ℂ_p` and the uniformizer `t = log [ε]` attached to a primitive
compatible system `ε` of `p`-power roots of unity, `σ ∈ Gal(PadicAlgCl p / K)` satisfies
`σ t = χ(σ) t` for the cyclotomic character `χ`. Hence the identification of `grⁱ` with `ℂ_p`
intertwines the Galois action with the twisted action `x ↦ χ(σ)ⁱ σ(x)`: the `i`-th graded piece
of `B_dR` is the Tate twist `ℂ_p(i)`. For instance the kernel `t B_dR⁺ ⧸ t² B_dR⁺` of
`B_dR⁺ ⧸ t² → B_dR⁺ ⧸ t` is `ℂ_p(1)`, with a positive twist.

## Main definitions

* `TauCeti.bDeRhamGr`: the graded piece `grⁱ = Filⁱ ⧸ Filⁱ⁺¹`.
* `TauCeti.bDeRhamGrSMul`: the action of a group acting on `R` on `grⁱ`.
* `TauCeti.bDeRhamPlusQuotientEquiv`: `B_dR⁺ ⧸ (t) ≃+* C`, induced by `θ`.
* `TauCeti.bDeRhamFilEquiv`: `B_dR⁺ ≃ Filⁱ`, `b ↦ b tⁱ`.
* `TauCeti.bDeRhamGrEquiv`: `grⁱ ≃+ C`, `tⁱ b ↦ θ(b)`.

## Main results

* `TauCeti.isUnit_algebraMap_of_ker_fontaineThetaBDeRhamPlus_eq_span`: a generator `t` of the
  kernel of `θ` becomes a unit in `B_dR`.
* `TauCeti.bDeRhamGrEquiv_smul`: the identification of the graded pieces is semilinear over `θ`.
* `TauCeti.PadicComplexInt.ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm`: `t = log [ε]`
  generates the kernel of `θ` on the de Rham plus ring of `ℂ_p`.
* `TauCeti.PadicComplexInt.smul_bDeRhamLogarithm_zpow`: `σ tⁱ = χ(σ)ⁱ tⁱ` in `B_dR` for `i ∈ ℤ`.
* `TauCeti.PadicComplexInt.bDeRhamGrEquiv_bDeRhamGrSMul`: **`grⁱ B_dR ≃ ℂ_p(i)`**, the
  identification of the graded pieces turns the Galois action into the action twisted by `χⁱ`;
  `TauCeti.PadicComplexInt.bDeRhamGrEquiv_bDeRhamGrSMul_eq_padicComplexTateTwistContinuousRep`
  states it with the Tate twist `TauCeti.padicComplexTateTwistContinuousRep`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§1.5.3–1.5.5.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009),
  Proposition 4.4.6 and Lemma 4.4.10.
-/

public noncomputable section

open Ideal

namespace TauCeti

section Graded

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R] {t : BDeRhamPlus R p}
  (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))

/-- The graded piece `grⁱ = Filⁱ ⧸ Filⁱ⁺¹` of the filtration of `B_dR` defined by `t`, a
`B_dR⁺`-module. -/
abbrev bDeRhamGr (i : ℤ) : Type _ :=
  bDeRhamFil ht i ⧸ (bDeRhamFil ht (i + 1)).comap (bDeRhamFil ht i).subtype

variable {G : Type*} [Group G] [MulSemiringAction G R]
  (hker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t})

/-- The action of `g ∈ G` on the graded piece `grⁱ`, induced by its action
`TauCeti.bDeRhamFilSMul` on `Filⁱ`, and semilinear over its action on `B_dR⁺`. -/
def bDeRhamGrSMul (g : G) (i : ℤ) :
    bDeRhamGr ht i →ₛₗ[MulSemiringAction.toRingHom G (BDeRhamPlus R p) g] bDeRhamGr ht i :=
  Submodule.mapQ _ _ (bDeRhamFilSMul p ht hker g i) fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
      coe_bDeRhamFilSMul_apply]
    exact smul_mem_bDeRhamFil p ht hker g hx

/-- The action of `g` on `grⁱ` sends the class of `x ∈ Filⁱ` to the class of `g x`. -/
@[simp]
theorem bDeRhamGrSMul_mk (g : G) (i : ℤ) (x : bDeRhamFil ht i) :
    bDeRhamGrSMul ht hker g i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (bDeRhamFilSMul p ht hker g i x) :=
  Submodule.mapQ_apply _ _ _ _

end Graded

section AlgebraicallyClosed

variable {p : ℕ} [Fact p.Prime] {C : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {t : BDeRhamPlus R p}

local notation "B" => BDeRhamPlus R p

/-- For a generator `t` of the kernel of `θ`, the residue map `θ : B_dR⁺ → C` induces the
isomorphism `B_dR⁺ ⧸ (t) ≃ C`. -/
def bDeRhamPlusQuotientEquiv (htker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) :
    B ⧸ span {t} ≃+* C :=
  (quotEquivOfEq (by rw [ker_bDeRhamPlusResidue, htker])).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_bDeRhamPlusResidue p C R))

/-- The isomorphism `B_dR⁺ ⧸ (t) ≃ C` sends the class of `b` to `θ(b)`. -/
@[simp]
theorem bDeRhamPlusQuotientEquiv_mk
    (htker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) (b : B) :
    bDeRhamPlusQuotientEquiv htker (Ideal.Quotient.mk _ b) = bDeRhamPlusResidue p C R b :=
  (rfl)

/-- A generator `t` of the kernel of `θ` becomes a unit in `B_dR`. -/
theorem isUnit_algebraMap_of_ker_fontaineThetaBDeRhamPlus_eq_span
    (htker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) :
    IsUnit (algebraMap B (BDeRham R p) t) := by
  have : IsFractionRing B (BDeRham R p) := bDeRham_isFractionRing p C R
  refine IsLocalization.map_units (BDeRham R p)
    (⟨t, mem_nonZeroDivisors_of_ne_zero fun h ↦ IsDiscreteValuationRing.not_a_field B ?_⟩ :
      nonZeroDivisors B)
  rw [maximalIdeal_bDeRhamPlus_of_isAlgClosed p C R, htker, h, span_singleton_eq_bot]

variable (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))

/-- The `B_dR⁺`-module `Filⁱ = tⁱ B_dR⁺` is free of rank one on `tⁱ`: the isomorphism
`B_dR⁺ ≃ Filⁱ`, `b ↦ b tⁱ`. -/
def bDeRhamFilEquiv (i : ℤ) : B ≃ₗ[B] bDeRhamFil ht i :=
  have := bDeRham_isFractionRing p C R
  LinearEquiv.ofBijective
    { toFun b := ⟨algebraMap B (BDeRham R p) b * ((ht.unit ^ i : (BDeRham R p)ˣ) : BDeRham R p),
        (mem_bDeRhamFil_iff ht).2 ⟨b, rfl⟩⟩
      map_add' a b := Subtype.ext (by simp [add_mul])
      map_smul' a b := Subtype.ext (by simp [Algebra.smul_def, mul_assoc]) }
    ⟨fun a b h ↦ IsFractionRing.injective B (BDeRham R p)
        ((Units.isRegular _).right (congrArg Subtype.val h)),
      fun x ↦ ((mem_bDeRhamFil_iff ht).1 x.property).imp fun _ hy ↦ Subtype.ext hy⟩

/-- The isomorphism `B_dR⁺ ≃ Filⁱ` sends `b` to `b tⁱ`. -/
@[simp]
theorem coe_bDeRhamFilEquiv_apply (i : ℤ) (b : B) :
    (bDeRhamFilEquiv ht i b : BDeRham R p) =
      algebraMap B (BDeRham R p) b * ((ht.unit ^ i : (BDeRham R p)ˣ) : BDeRham R p) :=
  (rfl)

/-- An element `b tⁱ` of `Filⁱ` lies in `Filⁱ⁺¹` exactly when `t` divides `b`. -/
theorem coe_bDeRhamFilEquiv_mem_bDeRhamFil_add_one_iff (i : ℤ) (b : B) :
    (bDeRhamFilEquiv ht i b : BDeRham R p) ∈ bDeRhamFil ht (i + 1) ↔ t ∣ b := by
  have : IsFractionRing B (BDeRham R p) := bDeRham_isFractionRing p C R
  have hinj : Function.Injective (algebraMap B (BDeRham R p)) := IsFractionRing.injective B _
  have hpow : ((ht.unit ^ (i + 1) : (BDeRham R p)ˣ) : BDeRham R p) =
      algebraMap B (BDeRham R p) t * ((ht.unit ^ i : (BDeRham R p)ˣ) : BDeRham R p) := by
    rw [zpow_add_one, Units.val_mul, ht.unit_spec, mul_comm]
  rw [coe_bDeRhamFilEquiv_apply, mem_bDeRhamFil_iff, hpow]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, hinj ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  · rw [← mul_assoc, ← map_mul] at hy
    rw [mul_comm t, (Units.isRegular _).right hy]
  · rw [hy, map_mul]
    ring

/-- Under `B_dR⁺ ≃ Filⁱ`, the ideal `(t)` corresponds to `Filⁱ⁺¹`. -/
theorem map_span_bDeRhamFilEquiv (i : ℤ) :
    Submodule.map (bDeRhamFilEquiv ht i : B →ₗ[B] bDeRhamFil ht i) (span {t}) =
      (bDeRhamFil ht (i + 1)).comap (bDeRhamFil ht i).subtype := by
  ext x
  obtain ⟨b, rfl⟩ := (bDeRhamFilEquiv ht i).surjective x
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_comap,
    Submodule.subtype_apply, coe_bDeRhamFilEquiv_mem_bDeRhamFil_add_one_iff,
    mem_span_singleton]

variable (htker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t})

/-- **The graded pieces of the de Rham filtration.** For a generator `t` of the kernel of `θ` and
every `i ∈ ℤ`, the graded piece `grⁱ = Filⁱ ⧸ Filⁱ⁺¹` of `B_dR` is isomorphic to `C`, by
`tⁱ b ↦ θ(b)` (`TauCeti.bDeRhamGrEquiv_mk_bDeRhamFilEquiv`). -/
def bDeRhamGrEquiv (i : ℤ) : bDeRhamGr ht i ≃+ C :=
  (Submodule.Quotient.equiv _ _ (bDeRhamFilEquiv ht i)
    (map_span_bDeRhamFilEquiv ht i)).symm.toAddEquiv.trans
    (bDeRhamPlusQuotientEquiv htker).toAddEquiv

/-- The identification of `Filⁱ ⧸ Filⁱ⁺¹` with `C` sends the class of `b tⁱ` to `θ(b)`. -/
@[simp]
theorem bDeRhamGrEquiv_mk_bDeRhamFilEquiv (i : ℤ) (b : B) :
    bDeRhamGrEquiv ht htker i (Submodule.Quotient.mk (bDeRhamFilEquiv ht i b)) =
      bDeRhamPlusResidue p C R b := by
  have h : (Submodule.Quotient.equiv _ _ (bDeRhamFilEquiv ht i)
      (map_span_bDeRhamFilEquiv ht i)).symm (Submodule.Quotient.mk (bDeRhamFilEquiv ht i b)) =
      Ideal.Quotient.mk _ b := by
    rw [LinearEquiv.symm_apply_eq, Submodule.Quotient.equiv_apply, ← Ideal.Quotient.mk_eq_mk,
      Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]
  exact (congrArg (bDeRhamPlusQuotientEquiv htker) h).trans (bDeRhamPlusQuotientEquiv_mk htker b)

/-- The identification of `Filⁱ ⧸ Filⁱ⁺¹` with `C` is semilinear over `θ`: it turns the
`B_dR⁺`-module structure of the graded piece into multiplication by `θ`. -/
theorem bDeRhamGrEquiv_smul (i : ℤ) (a : B) (z : bDeRhamGr ht i) :
    bDeRhamGrEquiv ht htker i (a • z) =
      bDeRhamPlusResidue p C R a * bDeRhamGrEquiv ht htker i z := by
  induction z using Submodule.Quotient.induction_on with | _ x
  obtain ⟨b, rfl⟩ := (bDeRhamFilEquiv ht i).surjective x
  rw [← Submodule.Quotient.mk_smul, ← LinearEquiv.map_smul, bDeRhamGrEquiv_mk_bDeRhamFilEquiv,
    bDeRhamGrEquiv_mk_bDeRhamFilEquiv, smul_eq_mul, map_mul]

end AlgebraicallyClosed

namespace PadicComplexInt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

local notation "O" => 𝓞_ℂ_[p]
local notation "B" => BDeRhamPlus 𝓞_ℂ_[p] p

variable {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)

include hε in
/-- For a primitive compatible system `ε` of `p`-power roots of unity, the de Rham logarithm
`t = log [ε]` generates the kernel of `θ` on the de Rham plus ring of `ℂ_p`. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm :
    RingHom.ker (fontaineThetaBDeRhamPlus O p) =
      span {PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one} := by
  rw [ker_fontaineThetaBDeRhamPlus_eq_span O p (ker_fontaineTheta_eq_span_xi hε)]
  refine span_singleton_eq_span_singleton.mpr ?_
  -- `[ε] - 1 = ξ φ⁻¹([ε] - 1)`, and `φ⁻¹([ε] - 1)` is a unit of `B_dR⁺`.
  have hunit := PreTilt.isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu ε
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] O) hε.untilt_frobeniusEquiv_symm_ne_one
  refine Associated.trans ?_ (PreTilt.associated_bDeRhamLogarithm_mu ε hε.untilt_eq_one).symm
  rw [mu_eq_xi_mul_frobeniusEquiv_symm, map_mul]
  exact associated_mul_unit_right _ _ hunit

include hε in
/-- The de Rham logarithm of a primitive compatible system of `p`-power roots of unity becomes a
unit in `B_dR` of `ℂ_p`. -/
theorem isUnit_algebraMap_bDeRhamLogarithm :
    IsUnit (algebraMap B (BDeRham O p) (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one)) :=
  isUnit_algebraMap_of_ker_fontaineThetaBDeRhamPlus_eq_span
    (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε)

/-- The Galois action on the powers `tⁱ ∈ B_dR`, `i ∈ ℤ`, of `t = log [ε]`:
`σ tⁱ = χ(σ)ⁱ tⁱ`. -/
theorem smul_bDeRhamLogarithm_zpow (h1 : ε.untilt = 1)
    (ht : IsUnit (algebraMap B (BDeRham O p) (PreTilt.bDeRhamLogarithm ε h1)))
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (i : ℤ) :
    σ • ((ht.unit ^ i : (BDeRham O p)ˣ) : BDeRham O p) =
      algebraMap B (BDeRham O p) (toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p)
          ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ i : ℤ_[p]ˣ) : ℤ_[p]))) *
        ((ht.unit ^ i : (BDeRham O p)ˣ) : BDeRham O p) := by
  let f := MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (BDeRham O p) σ
  let g := (algebraMap B (BDeRham O p)).comp
    ((toBDeRhamPlus O p).comp (TauCeti.WittVector.padicIntHom p (PreTilt O p)))
  have hunit : Units.map f.toMonoidHom ht.unit =
      Units.map g.toMonoidHom (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv) * ht.unit := by
    ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, ht.unit_spec, f,
      MulSemiringAction.toRingHom_apply, BDeRham.smul_algebraMap_eq_algebraMap_smul,
      smul_bDeRhamPlus_eq, ← bDeRhamPlusGaloisAction_apply,
      bDeRhamPlusGaloisAction_bDeRhamLogarithm, map_mul, RingHom.toMonoidHom_eq_coe,
      g, RingHom.comp_apply]
  have := congrArg (fun u ↦ ((u ^ i : (BDeRham O p)ˣ) : BDeRham O p)) hunit
  simp only [mul_zpow, Units.val_mul, ← map_zpow (Units.map f.toMonoidHom),
    ← map_zpow (Units.map g.toMonoidHom), Units.coe_map] at this
  exact this

include hε in
/-- **The graded pieces of `B_dR` are Tate twists.** With `t = log [ε]` for a primitive
compatible system `ε` of `p`-power roots of unity, the identification
`TauCeti.bDeRhamGrEquiv` of `grⁱ = Filⁱ ⧸ Filⁱ⁺¹` with `ℂ_p` turns the action
`TauCeti.bDeRhamGrSMul` of `σ ∈ Gal(PadicAlgCl p / K)` into `x ↦ χ(σ)ⁱ σ(x)`, the action on the
Tate twist `ℂ_p(i)`. -/
theorem bDeRhamGrEquiv_bDeRhamGrSMul (ht : IsUnit (algebraMap B (BDeRham O p)
      (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one)))
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (i : ℤ) (z : bDeRhamGr ht i) :
    bDeRhamGrEquiv ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) i
        (bDeRhamGrSMul ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) σ i z) =
      (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) •
        (σ • bDeRhamGrEquiv ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) i z) := by
  set htker := ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε
  induction z using Submodule.Quotient.induction_on with | _ x
  obtain ⟨b, rfl⟩ := (bDeRhamFilEquiv ht i).surjective x
  -- `σ (b tⁱ) = (χ(σ)ⁱ σ b) tⁱ`.
  have hx : bDeRhamFilSMul p ht htker σ i (bDeRhamFilEquiv ht i b) =
      bDeRhamFilEquiv ht i (toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p)
        ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ i : ℤ_[p]ˣ) : ℤ_[p])) * σ • b) := by
    refine Subtype.ext ?_
    rw [coe_bDeRhamFilSMul_apply, coe_bDeRhamFilEquiv_apply, coe_bDeRhamFilEquiv_apply,
      smul_mul', BDeRham.smul_algebraMap_eq_algebraMap_smul,
      smul_bDeRhamLogarithm_zpow hε.untilt_eq_one ht, map_mul]
    ring
  rw [bDeRhamGrSMul_mk, hx, bDeRhamGrEquiv_mk_bDeRhamFilEquiv, bDeRhamGrEquiv_mk_bDeRhamFilEquiv,
    map_mul, bDeRhamPlusResidue_smul, Algebra.smul_def, bDeRhamPlusResidue_of,
    _root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap,
    ValuationSubring.algebraMap_apply, PadicComplex.integralCoefficientMap_coe]

include hε in
/-- **`grⁱ B_dR ≃ ℂ_p(i)` as representations.** For a field `L` between `ℚ_p` and
`PadicAlgCl p`, the identification `TauCeti.bDeRhamGrEquiv` of `grⁱ` with `ℂ_p` intertwines the
action `TauCeti.bDeRhamGrSMul` of `Gal(PadicAlgCl p / L)` with the Tate twist
`TauCeti.padicComplexTateTwistContinuousRep p L i`. -/
theorem bDeRhamGrEquiv_bDeRhamGrSMul_eq_padicComplexTateTwistContinuousRep
    {L : IntermediateField ℚ_[p] (PadicAlgCl p)} (ht : IsUnit (algebraMap B (BDeRham O p)
      (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one)))
    (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ℤ) (z : bDeRhamGr ht i) :
    bDeRhamGrEquiv ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) i
        (bDeRhamGrSMul ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) σ i z) =
      padicComplexTateTwistContinuousRep p L i σ
        (bDeRhamGrEquiv ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) i z) := by
  rw [padicComplexTateTwistContinuousRep_apply, bDeRhamGrEquiv_bDeRhamGrSMul hε]

end PadicComplexInt

end TauCeti
