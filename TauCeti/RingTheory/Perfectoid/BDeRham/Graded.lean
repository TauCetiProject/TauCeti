/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Action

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
(`TauCeti.bDeRhamGrSMul`). For `C = ℂ_p`, the file
`TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Graded` identifies the resulting Galois
representation with the Tate twist `ℂ_p(i)`.

## Main definitions

* `TauCeti.bDeRhamGr`: the graded piece `grⁱ = Filⁱ ⧸ Filⁱ⁺¹`.
* `TauCeti.bDeRhamGrSMul`: the action of a group acting on `R` on `grⁱ`.
* `TauCeti.bDeRhamPlusQuotientEquiv`: `B_dR⁺ ⧸ (t) ≃+* C`, induced by `θ`.
* `TauCeti.bDeRhamFilEquiv`: `B_dR⁺ ≃ Filⁱ`, `b ↦ b tⁱ`.
* `TauCeti.bDeRhamGrEquiv`: `grⁱ ≃+ C`, `tⁱ b ↦ θ(b)`.

## Main results

* `TauCeti.bDeRhamGrSMul_one`, `TauCeti.bDeRhamGrSMul_mul`: the maps `TauCeti.bDeRhamGrSMul` form
  a group action.
* `TauCeti.bDeRhamGrEquiv_smul`: the identification of the graded pieces is semilinear over `θ`.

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

/-- The identity of `G` acts trivially on `grⁱ`. -/
@[simp]
theorem bDeRhamGrSMul_one (i : ℤ) (z : bDeRhamGr ht i) :
    bDeRhamGrSMul ht hker (1 : G) i z = z := by
  induction z using Submodule.Quotient.induction_on with | _ x
  rw [bDeRhamGrSMul_mk, bDeRhamFilSMul_one]

/-- A product `g * h` acts on `grⁱ` as `h` followed by `g`. -/
theorem bDeRhamGrSMul_mul (g h : G) (i : ℤ) (z : bDeRhamGr ht i) :
    bDeRhamGrSMul ht hker (g * h) i z =
      bDeRhamGrSMul ht hker g i (bDeRhamGrSMul ht hker h i z) := by
  induction z using Submodule.Quotient.induction_on with | _ x
  rw [bDeRhamGrSMul_mk, bDeRhamGrSMul_mk, bDeRhamGrSMul_mk, bDeRhamFilSMul_mul]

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
    (RingHom.quotientKerEquivOfSurjective (surjective_bDeRhamPlusResidue_of_isAlgClosed p C R))

/-- The isomorphism `B_dR⁺ ⧸ (t) ≃ C` sends the class of `b` to `θ(b)`. -/
@[simp]
theorem bDeRhamPlusQuotientEquiv_mk
    (htker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) (b : B) :
    bDeRhamPlusQuotientEquiv htker (Ideal.Quotient.mk _ b) = bDeRhamPlusResidue R p C b := by
  rw [bDeRhamPlusQuotientEquiv, RingEquiv.trans_apply, quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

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
      bDeRhamPlusResidue R p C b := by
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
      bDeRhamPlusResidue R p C a * bDeRhamGrEquiv ht htker i z := by
  induction z using Submodule.Quotient.induction_on with | _ x
  obtain ⟨b, rfl⟩ := (bDeRhamFilEquiv ht i).surjective x
  rw [← Submodule.Quotient.mk_smul, ← LinearEquiv.map_smul, bDeRhamGrEquiv_mk_bDeRhamFilEquiv,
    bDeRhamGrEquiv_mk_bDeRhamFilEquiv, smul_eq_mul, map_mul]

end AlgebraicallyClosed

end TauCeti
