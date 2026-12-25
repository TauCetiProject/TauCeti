/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import TauCeti.RingTheory.Prismatic.BreuilKisin.Basic
public import TauCeti.RingTheory.Prismatic.FCrystal.EtaleRealization.Galois

/-!
# The étale realisation of Breuil–Kisin modules

Let `k` be a perfect field of characteristic `p`, let `𝔖 = W(k)⟦u⟧` with its Frobenius `φ`, which
sends `u` to `u ^ p`, and let `E ∈ W(k)[u]` be an Eisenstein polynomial at `(p)`. The Breuil–Kisin
modules are the F-crystals over the prism `(𝔖, (E))`, with coefficients in `L = 𝔖[1/E]`. Their
étale realisation is taken along a Kisin map: for a perfect ring `R` of characteristic `p`, complete
for the `ϖ`-adic filtration of some `ϖ ∈ R`, for `σ : k →+* R`, and for a ring homomorphism
`i : R →+* C` into a field with `i ϖ ≠ 0`, the composite

`𝔖 → W(R) → W(C)`, `∑ aₙ uⁿ ↦ ∑ W(σ)(aₙ) [ϖ] ^ n`

sends `E` to a unit, because `E ≡ c u ^ e` modulo `p` with `c ≠ 0`. So it extends to `𝔖[1/E]`
(`TauCeti.BreuilKisin.awayKisinMap`). The extension is compatible with the Frobenii, and it is fixed
by every endomorphism of `W(C)` coming from a compatible action on `R` and `C` that fixes `ϖ` and
the image of `k`. When `C` is algebraically closed, the étale realisation
`T(M) = (W(C) ⊗_𝔖 M)^{φ = 1}` of a Breuil–Kisin module `M` is therefore a finite free
`ℤ_[p]`-module of the rank of `M`, with an action of any such group and an equivariant isomorphism
`W(C) ⊗_{ℤ_[p]} T(M) ≅ W(C) ⊗_𝔖 M`.

The main case is that of a complete discretely valued field `K` of mixed characteristic with residue
field `k` and a uniformizer `π` with Eisenstein polynomial `E`: then `R = O_C♭` and `C = C♭` for the
completion of an algebraic closure of `K`, `ϖ = π♭` is a compatible system of `p`-power roots of
`π`, and the group is the absolute Galois group of `K_∞ = K(π^{1/p^∞})`.

## Main definitions

* `TauCeti.BreuilKisin.awayKisinMap`: the map `𝔖[1/E] →+* W(C)`, `u ↦ [ϖ]`.
* `TauCeti.BreuilKisin.etaleRealization`: the étale realisation of Breuil–Kisin modules.
* `TauCeti.BreuilKisin.etaleRealizationRep`: its Galois action.

## Main results

* `TauCeti.BreuilKisin.isUnit_map_kisinMap`: `E` becomes a unit in `W(C)`.
* `TauCeti.BreuilKisin.awayKisinMap_comp_frobenius`: `awayKisinMap` is compatible with the
  Frobenii on `𝔖`.
* `TauCeti.BreuilKisin.smul_awayKisinMap`: it is fixed by the actions fixing `ϖ` and the image
  of `k`.

The rank, the comparison isomorphism, exactness and equivariance are the general results on
`TauCeti.Prismatic.FCrystal.OverPrism.etaleRealization` and
`TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationRep`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.
* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), §7.
-/

public section

noncomputable section

open CategoryTheory Ideal
open scoped PowerSeries

universe u

namespace TauCeti.BreuilKisin

open TauCeti.WittVector (kisinMap)
open TauCeti.Prismatic.FCrystal

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {E : Polynomial (WittVector p k)}
  {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p] (σ : k →+* R) (ϖ : R)
  [IsAdicComplete (span {ϖ}) R] {C : Type u} [Field C] [CharP C p] (i : R →+* C)

omit [PerfectRing k p] [CharP C p] in
/-- The constant coefficient of the image of an Eisenstein polynomial `E` under `u ↦ [ϖ]` is
`c ϖ ^ e`, where `e` is the degree of `E` and `c ∈ k` the reduction of its leading coefficient. -/
theorem coeff_zero_map_kisinMap (hE : E.IsEisensteinAt (span {(p : WittVector p k)})) :
    (WittVector.map i (kisinMap p σ ϖ E)).coeff 0 =
      i (σ (E.leadingCoeff.coeff 0)) * i ϖ ^ E.natDegree := by
  have hred : E.map (WittVector.constantCoeff : WittVector p k →+* k) =
      Polynomial.C (E.leadingCoeff.coeff 0) * Polynomial.X ^ E.natDegree := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hn
    · rw [hn, Polynomial.coeff_natDegree, WittVector.constantCoeff_apply]
    · rcases lt_or_gt_of_ne hn with hn | hn
      · obtain ⟨a, ha⟩ := mem_span_singleton.mp (hE.mem hn)
        rw [ha, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero]
  have hcomp : (WittVector.constantCoeff : WittVector p R →+* R).comp (WittVector.map σ) =
      σ.comp WittVector.constantCoeff := RingHom.ext fun a ↦ WittVector.map_coeff σ a 0
  rw [WittVector.map_coeff, ← WittVector.constantCoeff_apply, WittVector.kisinMap_coe,
    Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hred]
  simp

/-- The Kisin map sends an Eisenstein polynomial to a unit of `W(C)`, for a field `C` in which
`ϖ` is nonzero. -/
theorem isUnit_map_kisinMap (hE : E.IsEisensteinAt (span {(p : WittVector p k)})) (hϖ : i ϖ ≠ 0) :
    IsUnit (((WittVector.map i).comp (kisinMap p σ ϖ)) (E : (WittVector p k)⟦X⟧)) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [RingHom.comp_apply, coeff_zero_map_kisinMap σ ϖ i hE]
  refine mul_ne_zero ((map_ne_zero (i.comp σ)).2 fun h ↦ hE.leading ?_) (pow_ne_zero _ hϖ)
  rwa [← WittVector.ker_constantCoeff, RingHom.mem_ker]

variable {L : Type u} [CommRing L] [Algebra (WittVector p k)⟦X⟧ L]
  [IsLocalization.Away (E : (WittVector p k)⟦X⟧) L]
  (hE : E.IsEisensteinAt (span {(p : WittVector p k)})) (hϖ : i ϖ ≠ 0)

/-- The extension `𝔖[1/E] →+* W(C)` of the Kisin map `𝔖 → W(R) → W(C)`, `u ↦ [ϖ]`, for a
field `C` in which `ϖ` is nonzero. -/
def awayKisinMap : L →+* WittVector p C :=
  IsLocalization.Away.lift (E : (WittVector p k)⟦X⟧) (isUnit_map_kisinMap σ ϖ i hE hϖ)

@[simp]
theorem awayKisinMap_comp_algebraMap :
    (awayKisinMap (L := L) σ ϖ i hE hϖ).comp (algebraMap _ L) =
      (WittVector.map i).comp (kisinMap p σ ϖ) :=
  IsLocalization.Away.lift_comp _ _

@[simp]
theorem awayKisinMap_algebraMap (f : (WittVector p k)⟦X⟧) :
    awayKisinMap (L := L) σ ϖ i hE hϖ (algebraMap _ L f) =
      WittVector.map i (kisinMap p σ ϖ f) :=
  IsLocalization.Away.lift_eq _ _ f

/-- The map `𝔖[1/E] → W(C)` is compatible with the Frobenii on `𝔖`. -/
theorem awayKisinMap_comp_frobenius :
    ((awayKisinMap (L := L) σ ϖ i hE hϖ).comp (algebraMap _ L)).comp
        (DeltaRing.frobenius p (WittVector p k)⟦X⟧) =
      WittVector.frobenius.comp ((awayKisinMap (L := L) σ ϖ i hE hϖ).comp (algebraMap _ L)) := by
  rw [awayKisinMap_comp_algebraMap]
  refine RingHom.ext fun f ↦ ?_
  simp only [RingHom.comp_apply, RingHom.coe_coe, frobenius_powerSeries_wittVector,
    ← WittVector.map_frobenius, WittVector.frobenius_kisinMap]

/-- **The étale realisation of Breuil–Kisin modules**, `T(M) = (W(C) ⊗_𝔖 M)^{φ = 1}`, along the
Kisin map `u ↦ [ϖ]`. -/
abbrev etaleRealization :
    OverPrism (DeltaRing.frobenius p (WittVector p k)⟦X⟧) L ⥤ ModuleCat.{u} ℤ_[p] :=
  OverPrism.etaleRealization (awayKisinMap σ ϖ i hE hϖ)
    (awayKisinMap_comp_frobenius σ ϖ i hE hϖ)

variable {G : Type*} [Monoid G] [MulSemiringAction G R] [MulSemiringAction G C]

/-- An action on `R` and `C` which fixes `ϖ` and the image of `k` fixes the image of `𝔖[1/E]`. -/
theorem smul_awayKisinMap (hi : ∀ (γ : G) (r : R), i (γ • r) = γ • i r)
    (hσ : ∀ (γ : G) (a : k), γ • σ a = σ a) (hγϖ : ∀ γ : G, γ • ϖ = ϖ) (γ : G) (s : L) :
    γ • awayKisinMap σ ϖ i hE hϖ s = awayKisinMap σ ϖ i hE hϖ s := by
  have hk : (MulSemiringAction.toRingHom G (WittVector p R) γ).comp (kisinMap p σ ϖ) =
      kisinMap p σ ϖ := by
    refine WittVector.eq_kisinMap σ ϖ (RingHom.ext fun a ↦ ?_) ?_
    · simp only [RingHom.comp_apply, WittVector.kisinMap_C, MulSemiringAction.toRingHom_apply]
      ext n
      rw [WittVector.coeff_smul, WittVector.map_coeff, hσ]
    · rw [RingHom.comp_apply, WittVector.kisinMap_X, MulSemiringAction.toRingHom_apply,
        WittVector.smul_teichmuller, hγϖ]
  have h : (MulSemiringAction.toRingHom G (WittVector p C) γ).comp (awayKisinMap σ ϖ i hE hϖ) =
      awayKisinMap (L := L) σ ϖ i hE hϖ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (E : (WittVector p k)⟦X⟧)) ?_
    rw [RingHom.comp_assoc, awayKisinMap_comp_algebraMap]
    refine RingHom.ext fun f ↦ ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
      ← WittVector.map_smul_of_map_smul hi]
    exact congrArg (WittVector.map i) (RingHom.congr_fun hk f)
  exact RingHom.congr_fun h s

/-- **The Galois action on the étale realisation of a Breuil–Kisin module**: a monoid acting on `R`
and `C` and fixing `ϖ` and the image of `k` acts on `T(M) = (W(C) ⊗_𝔖 M)^{φ = 1}` through `W(C)`.
For `ϖ = π♭` in the tilt this applies to the absolute Galois group of `K(π^{1/p^∞})`. -/
abbrev etaleRealizationRep (hi : ∀ (γ : G) (r : R), i (γ • r) = γ • i r)
    (hσ : ∀ (γ : G) (a : k), γ • σ a = σ a) (hγϖ : ∀ γ : G, γ • ϖ = ϖ)
    (M : OverPrism (DeltaRing.frobenius p (WittVector p k)⟦X⟧) L) :
    Representation ℤ_[p] G ((etaleRealization σ ϖ i hE hϖ).obj M) :=
  OverPrism.etaleRealizationRep (awayKisinMap σ ϖ i hE hϖ)
    (awayKisinMap_comp_frobenius σ ϖ i hE hϖ) (smul_awayKisinMap σ ϖ i hE hϖ hi hσ hγϖ) M

end TauCeti.BreuilKisin
