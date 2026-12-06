/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Bijective
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal

import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Witt reductions modulo `factorialDvdPowIdeal` and representability

For a commutative semiring `R`, `TauCeti.factorialDvdPowIdeal R` is the ideal `𝔡(R)` of elements
`x` with `n! ∣ x ^ n` for all `n`. Every ring homomorphism `f : R →+* S` induces a map
`R ⧸ 𝔡(R) →+* S ⧸ 𝔡(S)` (`TauCeti.factorialDvdPowQuotientMap`).

When `S` is `p`-adically complete and `k` is a perfect ring of characteristic `p`, every ring
homomorphism `g : 𝕎 k →+* S` reduces modulo `𝔡(S)` through `WittVector.constantCoeff` to a ring
homomorphism `k →+* S ⧸ 𝔡(S)` (`TauCeti.WittVector.pdReduction`), giving a natural bijection
`(𝕎 k →+* S) ≃ (k →+* S ⧸ 𝔡(S))` (`TauCeti.WittVector.pdReductionEquiv`).

Over a perfect `𝔽_p`-algebra `B`, this refines to a bijection of algebra homomorphisms
`(𝕎 b →ₐ[𝕎 B] S) ≃ (b →ₐ[B] S ⧸ 𝔡(S))` (`TauCeti.WittVector.pdReductionAlgHomEquiv`) and,
along any `𝕎 B`-algebra map `κ : T₀ →ₐ[𝕎 B] 𝕎 b` bijective on `p`-adic completions, to a
bijection `(T₀ →ₐ[𝕎 B] S) ≃ (b →ₐ[B] S ⧸ 𝔡(S))`
(`TauCeti.WittVector.pdReductionAlgHomEquivOfCompletion`).

## Main definitions and results

* `TauCeti.factorialDvdPowQuotientMap`: the induced map `R ⧸ 𝔡(R) →+* S ⧸ 𝔡(S)` with `_mk`,
  `_id`, and `_comp`.
* `TauCeti.WittVector.pdReduction`, `pdReduction_comp_constantCoeff`, `pdReduction_apply`,
  `pdReduction_natural`: reduction of `g : 𝕎 k →+* S` modulo `𝔡(S)`.
* `TauCeti.WittVector.pdReductionEquiv`: `(𝕎 k →+* S) ≃ (k →+* S ⧸ 𝔡(S))`.
* `TauCeti.WittVector.pdReductionAlgHomEquiv`: `(𝕎 b →ₐ[𝕎 B] S) ≃ (b →ₐ[B] S ⧸ 𝔡(S))`.
* `TauCeti.WittVector.pdReductionAlgHomEquivOfCompletion`:
  `(T₀ →ₐ[𝕎 B] S) ≃ (b →ₐ[B] S ⧸ 𝔡(S))` along a completion-bijective map `κ : T₀ →ₐ[𝕎 B] 𝕎 b`.

## Provenance

Adapted and generalized from `New.Variety.pdReduction`,
`New.Variety.bijective_comp_toPdReduction_app`, and `New.Variety.hasCrysComparison_of_witt` in
`src/Lib/PadicComparison/Descent/TestCategory.lean` and
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Ideal

namespace TauCeti

section QuotientMap

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The ring homomorphism `R ⧸ 𝔡(R) →+* S ⧸ 𝔡(S)` induced by `f : R →+* S`. -/
def factorialDvdPowQuotientMap (f : R →+* S) :
    R ⧸ factorialDvdPowIdeal R →+* S ⧸ factorialDvdPowIdeal S :=
  Ideal.quotientMap (factorialDvdPowIdeal S) f (factorialDvdPowIdeal_le_comap f)

@[simp]
theorem factorialDvdPowQuotientMap_mk (f : R →+* S) (x : R) :
    factorialDvdPowQuotientMap f (Ideal.Quotient.mk (factorialDvdPowIdeal R) x) =
      Ideal.Quotient.mk (factorialDvdPowIdeal S) (f x) :=
  by rfl

@[simp]
theorem factorialDvdPowQuotientMap_id :
    factorialDvdPowQuotientMap (RingHom.id R) = RingHom.id (R ⧸ factorialDvdPowIdeal R) := by
  ext x
  rfl

theorem factorialDvdPowQuotientMap_comp (g : S →+* T) (f : R →+* S) :
    factorialDvdPowQuotientMap (g.comp f) =
      (factorialDvdPowQuotientMap g).comp (factorialDvdPowQuotientMap f) := by
  ext x
  rfl

end QuotientMap

namespace WittVector

section RingHom

variable (p : ℕ) [Fact p.Prime] {k S : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  [CommRing S] [IsAdicComplete (Ideal.span {(p : S)}) S]

/-- The reduction modulo `𝔡(S)` of a ring homomorphism `g : 𝕎 k →+* S` into a `p`-adically
complete ring `S`, factoring through `WittVector.constantCoeff : 𝕎 k →+* k`. -/
def pdReduction (g : _root_.WittVector p k →+* S) : k →+* S ⧸ factorialDvdPowIdeal S :=
  RingHom.liftOfSurjective _root_.WittVector.constantCoeff
    (_root_.WittVector.constantCoeff_surjective p)
    ⟨(Ideal.Quotient.mk (factorialDvdPowIdeal S)).comp g, fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp <|
        (_root_.WittVector.mem_span_p_iff_coeff_zero_eq_zero x).mpr (RingHom.mem_ker.mp hx)
      rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, map_natCast, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (span_natCast_le_factorialDvdPowIdeal S p (Ideal.mem_span_singleton_self _)),
        mul_zero]⟩

theorem pdReduction_comp_constantCoeff (g : _root_.WittVector p k →+* S) :
    (pdReduction p g).comp _root_.WittVector.constantCoeff =
      (Ideal.Quotient.mk (factorialDvdPowIdeal S)).comp g :=
  RingHom.liftOfSurjective_comp ..

@[simp]
theorem pdReduction_apply (g : _root_.WittVector p k →+* S) (x : k) :
    pdReduction p g x =
      Ideal.Quotient.mk (factorialDvdPowIdeal S) (g (_root_.WittVector.teichmuller p x)) := by
  have hx : _root_.WittVector.constantCoeff (_root_.WittVector.teichmuller p x) = x := by
    rw [_root_.WittVector.constantCoeff_apply, _root_.WittVector.teichmuller_coeff_zero]
  rw [← RingHom.comp_apply, ← pdReduction_comp_constantCoeff p g, RingHom.comp_apply, hx]

theorem pdReduction_natural {T : Type*} [CommRing T] [IsAdicComplete (Ideal.span {(p : T)}) T]
    (h : S →+* T) (g : _root_.WittVector p k →+* S) :
    (factorialDvdPowQuotientMap h).comp (pdReduction p g) = pdReduction p (h.comp g) := by
  ext x
  simp only [RingHom.comp_apply, pdReduction_apply, factorialDvdPowQuotientMap_mk]

/-- For a perfect ring `k` of characteristic `p` and a `p`-adically complete ring `S`, ring
homomorphisms `𝕎 k →+* S` correspond bijectively to ring homomorphisms `k →+* S ⧸ 𝔡(S)`. -/
def pdReductionEquiv : (_root_.WittVector p k →+* S) ≃ (k →+* S ⧸ factorialDvdPowIdeal S) where
  toFun := pdReduction p
  invFun f := (existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff f).choose
  left_inv g := (existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff
    (pdReduction p g)).unique
      (existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff
        (pdReduction p g)).choose_spec.1
      (pdReduction_comp_constantCoeff p g).symm
  right_inv f := by
    ext x
    have hspec := (existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff f).choose_spec.1
    have h := RingHom.congr_fun hspec (_root_.WittVector.teichmuller p x)
    simpa only [RingHom.comp_apply, pdReduction_apply, _root_.WittVector.constantCoeff_apply,
      _root_.WittVector.teichmuller_coeff_zero] using h

@[simp]
theorem pdReductionEquiv_apply (g : _root_.WittVector p k →+* S) :
    pdReductionEquiv p g = pdReduction p g :=
  by rfl

end RingHom

section AlgHom

variable (p : ℕ) [Fact p.Prime] {B b S : Type*} [CommRing B] [CharP B p] [PerfectRing B p]
  [CommRing b] [CharP b p] [PerfectRing b p] [Algebra B b]
  [Algebra (_root_.WittVector p B) (_root_.WittVector p b)]
  [CommRing S] [IsAdicComplete (Ideal.span {(p : S)}) S]
  [Algebra (_root_.WittVector p B) S] [Algebra B (S ⧸ factorialDvdPowIdeal S)]

/-- Over a perfect `𝔽_p`-algebra `B`, `𝕎 B`-algebra homomorphisms `𝕎 b →ₐ[𝕎 B] S` into a
`p`-adically complete `𝕎 B`-algebra `S` correspond bijectively to `B`-algebra homomorphisms
`b →ₐ[B] S ⧸ 𝔡(S)`. -/
def pdReductionAlgHomEquiv
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      pdReduction p (algebraMap (_root_.WittVector p B) S)) :
    (_root_.WittVector p b →ₐ[_root_.WittVector p B] S) ≃
      (b →ₐ[B] S ⧸ factorialDvdPowIdeal S) where
  toFun g :=
    { pdReduction p g.toRingHom with
      commutes' x := by
        rw [RingHom.toFun_eq_coe, pdReduction_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ← _root_.WittVector.map_teichmuller, ← hmap, g.commutes, hB, pdReduction_apply] }
  invFun f :=
    { (pdReductionEquiv p).symm f.toRingHom with
      commutes' w := by
        have hcomp : ((pdReductionEquiv p).symm f.toRingHom).comp
            (algebraMap (_root_.WittVector p B) (_root_.WittVector p b)) =
            algebraMap (_root_.WittVector p B) S := by
          refine (pdReductionEquiv p).injective ?_
          ext x
          have hf := f.commutes x
          have hspec :=
            (existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff
              f.toRingHom).choose_spec.1
          have h1 := RingHom.congr_fun hspec (_root_.WittVector.teichmuller p (algebraMap B b x))
          simp only [RingHom.comp_apply, _root_.WittVector.constantCoeff_apply,
            _root_.WittVector.teichmuller_coeff_zero, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe] at h1
          simp only [pdReductionEquiv_apply, pdReduction_apply, RingHom.comp_apply, hmap,
            _root_.WittVector.map_teichmuller, hB] at *
          exact h1.trans hf
        exact RingHom.congr_fun hcomp w }
  left_inv g := AlgHom.toRingHom_injective ((pdReductionEquiv p).left_inv g.toRingHom)
  right_inv f := AlgHom.toRingHom_injective ((pdReductionEquiv p).right_inv f.toRingHom)

@[simp]
theorem pdReductionAlgHomEquiv_apply
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      pdReduction p (algebraMap (_root_.WittVector p B) S))
    (g : _root_.WittVector p b →ₐ[_root_.WittVector p B] S) (x : b) :
    pdReductionAlgHomEquiv p hmap hB g x =
      Ideal.Quotient.mk (factorialDvdPowIdeal S) (g (_root_.WittVector.teichmuller p x)) :=
  by exact pdReduction_apply p g.toRingHom x

/-- Along a `𝕎 B`-algebra map `κ : T₀ →ₐ[𝕎 B] 𝕎 b` that induces a bijection on `p`-adic
completions, `𝕎 B`-algebra homomorphisms `T₀ →ₐ[𝕎 B] S` into a `p`-adically complete
`𝕎 B`-algebra `S` correspond bijectively to `B`-algebra homomorphisms `b →ₐ[B] S ⧸ 𝔡(S)`. -/
def pdReductionAlgHomEquivOfCompletion {T₀ : Type*} [CommRing T₀]
    [Algebra (_root_.WittVector p B) T₀]
    [IsAdicComplete (Ideal.span {(p : _root_.WittVector p B)}) S]
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      pdReduction p (algebraMap (_root_.WittVector p B) S))
    (κ : T₀ →ₐ[_root_.WittVector p B] _root_.WittVector p b)
    (hκ : Function.Bijective
      (AdicCompletion.map (Ideal.span {(p : _root_.WittVector p B)}) κ.toLinearMap)) :
    (T₀ →ₐ[_root_.WittVector p B] S) ≃ (b →ₐ[B] S ⧸ factorialDvdPowIdeal S) :=
  (Equiv.ofBijective _ (AdicCompletion.bijective_algHom_comp_of_map_bijective hκ)).symm.trans
    (pdReductionAlgHomEquiv p hmap hB)

end AlgHom

end WittVector

end TauCeti
