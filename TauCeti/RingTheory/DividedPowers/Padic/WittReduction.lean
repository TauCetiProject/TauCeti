/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Bijective
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal

/-!
# Witt reductions modulo `factorialDvdPowIdeal` and representability

For a commutative ring `S`, `TauCeti.factorialDvdPowIdeal S` is the ideal `𝔡(S)` of elements `x`
with `n! ∣ x ^ n` for all `n`. When `S` is `p`-adically complete and `k` is a perfect ring of
characteristic `p`, every ring homomorphism `g : 𝕎 k →+* S` reduces modulo `𝔡(S)` through
`WittVector.constantCoeff` to a ring homomorphism `k →+* S ⧸ 𝔡(S)`
(`TauCeti.WittVector.factorialDvdPowReduction`), giving a bijection
`(𝕎 k →+* S) ≃ (k →+* S ⧸ 𝔡(S))` (`TauCeti.WittVector.factorialDvdPowReductionEquiv`).

Over a perfect `𝔽_p`-algebra `B`, let `b` be a perfect `B`-algebra of characteristic `p` with the
`𝕎 B`-algebra structure on `𝕎 b` induced by `WittVector.map (algebraMap B b)`, and let `S` be a
`p`-adically complete `𝕎 B`-algebra whose `B`-algebra structure on `S ⧸ 𝔡(S)` is the reduction of
`algebraMap (𝕎 B) S`. Then `factorialDvdPowReductionEquiv` refines to a bijection of algebra
homomorphisms `(𝕎 b →ₐ[𝕎 B] S) ≃ (b →ₐ[B] S ⧸ 𝔡(S))`
(`TauCeti.WittVector.factorialDvdPowReductionAlgHomEquiv`) and, along any `𝕎 B`-algebra map
`κ : T₀ →ₐ[𝕎 B] 𝕎 b` bijective on `p`-adic completions, to a bijection
`(T₀ →ₐ[𝕎 B] S) ≃ (b →ₐ[B] S ⧸ 𝔡(S))`
(`TauCeti.WittVector.factorialDvdPowReductionAlgHomEquivOfCompletion`).

## Main definitions and results

* `TauCeti.WittVector.factorialDvdPowReduction`,
  `factorialDvdPowReduction_comp_constantCoeff`, `factorialDvdPowReduction_apply`,
  `quotientMap_comp_factorialDvdPowReduction`, `factorialDvdPowReduction_comp_map`: reduction of
  `g : 𝕎 k →+* S` modulo `𝔡(S)` and its naturality in target and source.
* `TauCeti.WittVector.factorialDvdPowReductionEquiv`, `factorialDvdPowReductionEquiv_apply`,
  `mk_comp_factorialDvdPowReductionEquiv_symm`,
  `mk_factorialDvdPowReductionEquiv_symm_teichmuller`: `(𝕎 k →+* S) ≃ (k →+* S ⧸ 𝔡(S))`.
* `TauCeti.WittVector.factorialDvdPowReductionAlgHomEquiv`,
  `factorialDvdPowReductionAlgHomEquiv_apply`,
  `factorialDvdPowReductionAlgHomEquiv_symm_toRingHom`:
  `(𝕎 b →ₐ[𝕎 B] S) ≃ (b →ₐ[B] S ⧸ 𝔡(S))`.
* `TauCeti.WittVector.factorialDvdPowReductionAlgHomEquivOfCompletion`,
  `factorialDvdPowReductionAlgHomEquivOfCompletion_symm_apply`,
  `factorialDvdPowReductionAlgHomEquivOfCompletion_comp`:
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

namespace TauCeti.WittVector

section RingHom

variable (p : ℕ) [Fact p.Prime] {k S : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  [CommRing S] [IsAdicComplete (Ideal.span {(p : S)}) S]

/-- The reduction modulo `𝔡(S)` of a ring homomorphism `g : 𝕎 k →+* S` into a `p`-adically
complete ring `S`, factoring through `WittVector.constantCoeff : 𝕎 k →+* k`. -/
def factorialDvdPowReduction (g : _root_.WittVector p k →+* S) :
    k →+* S ⧸ factorialDvdPowIdeal S :=
  residueHom (span_natCast_le_factorialDvdPowIdeal S p (Ideal.mem_span_singleton_self _)) g

/-- Precomposing `factorialDvdPowReduction p g` with `WittVector.constantCoeff` recovers `g`
reduced modulo `𝔡(S)`. -/
theorem factorialDvdPowReduction_comp_constantCoeff (g : _root_.WittVector p k →+* S) :
    (factorialDvdPowReduction p g).comp _root_.WittVector.constantCoeff =
      (Ideal.Quotient.mk (factorialDvdPowIdeal S)).comp g :=
  residueHom_comp_constantCoeff _ g

/-- Evaluating `factorialDvdPowReduction p g` at `x : k` agrees with applying `g` to the
Teichmüller representative `[x]` and reducing modulo `𝔡(S)`. -/
@[simp]
theorem factorialDvdPowReduction_apply (g : _root_.WittVector p k →+* S) (x : k) :
    factorialDvdPowReduction p g x =
      Ideal.Quotient.mk (factorialDvdPowIdeal S) (g (_root_.WittVector.teichmuller p x)) :=
  residueHom_apply _ g x

/-- Naturality of `factorialDvdPowReduction` in the target ring along `h : S →+* T`. -/
theorem quotientMap_comp_factorialDvdPowReduction {T : Type*} [CommRing T]
    [IsAdicComplete (Ideal.span {(p : T)}) T]
    (h : S →+* T) (g : _root_.WittVector p k →+* S) :
    (Ideal.quotientMap (factorialDvdPowIdeal T) h (factorialDvdPowIdeal_le_comap h)).comp
        (factorialDvdPowReduction p g) =
      factorialDvdPowReduction p (h.comp g) := by
  ext x
  simp only [RingHom.comp_apply, factorialDvdPowReduction_apply, Ideal.quotientMap_mk]

/-- Naturality of `factorialDvdPowReduction` in the source ring along `φ : k →+* k'`. -/
theorem factorialDvdPowReduction_comp_map {k' : Type*} [CommRing k'] [CharP k' p]
    [PerfectRing k' p] (φ : k →+* k') (g : _root_.WittVector p k' →+* S) :
    factorialDvdPowReduction p (g.comp (_root_.WittVector.map φ)) =
      (factorialDvdPowReduction p g).comp φ := by
  ext x
  simp only [RingHom.comp_apply, factorialDvdPowReduction_apply, _root_.WittVector.map_teichmuller]

/-- For a perfect ring `k` of characteristic `p` and a `p`-adically complete ring `S`, ring
homomorphisms `𝕎 k →+* S` correspond bijectively to ring homomorphisms `k →+* S ⧸ 𝔡(S)`. -/
def factorialDvdPowReductionEquiv :
    (_root_.WittVector p k →+* S) ≃ (k →+* S ⧸ factorialDvdPowIdeal S) where
  toFun := factorialDvdPowReduction p
  invFun f := (existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff f).choose
  left_inv g := (existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff
    (factorialDvdPowReduction p g)).unique
      (existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff
        (factorialDvdPowReduction p g)).choose_spec.left
      (factorialDvdPowReduction_comp_constantCoeff p g).symm
  right_inv f := by
    ext x
    have hspec :=
      (existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff f).choose_spec.left
    have h := RingHom.congr_fun hspec (_root_.WittVector.teichmuller p x)
    simpa only [RingHom.comp_apply, factorialDvdPowReduction_apply,
      _root_.WittVector.constantCoeff_apply, _root_.WittVector.teichmuller_coeff_zero] using h

/-- Evaluating `factorialDvdPowReductionEquiv p` gives `factorialDvdPowReduction p`. -/
@[simp]
theorem factorialDvdPowReductionEquiv_apply (g : _root_.WittVector p k →+* S) :
    factorialDvdPowReductionEquiv p g = factorialDvdPowReduction p g := by rfl

/-- Reducing the unique lift `(factorialDvdPowReductionEquiv p).symm f` modulo `𝔡(S)` recovers
`f.comp WittVector.constantCoeff`. -/
theorem mk_comp_factorialDvdPowReductionEquiv_symm (f : k →+* S ⧸ factorialDvdPowIdeal S) :
    (Ideal.Quotient.mk (factorialDvdPowIdeal S)).comp ((factorialDvdPowReductionEquiv p).symm f) =
      f.comp _root_.WittVector.constantCoeff :=
  (existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff f).choose_spec.left

/-- On a Teichmüller representative `[x]`, the unique lift
`(factorialDvdPowReductionEquiv p).symm f` reduces modulo `𝔡(S)` to `f x`. -/
@[simp]
theorem mk_factorialDvdPowReductionEquiv_symm_teichmuller (f : k →+* S ⧸ factorialDvdPowIdeal S)
    (x : k) :
    Ideal.Quotient.mk (factorialDvdPowIdeal S)
        ((factorialDvdPowReductionEquiv p).symm f (_root_.WittVector.teichmuller p x)) =
      f x := by
  have h := RingHom.congr_fun (mk_comp_factorialDvdPowReductionEquiv_symm p f)
    (_root_.WittVector.teichmuller p x)
  simpa only [RingHom.comp_apply, _root_.WittVector.constantCoeff_apply,
    _root_.WittVector.teichmuller_coeff_zero] using h

end RingHom

section AlgHom

variable (p : ℕ) [Fact p.Prime] {B b S : Type*} [CommRing B] [CharP B p] [PerfectRing B p]
  [CommRing b] [CharP b p] [PerfectRing b p] [Algebra B b]
  [Algebra (_root_.WittVector p B) (_root_.WittVector p b)]
  [CommRing S] [IsAdicComplete (Ideal.span {(p : S)}) S]
  [Algebra (_root_.WittVector p B) S] [Algebra B (S ⧸ factorialDvdPowIdeal S)]

/-- Over a perfect `𝔽_p`-algebra `B`, let `b` be a perfect `B`-algebra of characteristic `p` whose
`𝕎 B`-algebra structure on `𝕎 b` is induced by `WittVector.map (algebraMap B b)`, and let `S` be a
`p`-adically complete `𝕎 B`-algebra whose `B`-algebra structure on `S ⧸ 𝔡(S)` is
`factorialDvdPowReduction p (algebraMap (𝕎 B) S)`. Then `𝕎 B`-algebra homomorphisms
`𝕎 b →ₐ[𝕎 B] S` correspond bijectively to `B`-algebra homomorphisms `b →ₐ[B] S ⧸ 𝔡(S)`. -/
def factorialDvdPowReductionAlgHomEquiv
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      factorialDvdPowReduction p (algebraMap (_root_.WittVector p B) S)) :
    (_root_.WittVector p b →ₐ[_root_.WittVector p B] S) ≃
      (b →ₐ[B] S ⧸ factorialDvdPowIdeal S) where
  toFun g :=
    { factorialDvdPowReduction p g.toRingHom with
      commutes' x := by
        rw [RingHom.toFun_eq_coe, factorialDvdPowReduction_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, ← _root_.WittVector.map_teichmuller, ← hmap, g.commutes, hB,
          factorialDvdPowReduction_apply] }
  invFun f :=
    { (factorialDvdPowReductionEquiv p).symm f.toRingHom with
      commutes' w := by
        have hcomp : ((factorialDvdPowReductionEquiv p).symm f.toRingHom).comp
            (algebraMap (_root_.WittVector p B) (_root_.WittVector p b)) =
            algebraMap (_root_.WittVector p B) S := by
          refine (factorialDvdPowReductionEquiv p).injective ?_
          rw [factorialDvdPowReductionEquiv_apply, factorialDvdPowReductionEquiv_apply, hmap,
            factorialDvdPowReduction_comp_map, ← factorialDvdPowReductionEquiv_apply,
            (factorialDvdPowReductionEquiv p).apply_symm_apply, AlgHom.toRingHom_eq_coe,
            f.comp_algebraMap, hB]
        exact RingHom.congr_fun hcomp w }
  left_inv g :=
    AlgHom.toRingHom_injective ((factorialDvdPowReductionEquiv p).left_inv g.toRingHom)
  right_inv f :=
    AlgHom.toRingHom_injective ((factorialDvdPowReductionEquiv p).right_inv f.toRingHom)

/-- Evaluating `factorialDvdPowReductionAlgHomEquiv p hmap hB g` at `x : b` sends `x` to the class
of `g [x]` modulo `𝔡(S)`. -/
@[simp]
theorem factorialDvdPowReductionAlgHomEquiv_apply
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      factorialDvdPowReduction p (algebraMap (_root_.WittVector p B) S))
    (g : _root_.WittVector p b →ₐ[_root_.WittVector p B] S) (x : b) :
    factorialDvdPowReductionAlgHomEquiv p hmap hB g x =
      Ideal.Quotient.mk (factorialDvdPowIdeal S) (g (_root_.WittVector.teichmuller p x)) := by
  exact factorialDvdPowReduction_apply p g.toRingHom x

/-- The underlying ring homomorphism of the inverse of `factorialDvdPowReductionAlgHomEquiv` is the
inverse of `factorialDvdPowReductionEquiv`. -/
@[simp]
theorem factorialDvdPowReductionAlgHomEquiv_symm_toRingHom
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      factorialDvdPowReduction p (algebraMap (_root_.WittVector p B) S))
    (f : b →ₐ[B] S ⧸ factorialDvdPowIdeal S) :
    (((factorialDvdPowReductionAlgHomEquiv p hmap hB).symm f :
        _root_.WittVector p b →+* S)) =
      (factorialDvdPowReductionEquiv p).symm f.toRingHom := by
  rfl

/-- Over a perfect `𝔽_p`-algebra `B`, let `b` be a perfect `B`-algebra of characteristic `p` whose
`𝕎 B`-algebra structure on `𝕎 b` is induced by `WittVector.map (algebraMap B b)`, and let `S` be a
`p`-adically complete `𝕎 B`-algebra whose `B`-algebra structure on `S ⧸ 𝔡(S)` is
`factorialDvdPowReduction p (algebraMap (𝕎 B) S)`. Along any `𝕎 B`-algebra map
`κ : T₀ →ₐ[𝕎 B] 𝕎 b` bijective on `p`-adic completions, `𝕎 B`-algebra homomorphisms
`T₀ →ₐ[𝕎 B] S` correspond bijectively to `B`-algebra homomorphisms `b →ₐ[B] S ⧸ 𝔡(S)`. -/
def factorialDvdPowReductionAlgHomEquivOfCompletion {T₀ : Type*} [CommRing T₀]
    [Algebra (_root_.WittVector p B) T₀]
    [IsAdicComplete (Ideal.span {(p : _root_.WittVector p B)}) S]
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      factorialDvdPowReduction p (algebraMap (_root_.WittVector p B) S))
    (κ : T₀ →ₐ[_root_.WittVector p B] _root_.WittVector p b)
    (hκ : Function.Bijective
      (AdicCompletion.map (Ideal.span {(p : _root_.WittVector p B)}) κ.toLinearMap)) :
    (T₀ →ₐ[_root_.WittVector p B] S) ≃ (b →ₐ[B] S ⧸ factorialDvdPowIdeal S) :=
  (Equiv.ofBijective _ (AdicCompletion.bijective_algHom_comp_of_map_bijective hκ)).symm.trans
    (factorialDvdPowReductionAlgHomEquiv p hmap hB)

/-- The inverse of `factorialDvdPowReductionAlgHomEquivOfCompletion` lifts `f : b →ₐ[B] S ⧸ 𝔡(S)`
to `𝕎 b →ₐ[𝕎 B] S` and precomposes with `κ : T₀ →ₐ[𝕎 B] 𝕎 b`. -/
@[simp]
theorem factorialDvdPowReductionAlgHomEquivOfCompletion_symm_apply {T₀ : Type*} [CommRing T₀]
    [Algebra (_root_.WittVector p B) T₀]
    [IsAdicComplete (Ideal.span {(p : _root_.WittVector p B)}) S]
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      factorialDvdPowReduction p (algebraMap (_root_.WittVector p B) S))
    (κ : T₀ →ₐ[_root_.WittVector p B] _root_.WittVector p b)
    (hκ : Function.Bijective
      (AdicCompletion.map (Ideal.span {(p : _root_.WittVector p B)}) κ.toLinearMap))
    (f : b →ₐ[B] S ⧸ factorialDvdPowIdeal S) :
    (factorialDvdPowReductionAlgHomEquivOfCompletion p hmap hB κ hκ).symm f =
      ((factorialDvdPowReductionAlgHomEquiv p hmap hB).symm f).comp κ := by
  rfl

/-- Applying `factorialDvdPowReductionAlgHomEquivOfCompletion` to `g.comp κ` recovers
`factorialDvdPowReductionAlgHomEquiv p hmap hB g`. -/
@[simp]
theorem factorialDvdPowReductionAlgHomEquivOfCompletion_comp {T₀ : Type*} [CommRing T₀]
    [Algebra (_root_.WittVector p B) T₀]
    [IsAdicComplete (Ideal.span {(p : _root_.WittVector p B)}) S]
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      factorialDvdPowReduction p (algebraMap (_root_.WittVector p B) S))
    (κ : T₀ →ₐ[_root_.WittVector p B] _root_.WittVector p b)
    (hκ : Function.Bijective
      (AdicCompletion.map (Ideal.span {(p : _root_.WittVector p B)}) κ.toLinearMap))
    (g : _root_.WittVector p b →ₐ[_root_.WittVector p B] S) :
    factorialDvdPowReductionAlgHomEquivOfCompletion p hmap hB κ hκ (g.comp κ) =
      factorialDvdPowReductionAlgHomEquiv p hmap hB g := by
  simp [factorialDvdPowReductionAlgHomEquivOfCompletion]

end AlgHom

end TauCeti.WittVector
