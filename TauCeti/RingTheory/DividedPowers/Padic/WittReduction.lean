/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Bijective
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal

/-!
# Algebra-homomorphism Witt reductions modulo `factorialDvdPowIdeal` and representability

Over a perfect `𝔽_p`-algebra `B`, let `b` be a perfect `B`-algebra of characteristic `p` with the
`𝕎 B`-algebra structure on `𝕎 b` induced by `WittVector.map (algebraMap B b)`, and let `S` be a
`p`-adically complete `𝕎 B`-algebra whose `B`-algebra structure on `S ⧸ 𝔡(S)` is the reduction
`TauCeti.WittVector.factorialDvdPowReduction p (algebraMap (𝕎 B) S)`. Then
`TauCeti.WittVector.factorialDvdPowReductionEquiv` refines to a bijection of algebra homomorphisms
`(𝕎 b →ₐ[𝕎 B] S) ≃ (b →ₐ[B] S ⧸ 𝔡(S))`
(`TauCeti.WittVector.factorialDvdPowReductionAlgHomEquiv`) and, along any `𝕎 B`-algebra map
`κ : T₀ →ₐ[𝕎 B] 𝕎 b` bijective on `p`-adic completions, to a bijection
`(T₀ →ₐ[𝕎 B] S) ≃ (b →ₐ[B] S ⧸ 𝔡(S))`
(`TauCeti.WittVector.factorialDvdPowReductionAlgHomEquivOfCompletion`).

## Main definitions and results

* `TauCeti.WittVector.factorialDvdPowReductionEquiv_symm_comp_algebraMap`: compatibility of the
  lifted ring homomorphism `(factorialDvdPowReductionEquiv p).symm f.toRingHom` with
  `algebraMap (𝕎 B) (𝕎 b)`.
* `TauCeti.WittVector.factorialDvdPowReductionAlgHomEquiv`,
  `factorialDvdPowReductionAlgHomEquiv_apply`,
  `factorialDvdPowReductionAlgHomEquiv_symm_toRingHom`,
  `mk_factorialDvdPowReductionAlgHomEquiv_symm_teichmuller`:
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

section AlgHom

variable (p : ℕ) [Fact p.Prime] {B b S : Type*} [CommRing B] [CharP B p] [PerfectRing B p]
  [CommRing b] [CharP b p] [PerfectRing b p] [Algebra B b]
  [Algebra (_root_.WittVector p B) (_root_.WittVector p b)]
  [CommRing S] [IsAdicComplete (Ideal.span {(p : S)}) S]
  [Algebra (_root_.WittVector p B) S] [Algebra B (S ⧸ factorialDvdPowIdeal S)]

/-- The lifted ring homomorphism `(factorialDvdPowReductionEquiv p).symm f.toRingHom` of a
`B`-algebra map `f : b →ₐ[B] S ⧸ 𝔡(S)` intertwines `algebraMap (𝕎 B) (𝕎 b)` and
`algebraMap (𝕎 B) S`. -/
theorem factorialDvdPowReductionEquiv_symm_comp_algebraMap
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      factorialDvdPowReduction p (algebraMap (_root_.WittVector p B) S))
    (f : b →ₐ[B] S ⧸ factorialDvdPowIdeal S) :
    ((factorialDvdPowReductionEquiv p).symm f.toRingHom).comp
        (algebraMap (_root_.WittVector p B) (_root_.WittVector p b)) =
      algebraMap (_root_.WittVector p B) S := by
  refine (factorialDvdPowReductionEquiv p).injective ?_
  have hlift := (factorialDvdPowReductionEquiv p).apply_symm_apply f.toRingHom
  rw [factorialDvdPowReductionEquiv_apply, AlgHom.toRingHom_eq_coe] at hlift
  simp [hmap, factorialDvdPowReduction_comp_map, hlift, f.comp_algebraMap, hB]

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
        simp only [RingHom.toFun_eq_coe, factorialDvdPowReduction_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, hB]
        rw [← _root_.WittVector.map_teichmuller, ← hmap, g.commutes] }
  invFun f :=
    { (factorialDvdPowReductionEquiv p).symm f.toRingHom with
      commutes' w :=
        RingHom.congr_fun (factorialDvdPowReductionEquiv_symm_comp_algebraMap p hmap hB f) w }
  left_inv g := AlgHom.toRingHom_injective <| by
    simpa using (factorialDvdPowReductionEquiv p).symm_apply_apply g.toRingHom
  right_inv f := by
    ext x
    simp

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

/-- On a Teichmüller representative `[x]`, the unique `𝕎 B`-algebra lift
`(factorialDvdPowReductionAlgHomEquiv p hmap hB).symm f` reduces modulo `𝔡(S)` to `f x`. -/
@[simp]
theorem mk_factorialDvdPowReductionAlgHomEquiv_symm_teichmuller
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      factorialDvdPowReduction p (algebraMap (_root_.WittVector p B) S))
    (f : b →ₐ[B] S ⧸ factorialDvdPowIdeal S) (x : b) :
    Ideal.Quotient.mk (factorialDvdPowIdeal S)
        ((factorialDvdPowReductionAlgHomEquiv p hmap hB).symm f
          (_root_.WittVector.teichmuller p x)) =
      f x :=
  mk_factorialDvdPowReductionEquiv_symm_teichmuller p f.toRingHom x

/-- Over a perfect `𝔽_p`-algebra `B`, let `b` be a perfect `B`-algebra of characteristic `p` whose
`𝕎 B`-algebra structure on `𝕎 b` is induced by `WittVector.map (algebraMap B b)`, and let `S` be a
`p`-adically complete `𝕎 B`-algebra whose `B`-algebra structure on `S ⧸ 𝔡(S)` is
`factorialDvdPowReduction p (algebraMap (𝕎 B) S)`. Along any `𝕎 B`-algebra map
`κ : T₀ →ₐ[𝕎 B] 𝕎 b` bijective on `p`-adic completions, `𝕎 B`-algebra homomorphisms
`T₀ →ₐ[𝕎 B] S` correspond bijectively to `B`-algebra homomorphisms `b →ₐ[B] S ⧸ 𝔡(S)`. -/
def factorialDvdPowReductionAlgHomEquivOfCompletion {T₀ : Type*} [CommRing T₀]
    [Algebra (_root_.WittVector p B) T₀]
    (hmap : algebraMap (_root_.WittVector p B) (_root_.WittVector p b) =
      _root_.WittVector.map (algebraMap B b))
    (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
      factorialDvdPowReduction p (algebraMap (_root_.WittVector p B) S))
    (κ : T₀ →ₐ[_root_.WittVector p B] _root_.WittVector p b)
    (hκ : Function.Bijective
      (AdicCompletion.map (Ideal.span {(p : _root_.WittVector p B)}) κ.toLinearMap)) :
    (T₀ →ₐ[_root_.WittVector p B] S) ≃ (b →ₐ[B] S ⧸ factorialDvdPowIdeal S) :=
  have : IsAdicComplete (Ideal.span {(p : _root_.WittVector p B)}) S := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := S), Ideal.map_span, Set.image_singleton,
      map_natCast]
    infer_instance
  (Equiv.ofBijective _ (AdicCompletion.bijective_algHom_comp_of_map_bijective hκ)).symm.trans
    (factorialDvdPowReductionAlgHomEquiv p hmap hB)

/-- The inverse of `factorialDvdPowReductionAlgHomEquivOfCompletion` lifts `f : b →ₐ[B] S ⧸ 𝔡(S)`
to `𝕎 b →ₐ[𝕎 B] S` and precomposes with `κ : T₀ →ₐ[𝕎 B] 𝕎 b`. -/
@[simp]
theorem factorialDvdPowReductionAlgHomEquivOfCompletion_symm_apply {T₀ : Type*} [CommRing T₀]
    [Algebra (_root_.WittVector p B) T₀]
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
