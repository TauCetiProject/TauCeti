/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Bijective
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal

/-!
# Reduction of algebra maps from Witt vectors modulo `factorialDvdPowIdeal`

Write `𝕎` for the `p`-typical Witt vectors and `𝔡(S)` for `TauCeti.factorialDvdPowIdeal S`,
the ideal of elements `x` such that `n! ∣ x ^ n` for every `n`. Let `B →+* b` be a map of perfect
rings of characteristic `p` and `S` a `p`-adically complete `𝕎 B`-algebra. The structure map
`𝕎 B →+* 𝕎 b` comes from functoriality of Witt vectors (`hmap`), and `B →+* S ⧸ 𝔡(S)` comes
from reducing `𝕎 B →+* S` (`hB`).

* `TauCeti.WittVector.factorialDvdPowReductionAlgHomEquiv` restricts
  `TauCeti.WittVector.factorialDvdPowReductionEquiv` to algebra maps. It sends
  `g : 𝕎 b →ₐ[𝕎 B] S` to the map `b →ₐ[B] S ⧸ 𝔡(S)` given by `x ↦ g [x] mod 𝔡(S)`,
  where `[x]` is the Teichmüller representative.
* `TauCeti.WittVector.factorialDvdPowReductionAlgHomEquivOfCompletion` gives the same
  correspondence with source `T₀` whenever `κ : T₀ →ₐ[𝕎 B] 𝕎 b` induces a bijection on
  `p`-adic completions. The ring `T₀` need not be commutative.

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

open WittVector (teichmuller)

namespace TauCeti.WittVector

variable (p : ℕ) [Fact p.Prime] {B b S : Type*}
  [CommRing B] [CharP B p] [PerfectRing B p]
  [CommRing b] [CharP b p] [PerfectRing b p] [Algebra B b]
  [Algebra (WittVector p B) (WittVector p b)]
  [CommRing S] [IsAdicComplete (Ideal.span {(p : S)}) S]
  [Algebra (WittVector p B) S] [Algebra B (S ⧸ factorialDvdPowIdeal S)]

variable (hmap : algebraMap (WittVector p B) (WittVector p b) = WittVector.map (algebraMap B b))
  (hB : algebraMap B (S ⧸ factorialDvdPowIdeal S) =
    factorialDvdPowReduction p (algebraMap (WittVector p B) S))

section AlgHom

include hmap hB in
/-- The Witt lift of a `B`-algebra map respects the `𝕎 B`-algebra structures. -/
theorem factorialDvdPowReductionEquiv_symm_comp_algebraMap
    (f : b →ₐ[B] S ⧸ factorialDvdPowIdeal S) :
    ((factorialDvdPowReductionEquiv p).symm f.toRingHom).comp
        (algebraMap (WittVector p B) (WittVector p b)) =
      algebraMap (WittVector p B) S := by
  apply (factorialDvdPowReductionEquiv p).injective
  simp only [hmap, factorialDvdPowReductionEquiv_apply, factorialDvdPowReduction_comp_map, ← hB]
  rw [← factorialDvdPowReductionEquiv_apply, Equiv.apply_symm_apply, AlgHom.toRingHom_eq_coe,
    f.comp_algebraMap]

/-- Reduction modulo `𝔡(S)` identifies `𝕎 B`-algebra maps out of `𝕎 b` with `B`-algebra maps
from `b` to `S ⧸ 𝔡(S)`. -/
def factorialDvdPowReductionAlgHomEquiv :
    (WittVector p b →ₐ[WittVector p B] S) ≃ (b →ₐ[B] S ⧸ factorialDvdPowIdeal S) where
  toFun g :=
    have h : (factorialDvdPowReductionEquiv p g.toRingHom).comp (algebraMap B b) =
        algebraMap B (S ⧸ factorialDvdPowIdeal S) := by
      rw [factorialDvdPowReductionEquiv_apply, ← factorialDvdPowReduction_comp_map, ← hmap,
        AlgHom.toRingHom_eq_coe, g.comp_algebraMap, hB]
    { factorialDvdPowReductionEquiv p g.toRingHom with commutes' := RingHom.congr_fun h }
  invFun f :=
    { (factorialDvdPowReductionEquiv p).symm f.toRingHom with
      commutes' :=
        RingHom.congr_fun (factorialDvdPowReductionEquiv_symm_comp_algebraMap p hmap hB f) }
  left_inv g := AlgHom.toRingHom_injective <|
    (factorialDvdPowReductionEquiv p).symm_apply_apply g.toRingHom
  right_inv f := AlgHom.toRingHom_injective <|
    (factorialDvdPowReductionEquiv p).apply_symm_apply f.toRingHom

/-- Reduction evaluates `g` on the Teichmüller representative of `x` and takes its class
modulo `𝔡(S)`. -/
@[simp]
theorem factorialDvdPowReductionAlgHomEquiv_apply
    (g : WittVector p b →ₐ[WittVector p B] S) (x : b) :
    factorialDvdPowReductionAlgHomEquiv p hmap hB g x =
      Ideal.Quotient.mk (factorialDvdPowIdeal S) (g (teichmuller p x)) :=
  (RingHom.congr_fun (factorialDvdPowReductionEquiv_apply p g.toRingHom) x).trans
    (factorialDvdPowReduction_apply p g.toRingHom x)

/-- Forgetting the algebra structure on a lifted map recovers the Witt lift of its ring map. -/
@[simp]
theorem factorialDvdPowReductionAlgHomEquiv_symm_toRingHom
    (f : b →ₐ[B] S ⧸ factorialDvdPowIdeal S) :
    ((factorialDvdPowReductionAlgHomEquiv p hmap hB).symm f : WittVector p b →+* S) =
      (factorialDvdPowReductionEquiv p).symm f.toRingHom := by
  -- The inverse equips the lifted ring map with the proof that it preserves scalars.
  rfl

/-- The lift evaluated at a Teichmüller representative reduces to the original value. -/
@[simp]
theorem mk_factorialDvdPowReductionAlgHomEquiv_symm_teichmuller
    (f : b →ₐ[B] S ⧸ factorialDvdPowIdeal S) (x : b) :
    Ideal.Quotient.mk (factorialDvdPowIdeal S)
        ((factorialDvdPowReductionAlgHomEquiv p hmap hB).symm f (teichmuller p x)) =
      f x := by
  rw [← factorialDvdPowReductionAlgHomEquiv_apply p hmap hB, Equiv.apply_symm_apply]

end AlgHom

section Completion

variable {T₀ : Type*} [Ring T₀] [Algebra (WittVector p B) T₀]
  (κ : T₀ →ₐ[WittVector p B] WittVector p b)
  (hκ : Function.Bijective
    (AdicCompletion.map (Ideal.span {(p : WittVector p B)}) κ.toLinearMap))

/-- If `κ : T₀ →ₐ[𝕎 B] 𝕎 b` is bijective on `p`-adic completions, reduction after extension
along `κ` identifies `𝕎 B`-algebra maps from `T₀` to `S` with `B`-algebra maps from `b` to
`S ⧸ 𝔡(S)`. -/
def factorialDvdPowReductionAlgHomEquivOfCompletion :
    (T₀ →ₐ[WittVector p B] S) ≃ (b →ₐ[B] S ⧸ factorialDvdPowIdeal S) :=
  have : IsAdicComplete (Ideal.span {(p : WittVector p B)}) S := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := S), Ideal.map_span, Set.image_singleton,
      map_natCast]
    infer_instance
  (Equiv.ofBijective _ (AdicCompletion.bijective_algHom_comp_of_map_bijective hκ)).symm.trans
    (factorialDvdPowReductionAlgHomEquiv p hmap hB)

/-- The inverse lifts `f` to a map `𝕎 b →ₐ[𝕎 B] S` and precomposes with `κ`. -/
@[simp]
theorem factorialDvdPowReductionAlgHomEquivOfCompletion_symm_apply
    (f : b →ₐ[B] S ⧸ factorialDvdPowIdeal S) :
    (factorialDvdPowReductionAlgHomEquivOfCompletion p hmap hB κ hκ).symm f =
      ((factorialDvdPowReductionAlgHomEquiv p hmap hB).symm f).comp κ := by
  -- The forward map of the precomposition equivalence is definitionally composition with κ.
  rfl

/-- Reducing a map restricted along `κ` gives the reduction of the original map. -/
@[simp]
theorem factorialDvdPowReductionAlgHomEquivOfCompletion_comp
    (g : WittVector p b →ₐ[WittVector p B] S) :
    factorialDvdPowReductionAlgHomEquivOfCompletion p hmap hB κ hκ (g.comp κ) =
      factorialDvdPowReductionAlgHomEquiv p hmap hB g := by
  rw [← Equiv.eq_symm_apply, factorialDvdPowReductionAlgHomEquivOfCompletion_symm_apply,
    Equiv.symm_apply_apply]

end Completion

end TauCeti.WittVector
