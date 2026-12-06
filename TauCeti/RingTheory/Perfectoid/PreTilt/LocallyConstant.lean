/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.AlgHom

/-!
# Locally constant functions into `ModP` and `PreTilt`

For any commutative ring `S` in which a prime `p` is not a unit, restricting a locally constant
`𝔽_p`-valued function on `Spec S` to `Spec (S/p)` and evaluating via
`PrimeSpectrum.locallyConstantAlgHom` yields a natural ring homomorphism
`TauCeti.PreTilt.locallyConstantToModP : LocallyConstant (PrimeSpectrum S) (ZMod p) →+* ModP S p`.
Because `a ^ p = a` in `ZMod p`, the constant sequence of its values lies in
`Perfection (ModP S p) p = PreTilt S p`, giving a natural ring homomorphism
`TauCeti.PreTilt.locallyConstantToPreTilt :`
`LocallyConstant (PrimeSpectrum S) (ZMod p) →+* PreTilt S p`.

## Main definitions and results

* `TauCeti.PreTilt.locallyConstantToModP` (`locallyConstantToModP_eq`,
  `map_locallyConstantToModP`): canonical ring homomorphism from `ZMod p`-valued locally constant
  functions on `Spec S` to `ModP S p` and its naturality under `ModP.map`.
* `TauCeti.PreTilt.locallyConstantToPreTilt` (`coeff_locallyConstantToPreTilt`,
  `map_locallyConstantToPreTilt`): canonical ring homomorphism from `ZMod p`-valued locally
  constant functions on `Spec S` to `PreTilt S p` and its naturality under `PreTilt.map`.

## Provenance

Adapted and generalized from `New.Variety.locConstToTilt` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.PreTilt

variable {p : ℕ} [hp : Fact p.Prime]

/-- The canonical ring homomorphism from locally constant `ZMod p`-valued functions on `Spec S` to
`ModP S p`, given by restricting to `Spec (ModP S p)` and applying
`PrimeSpectrum.locallyConstantAlgHom`. -/
noncomputable def locallyConstantToModP (S : Type*) [CommRing S] [Fact ¬IsUnit (p : S)] :
    LocallyConstant (PrimeSpectrum S) (ZMod p) →+* ModP S p :=
  let _ : Algebra (ZMod p) (ModP S p) := ZMod.algebra (ModP S p) p
  (PrimeSpectrum.locallyConstantAlgHom (ZMod p) (ModP S p)).toRingHom.comp
    (LocallyConstant.comapRingHom
      ⟨PrimeSpectrum.comap (Ideal.Quotient.mk _), PrimeSpectrum.continuous_comap _⟩)

/-- For any `Algebra (ZMod p) (ModP S p)` instance, `locallyConstantToModP S` agrees with
restricting to `Spec (ModP S p)` and applying `PrimeSpectrum.locallyConstantAlgHom`. -/
theorem locallyConstantToModP_eq (S : Type*) [CommRing S] [Fact ¬IsUnit (p : S)]
    [Algebra (ZMod p) (ModP S p)] (x : LocallyConstant (PrimeSpectrum S) (ZMod p)) :
    locallyConstantToModP (p := p) S x =
      PrimeSpectrum.locallyConstantAlgHom (ZMod p) (ModP S p)
        (x.comap
          ⟨PrimeSpectrum.comap (Ideal.Quotient.mk _), PrimeSpectrum.continuous_comap _⟩) := by
  have hinst : (ZMod.algebra (ModP S p) p) = ‹Algebra (ZMod p) (ModP S p)› :=
    Algebra.algebra_ext _ _ fun a ↦ RingHom.congr_fun (RingHom.ext_zmod _ _) a
  cases hinst
  rfl

/-- Naturality of `locallyConstantToModP` with respect to a ring homomorphism. -/
theorem map_locallyConstantToModP {S T : Type*} [CommRing S] [CommRing T]
    [Fact ¬IsUnit (p : S)] [Fact ¬IsUnit (p : T)] (f : S →+* T)
    (x : LocallyConstant (PrimeSpectrum S) (ZMod p)) :
    ModP.map p f (locallyConstantToModP (p := p) S x) =
      locallyConstantToModP (p := p) T
        (x.comap ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩) := by
  let _ : Algebra (ZMod p) (ModP S p) := ZMod.algebra (ModP S p) p
  let _ : Algebra (ZMod p) (ModP T p) := ZMod.algebra (ModP T p) p
  rw [locallyConstantToModP_eq, locallyConstantToModP_eq]
  have hcomm : (ModP.map p f).comp (algebraMap (ZMod p) (ModP S p)) =
      (algebraMap (ZMod p) (ModP T p)).comp (RingHom.id (ZMod p)) :=
    RingHom.ext_zmod _ _
  rw [PrimeSpectrum.map_locallyConstantAlgHom (RingHom.id (ZMod p)) (ModP.map p f) hcomm]
  congr 1
  ext q
  simp only [LocallyConstant.map_apply, LocallyConstant.coe_comap, Function.comp_apply,
    RingHom.id_apply, ContinuousMap.coe_mk]
  have hmod : PrimeSpectrum.comap (Ideal.Quotient.mk _)
        (PrimeSpectrum.comap (ModP.map p f) q) =
      PrimeSpectrum.comap f (PrimeSpectrum.comap (Ideal.Quotient.mk _) q) := by
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    congr 1
    exact RingHom.ext fun r ↦ ModP.map_mk p f r
  rw [hmod]

/-- The canonical ring homomorphism from locally constant `ZMod p`-valued functions on `Spec S` to
`PreTilt S p = Perfection (ModP S p) p`, sending a function to the constant sequence of its image
under `locallyConstantToModP S`. -/
noncomputable def locallyConstantToPreTilt (S : Type*) [CommRing S] [Fact ¬IsUnit (p : S)] :
    LocallyConstant (PrimeSpectrum S) (ZMod p) →+* PreTilt S p := by
  refine RingHom.codRestrict (RingHom.pi fun _ ↦ locallyConstantToModP (p := p) S)
    (Perfection.subring (ModP S p) p) fun x n ↦ ?_
  simp only [RingHom.pi_apply, ← map_pow]
  congr 1
  ext q
  exact ZMod.pow_card (x q)

/-- Every coordinate of `locallyConstantToPreTilt S x` equals `locallyConstantToModP S x`. -/
@[simp]
theorem coeff_locallyConstantToPreTilt (S : Type*) [CommRing S] [Fact ¬IsUnit (p : S)] (n : ℕ)
    (x : LocallyConstant (PrimeSpectrum S) (ZMod p)) :
    PreTilt.coeff n (locallyConstantToPreTilt (p := p) S x) =
      locallyConstantToModP (p := p) S x := by
  -- `PreTilt.coeff n` projects the `n`-th coordinate of the constant sequence in
  -- `Perfection.subring`.
  rfl

/-- Naturality of `locallyConstantToPreTilt` with respect to a ring homomorphism. -/
theorem map_locallyConstantToPreTilt {S T : Type*} [CommRing S] [CommRing T]
    [Fact ¬IsUnit (p : S)] [Fact ¬IsUnit (p : T)] (f : S →+* T)
    (x : LocallyConstant (PrimeSpectrum S) (ZMod p)) :
    PreTilt.map p f (locallyConstantToPreTilt (p := p) S x) =
      locallyConstantToPreTilt (p := p) T
        (x.comap ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩) := by
  refine PreTilt.ext fun n ↦ ?_
  rw [PreTilt.coeff_map, coeff_locallyConstantToPreTilt, coeff_locallyConstantToPreTilt]
  exact map_locallyConstantToModP f x

end TauCeti.PreTilt
