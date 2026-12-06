/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.LocallyConstant
import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Comap
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.LocallyConstant.Comap

/-!
# Locally constant functions and the primitive map on `p`-adic tests

For a `p`-adic test `c : PadicTest p R` with ring `S = c.ProdRing` and generic ring
`T = c.GenericRing = S[1/p]`, the localization map `S → T` is injective
(`TauCeti.PadicTest.algebraMap_genericRing_injective`) and lifts all idempotents
(`TauCeti.PadicTest.surjOn_isIdempotentElem_genericRing`), so pullback along `Spec T → Spec S` is
a bijection on locally constant functions
(`TauCeti.PadicTest.locallyConstant_comap_genericRing_bijective`) and a ring isomorphism for
semiring-valued locally constant functions
(`TauCeti.PadicTest.locallyConstantGenericRingRingEquiv`).

Composing its inverse with `TauCeti.PreTilt.locallyConstantToPreTilt` gives the natural ring
homomorphism
`TauCeti.PadicTest.locallyConstantToTiltRing : LocallyConstant (PrimeSpectrum T) (ZMod p) →+* S♭`.
Extending scalars to `PreTilt R p` via `Algebra.TensorProduct.lift` produces the *primitive map*
`TauCeti.PadicTest.primitiveMap : PreTilt R p ⊗[ZMod p] LC(T) →ₐ[PreTilt R p] S♭`.

## Main definitions and results

* `TauCeti.PadicTest.algebraMap_genericRing_injective`: the localization map
  `algebraMap c.ProdRing c.GenericRing` is injective.
* `TauCeti.PadicTest.surjOn_isIdempotentElem_genericRing`: every idempotent of `c.GenericRing`
  lifts to an idempotent of `c.ProdRing`.
* `TauCeti.PadicTest.locallyConstant_comap_genericRing_bijective` and
  `TauCeti.PadicTest.locallyConstantGenericRingRingEquiv`
  (`locallyConstantGenericRingRingEquiv_apply`,
  `locallyConstantGenericRingRingEquiv_symm_apply_comap`,
  `comap_locallyConstantGenericRingRingEquiv_symm`): pullback along
  `Spec c.GenericRing → Spec c.ProdRing` is a natural bijection and ring isomorphism on locally
  constant functions.
* `TauCeti.PadicTest.locallyConstantToTiltRing` (`coeff_locallyConstantToTiltRing`,
  `map_locallyConstantToTiltRing`): natural ring homomorphism from locally constant
  `ZMod p`-valued functions on `Spec c.GenericRing` to `c.TiltRing`.
* `TauCeti.PadicTest.primitiveMap` (`primitiveMap_tmul`, `tiltAlgHom_primitiveMap`): the natural
  `PreTilt R p`-algebra map `PreTilt R p ⊗[ZMod p] LC(c.GenericRing) →ₐ[PreTilt R p] S♭`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` (`New.Variety.locConstToTilt`,
`New.Variety.primitiveMap`).
-/

public section

universe u

open TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]

/-- The localization map `algebraMap c.ProdRing c.GenericRing` is injective, since `p` is a
non-zero-divisor in `c.ProdRing`. -/
theorem algebraMap_genericRing_injective (c : PadicTest p R) :
    Function.Injective (algebraMap c.ProdRing c.GenericRing) :=
  IsLocalization.injective c.GenericRing
    (Submonoid.powers_le.mpr c.natCast_mem_nonZeroDivisors_prodRing)

/-- Every idempotent of the generic ring `c.GenericRing = c.ProdRing[1/p]` is the image of an
idempotent of `c.ProdRing`. -/
theorem surjOn_isIdempotentElem_genericRing (c : PadicTest p R) :
    Set.SurjOn (algebraMap c.ProdRing c.GenericRing)
      {e | IsIdempotentElem e} {e | IsIdempotentElem e} := by
  intro e he
  classical
  obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hmk⟩ :=
    IsLocalization.surj (Submonoid.powers (p : c.ProdRing)) e
  have hsq : r * r = (p : c.ProdRing) ^ n * r := c.algebraMap_genericRing_injective <| by
    have hmul : algebraMap c.ProdRing c.GenericRing r =
        e * algebraMap c.ProdRing c.GenericRing ((p : c.ProdRing) ^ n) := hmk.symm
    calc algebraMap c.ProdRing c.GenericRing (r * r)
        = (e * e) * (algebraMap c.ProdRing c.GenericRing ((p : c.ProdRing) ^ n) *
            algebraMap c.ProdRing c.GenericRing ((p : c.ProdRing) ^ n)) := by
          rw [map_mul, hmul]; ring
      _ = algebraMap c.ProdRing c.GenericRing ((p : c.ProdRing) ^ n * r) := by
          rw [he.eq, map_mul, hmul]; ring
  let e₀ : c.ProdRing := fun i ↦ if r i = 0 then 0 else 1
  have he₀ : IsIdempotentElem e₀ := funext fun i ↦ by
    dsimp [e₀]; split_ifs <;> simp
  have hre : r = (p : c.ProdRing) ^ n * e₀ := funext fun i ↦ by
    have : IsDomain (c.Cell i) := IsCell.toIsDomain (p := p)
    have hi : r i * (r i - (p : c.Cell i) ^ n) = 0 := by
      have h := congrFun hsq i
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply] at h
      linear_combination h
    dsimp [e₀]
    rcases mul_eq_zero.mp hi with h0 | hpn
    · simp [h0]
    · have hval : r i = (p : c.Cell i) ^ n := sub_eq_zero.mp hpn
      have hne : (p : c.Cell i) ^ n ≠ 0 := pow_ne_zero n (IsCell.p_ne_zero (p := p) (V := c.Cell i))
      simp [hval, hne]
  refine ⟨e₀, he₀, ?_⟩
  have hunit : IsUnit (algebraMap c.ProdRing c.GenericRing ((p : c.ProdRing) ^ n)) :=
    IsLocalization.map_units (M := Submonoid.powers (p : c.ProdRing)) c.GenericRing
      ⟨(p : c.ProdRing) ^ n, n, rfl⟩
  apply hunit.mul_right_cancel
  rw [← map_mul, mul_comm e₀, ← hre, hmk]

/-- Pullback along `Spec c.GenericRing → Spec c.ProdRing` is bijective on locally constant
functions valued in any type `α`. -/
theorem locallyConstant_comap_genericRing_bijective (c : PadicTest p R) (α : Type*) :
    Function.Bijective
      (LocallyConstant.comap
        (⟨PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing),
          PrimeSpectrum.continuous_comap _⟩ :
          C(PrimeSpectrum c.GenericRing, PrimeSpectrum c.ProdRing)) :
        LocallyConstant (PrimeSpectrum c.ProdRing) α →
          LocallyConstant (PrimeSpectrum c.GenericRing) α) := by
  refine ⟨LocallyConstant.comap_injective_of_denseRange _
    (RingHom.denseRange_comap_of_injective _ c.algebraMap_genericRing_injective), ?_⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · intro f
    have : Nontrivial c.GenericRing := c.algebraMap_genericRing_injective.nontrivial
    obtain ⟨m, hm⟩ := Ideal.exists_maximal c.GenericRing
    exact hα.elim (f ⟨m, hm.isPrime⟩)
  · exact PrimeSpectrum.locallyConstant_comap_surjective_of_surjOn_isIdempotentElem _
      c.surjOn_isIdempotentElem_genericRing

/-- The ring isomorphism between semiring-valued locally constant functions on `Spec c.ProdRing`
and on `Spec c.GenericRing`, given by pullback along `algebraMap c.ProdRing c.GenericRing`. -/
noncomputable def locallyConstantGenericRingRingEquiv (c : PadicTest p R) (α : Type*)
    [Semiring α] :
    LocallyConstant (PrimeSpectrum c.ProdRing) α ≃+*
      LocallyConstant (PrimeSpectrum c.GenericRing) α :=
  RingEquiv.ofBijective
    (LocallyConstant.comapRingHom
      ⟨PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing),
        PrimeSpectrum.continuous_comap _⟩)
    (c.locallyConstant_comap_genericRing_bijective α)

@[simp]
theorem locallyConstantGenericRingRingEquiv_apply (c : PadicTest p R) (α : Type*) [Semiring α]
    (f : LocallyConstant (PrimeSpectrum c.ProdRing) α) (q : PrimeSpectrum c.GenericRing) :
    c.locallyConstantGenericRingRingEquiv α f q =
      f (PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing) q) := by
  rfl

@[simp]
theorem locallyConstantGenericRingRingEquiv_symm_apply_comap (c : PadicTest p R) (α : Type*)
    [Semiring α] (x : LocallyConstant (PrimeSpectrum c.GenericRing) α)
    (q : PrimeSpectrum c.GenericRing) :
    (c.locallyConstantGenericRingRingEquiv α).symm x
        (PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing) q) = x q :=
  DFunLike.congr_fun ((c.locallyConstantGenericRingRingEquiv α).apply_symm_apply x) q

/-- Naturality of `(locallyConstantGenericRingRingEquiv α).symm` with respect to a map of
`p`-adic tests. -/
theorem comap_locallyConstantGenericRingRingEquiv_symm {c d : PadicTest p R} (α : Type*)
    [Semiring α] (f : c.ProdRing →ₐ[R] d.ProdRing)
    (x : LocallyConstant (PrimeSpectrum c.GenericRing) α) :
    ((c.locallyConstantGenericRingRingEquiv α).symm x).comap
        ⟨PrimeSpectrum.comap f.toRingHom, PrimeSpectrum.continuous_comap _⟩ =
      (d.locallyConstantGenericRingRingEquiv α).symm
        (x.comap ⟨PrimeSpectrum.comap (genericRingMap (c := c) f).toRingHom,
          PrimeSpectrum.continuous_comap _⟩) := by
  apply (d.locallyConstantGenericRingRingEquiv α).injective
  ext q
  simp only [locallyConstantGenericRingRingEquiv_apply, RingEquiv.apply_symm_apply,
    LocallyConstant.coe_comap, Function.comp_apply, ContinuousMap.coe_mk]
  have hsq : PrimeSpectrum.comap f.toRingHom
        (PrimeSpectrum.comap (algebraMap d.ProdRing d.GenericRing) q) =
      PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing)
        (PrimeSpectrum.comap (genericRingMap (c := c) f).toRingHom q) := by
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    congr 1
    exact RingHom.ext fun r ↦ (genericRingMap_algebraMap (c := c) f r).symm
  rw [hsq, locallyConstantGenericRingRingEquiv_symm_apply_comap]

/-- The natural ring homomorphism from locally constant `ZMod p`-valued functions on
`Spec c.GenericRing` to the tilt `c.TiltRing`. It extends a function to `Spec c.ProdRing` via
`locallyConstantGenericRingRingEquiv` and applies `PreTilt.locallyConstantToPreTilt`. -/
noncomputable def locallyConstantToTiltRing (c : PadicTest p R) :
    LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p) →+* c.TiltRing :=
  (PreTilt.locallyConstantToPreTilt (p := p) c.ProdRing).comp
    (c.locallyConstantGenericRingRingEquiv (ZMod p)).symm.toRingHom

/-- Every coordinate of `c.locallyConstantToTiltRing x` is the evaluation in `ModP c.ProdRing p` of
the extension of `x` to `Spec c.ProdRing`. -/
@[simp]
theorem coeff_locallyConstantToTiltRing (c : PadicTest p R) (n : ℕ)
    (x : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p)) :
    PreTilt.coeff n (c.locallyConstantToTiltRing x) =
      PreTilt.locallyConstantToModP (p := p) c.ProdRing
        ((c.locallyConstantGenericRingRingEquiv (ZMod p)).symm x) :=
  PreTilt.coeff_locallyConstantToPreTilt c.ProdRing n _

/-- Naturality of `locallyConstantToTiltRing` with respect to a map of `p`-adic tests. -/
theorem map_locallyConstantToTiltRing {c d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing)
    (x : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p)) :
    PreTilt.map p f.toRingHom (c.locallyConstantToTiltRing x) =
      d.locallyConstantToTiltRing (x.comap
        ⟨PrimeSpectrum.comap (genericRingMap (c := c) f).toRingHom,
          PrimeSpectrum.continuous_comap _⟩) := by
  simp only [locallyConstantToTiltRing, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, PreTilt.map_locallyConstantToPreTilt,
    comap_locallyConstantGenericRingRingEquiv_symm]

/-- The primitive map `PreTilt R p ⊗[ZMod p] LC(c.GenericRing) →ₐ[PreTilt R p] c.TiltRing`,
extending `c.locallyConstantToTiltRing` by `PreTilt R p`-linearity. -/
noncomputable def primitiveMap [Fact ¬IsUnit (p : R)] [Algebra (ZMod p) (PreTilt R p)]
    (c : PadicTest p R) :
    PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p) →ₐ[PreTilt R p]
      c.TiltRing :=
  let _ : Algebra (ZMod p) c.TiltRing :=
    ((algebraMap (PreTilt R p) c.TiltRing).comp (algebraMap (ZMod p) (PreTilt R p))).toAlgebra
  let _ : IsScalarTower (ZMod p) (PreTilt R p) c.TiltRing :=
    IsScalarTower.of_algebraMap_eq' rfl
  let g : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p) →ₐ[ZMod p] c.TiltRing :=
    { c.locallyConstantToTiltRing with
      commutes' := fun a ↦
        RingHom.congr_fun
          (RingHom.ext_zmod (c.locallyConstantToTiltRing.comp (algebraMap (ZMod p) _))
            (algebraMap (ZMod p) c.TiltRing)) a }
  Algebra.TensorProduct.lift (S := PreTilt R p) (Algebra.ofId (PreTilt R p) c.TiltRing) g
    fun _ _ ↦ .all _ _

@[simp]
theorem primitiveMap_tmul [Fact ¬IsUnit (p : R)] [Algebra (ZMod p) (PreTilt R p)]
    (c : PadicTest p R) (a : PreTilt R p)
    (x : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p)) :
    c.primitiveMap (a ⊗ₜ[ZMod p] x) =
      algebraMap (PreTilt R p) c.TiltRing a * c.locallyConstantToTiltRing x := by
  simp [primitiveMap]

/-- Naturality of `primitiveMap` with respect to a map of `p`-adic tests. -/
theorem tiltAlgHom_primitiveMap [Fact ¬IsUnit (p : R)] [Algebra (ZMod p) (PreTilt R p)]
    {c d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing)
    (z : PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p)) :
    tiltAlgHom (c := c) f (c.primitiveMap z) =
      d.primitiveMap (Algebra.TensorProduct.map (AlgHom.id (ZMod p) (PreTilt R p))
        (LocallyConstant.comapₐ (ZMod p)
          ⟨PrimeSpectrum.comap (genericRingMap (c := c) f).toRingHom,
            PrimeSpectrum.continuous_comap _⟩) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [primitiveMap_tmul, map_mul, AlgHom.commutes, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
    rw [← AlgHom.coe_toRingHom, coe_tiltAlgHom, map_locallyConstantToTiltRing]
    -- `LocallyConstant.comapₐ (ZMod p) φ x` is definitionally `x.comap φ`.
    rfl
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

end TauCeti.PadicTest
