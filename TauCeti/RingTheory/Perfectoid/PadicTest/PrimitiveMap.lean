/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.AlgHom
import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Comap

/-!
# Locally constant functions and the primitive map on `p`-adic tests

For any commutative ring `S` in which a prime `p` is not a unit, restricting a locally constant
`𝔽_p`-valued function on `Spec S` to `Spec (S/p)` and reading it via
`PrimeSpectrum.locallyConstantAlgHom` gives a natural ring homomorphism
`TauCeti.PreTilt.locallyConstantToModP : LocallyConstant (PrimeSpectrum S) (ZMod p) →+* ModP S p`,
whose constant sequence of `p`-th roots defines
`TauCeti.PreTilt.locallyConstantToPreTilt :`
`LocallyConstant (PrimeSpectrum S) (ZMod p) →+* PreTilt S p`.

For a `p`-adic test `c : PadicTest p R` with ring `S = c.ProdRing` and generic ring
`T = c.GenericRing = S[1/p]`, the localization map `S → T` is injective and lifts all idempotents,
so pullback along `Spec T → Spec S` is a bijection on locally constant functions
(`TauCeti.PadicTest.locallyConstant_comap_genericRing_bijective`) and a ring isomorphism for
semiring-valued locally constant functions
(`TauCeti.PadicTest.locallyConstantGenericRingRingEquiv`). Composing its inverse with
`locallyConstantToPreTilt` gives the natural ring homomorphism
`TauCeti.PadicTest.locallyConstantToTiltRing : LocallyConstant (PrimeSpectrum T) (ZMod p) →+* S♭`.
Extending scalars to `PreTilt R p` via `Algebra.TensorProduct.lift` produces the *primitive map*
`TauCeti.PadicTest.primitiveMapRing : PreTilt R p ⊗[ZMod p] LC(T) →ₐ[PreTilt R p] S♭`.

## Main definitions and results

* `TauCeti.PreTilt.locallyConstantToModP` (`locallyConstantToModP_eq`,
  `locallyConstantToModP_natural`) and `TauCeti.PreTilt.locallyConstantToPreTilt`
  (`coeff_locallyConstantToPreTilt`, `locallyConstantToPreTilt_natural`): natural ring homomorphisms
  from `LocallyConstant (PrimeSpectrum S) (ZMod p)` to `ModP S p` and `PreTilt S p`.
* `TauCeti.PadicTest.surjOn_isIdempotentElem_genericRing`: every idempotent of `c.GenericRing`
  lifts to an idempotent of `c.ProdRing`.
* `TauCeti.PadicTest.locallyConstant_comap_genericRing_bijective`,
  `TauCeti.PadicTest.locallyConstantGenericRingEquiv`
  (`locallyConstantGenericRingEquiv_symm_apply_comap`), and
  `TauCeti.PadicTest.locallyConstantGenericRingRingEquiv`
  (`locallyConstantGenericRingRingEquiv_symm_apply_comap`,
  `locallyConstantGenericRingRingEquiv_symm_comap`): pullback along
  `Spec c.GenericRing → Spec c.ProdRing` is a natural bijection and ring isomorphism on locally
  constant functions.
* `TauCeti.PadicTest.locallyConstantToTiltRing` (`coeff_locallyConstantToTiltRing`,
  `locallyConstantToTiltRing_natural`): natural ring homomorphism from locally constant
  `ZMod p`-valued functions on `Spec c.GenericRing` to `c.TiltRing`.
* `TauCeti.PadicTest.primitiveMapRing` (`primitiveMapRing_tmul`, `primitiveMapRing_natural`): the
  natural `PreTilt R p`-algebra map `PreTilt R p ⊗[ZMod p] LC(c.GenericRing) →ₐ[PreTilt R p] S♭`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` (`New.Variety.locConstToTilt`,
`New.Variety.primitiveMap`).
-/

public section

universe u

open TensorProduct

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
theorem locallyConstantToModP_natural {S T : Type*} [CommRing S] [CommRing T]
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
theorem locallyConstantToPreTilt_natural {S T : Type*} [CommRing S] [CommRing T]
    [Fact ¬IsUnit (p : S)] [Fact ¬IsUnit (p : T)] (f : S →+* T)
    (x : LocallyConstant (PrimeSpectrum S) (ZMod p)) :
    PreTilt.map p f (locallyConstantToPreTilt (p := p) S x) =
      locallyConstantToPreTilt (p := p) T
        (x.comap ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩) := by
  refine PreTilt.ext fun n ↦ ?_
  rw [PreTilt.coeff_map, coeff_locallyConstantToPreTilt, coeff_locallyConstantToPreTilt]
  exact locallyConstantToModP_natural f x

end TauCeti.PreTilt

namespace TauCeti.PadicTest

variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]

/-- Every idempotent of the generic ring `c.GenericRing = c.ProdRing[1/p]` is the image of an
idempotent of `c.ProdRing`. -/
theorem surjOn_isIdempotentElem_genericRing (c : PadicTest p R) :
    Set.SurjOn (algebraMap c.ProdRing c.GenericRing)
      {e | IsIdempotentElem e} {e | IsIdempotentElem e} := by
  intro e he
  classical
  obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hmk⟩ :=
    IsLocalization.surj (Submonoid.powers (p : c.ProdRing)) e
  have hinj := IsLocalization.injective c.GenericRing
    (Submonoid.powers_le.mpr c.natCast_mem_nonZeroDivisors_prodRing)
  have hsq : r * r = (p : c.ProdRing) ^ n * r := hinj <| by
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
  have hinj := IsLocalization.injective c.GenericRing
    (Submonoid.powers_le.mpr c.natCast_mem_nonZeroDivisors_prodRing)
  refine ⟨PrimeSpectrum.locallyConstant_comap_injective_of_injective _ hinj, ?_⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · intro f
    have : Nontrivial c.GenericRing := hinj.nontrivial
    obtain ⟨m, hm⟩ := Ideal.exists_maximal c.GenericRing
    exact hα.elim (f ⟨m, hm.isPrime⟩)
  · exact PrimeSpectrum.locallyConstant_comap_surjective_of_surjOn_isIdempotentElem _
      c.surjOn_isIdempotentElem_genericRing

/-- The bijection between locally constant functions on `Spec c.ProdRing` and on
`Spec c.GenericRing`, given by pullback along `algebraMap c.ProdRing c.GenericRing`. -/
noncomputable def locallyConstantGenericRingEquiv (c : PadicTest p R) (α : Type*) :
    LocallyConstant (PrimeSpectrum c.ProdRing) α ≃
      LocallyConstant (PrimeSpectrum c.GenericRing) α :=
  Equiv.ofBijective _ (c.locallyConstant_comap_genericRing_bijective α)

@[simp]
theorem locallyConstantGenericRingEquiv_apply (c : PadicTest p R) (α : Type*)
    (f : LocallyConstant (PrimeSpectrum c.ProdRing) α) (q : PrimeSpectrum c.GenericRing) :
    c.locallyConstantGenericRingEquiv α f q =
      f (PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing) q) := by
  rfl

@[simp]
theorem locallyConstantGenericRingEquiv_symm_apply_comap (c : PadicTest p R) (α : Type*)
    (x : LocallyConstant (PrimeSpectrum c.GenericRing) α) (q : PrimeSpectrum c.GenericRing) :
    (c.locallyConstantGenericRingEquiv α).symm x
        (PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing) q) = x q :=
  DFunLike.congr_fun ((c.locallyConstantGenericRingEquiv α).apply_symm_apply x) q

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
theorem locallyConstantGenericRingRingEquiv_symm_comap {c d : PadicTest p R} (α : Type*)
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
theorem locallyConstantToTiltRing_natural {c d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing)
    (x : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p)) :
    PreTilt.map p f.toRingHom (c.locallyConstantToTiltRing x) =
      d.locallyConstantToTiltRing (x.comap
        ⟨PrimeSpectrum.comap (genericRingMap (c := c) f).toRingHom,
          PrimeSpectrum.continuous_comap _⟩) := by
  rw [locallyConstantToTiltRing, locallyConstantToTiltRing, RingHom.comp_apply, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_coe,
    PreTilt.locallyConstantToPreTilt_natural, locallyConstantGenericRingRingEquiv_symm_comap]

/-- The primitive map `PreTilt R p ⊗[ZMod p] LC(c.GenericRing) →ₐ[PreTilt R p] c.TiltRing`,
extending `c.locallyConstantToTiltRing` by `PreTilt R p`-linearity. -/
noncomputable def primitiveMapRing [Fact ¬IsUnit (p : R)] [Algebra (ZMod p) (PreTilt R p)]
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
theorem primitiveMapRing_tmul [Fact ¬IsUnit (p : R)] [Algebra (ZMod p) (PreTilt R p)]
    (c : PadicTest p R) (a : PreTilt R p)
    (x : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p)) :
    c.primitiveMapRing (a ⊗ₜ[ZMod p] x) =
      algebraMap (PreTilt R p) c.TiltRing a * c.locallyConstantToTiltRing x := by
  simp [primitiveMapRing]

/-- Naturality of `primitiveMapRing` with respect to a map of `p`-adic tests. -/
theorem primitiveMapRing_natural [Fact ¬IsUnit (p : R)] [Algebra (ZMod p) (PreTilt R p)]
    {c d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing)
    (z : PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p)) :
    tiltAlgHom (c := c) f (c.primitiveMapRing z) =
      d.primitiveMapRing (Algebra.TensorProduct.map (AlgHom.id (ZMod p) (PreTilt R p))
        (AlgHom.mk' (R := ZMod p)
          (LocallyConstant.comapRingHom
            ⟨PrimeSpectrum.comap (genericRingMap (c := c) f).toRingHom,
              PrimeSpectrum.continuous_comap _⟩)
          (fun _ _ ↦ rfl)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [c.primitiveMapRing_tmul a x, map_mul, AlgHom.commutes (tiltAlgHom (c := c) f) a,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, d.primitiveMapRing_tmul a]
    refine congrArg (algebraMap (PreTilt R p) d.TiltRing a * ·) ?_
    exact (RingHom.congr_fun (coe_tiltAlgHom (c := c) f) _).trans
      (locallyConstantToTiltRing_natural f x)
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

end TauCeti.PadicTest
