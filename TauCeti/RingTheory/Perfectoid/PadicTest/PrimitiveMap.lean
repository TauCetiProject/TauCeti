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

For a `p`-adic test `c : PadicTest p R` with ring `S = c.ProdRing` and generic ring
`T = c.GenericRing = S[1/p]`, the localization map `S → T` is injective and lifts all idempotents,
so pullback along `Spec T → Spec S` is a bijection on locally constant functions
(`TauCeti.PadicTest.bijective_locallyConstant_comap_genericRing`).

Extending a locally constant `𝔽_p`-valued function on `Spec T` to `Spec S`, restricting to
`Spec (S/p)`, reading it as an element of `S/p` via `PrimeSpectrum.locallyConstantAlgHom`, and
forming its constant sequence of `p`-th roots yields a natural ring homomorphism
`TauCeti.PadicTest.locConstToTiltRing : LocallyConstant (PrimeSpectrum T) (ZMod p) →+* S♭`.
Extending scalars to `PreTilt R p` produces the *primitive map*
`TauCeti.PadicTest.primitiveMapRing : PreTilt R p ⊗[ZMod p] LC(T) →ₐ[PreTilt R p] S♭`.

## Main definitions and results

* `TauCeti.PadicTest.surjOn_isIdempotentElem_genericRing`: every idempotent of `c.GenericRing`
  lifts to an idempotent of `c.ProdRing`.
* `TauCeti.PadicTest.bijective_locallyConstant_comap_genericRing` and
  `TauCeti.PadicTest.locallyConstantGenericRingEquiv`: pullback along
  `Spec c.GenericRing → Spec c.ProdRing` is bijective on locally constant functions.
* `TauCeti.PadicTest.locConstToTiltRing` (`coeff_locConstToTiltRing`,
  `locConstToTiltRing_natural`): natural ring homomorphism from locally constant `ZMod p`-valued
  functions on `Spec c.GenericRing` to `c.TiltRing`.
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
theorem bijective_locallyConstant_comap_genericRing (c : PadicTest p R) (α : Type*) :
    Function.Bijective
      (LocallyConstant.comap
        (⟨PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing),
          PrimeSpectrum.continuous_comap _⟩ :
          C(PrimeSpectrum c.GenericRing, PrimeSpectrum c.ProdRing)) :
        LocallyConstant (PrimeSpectrum c.ProdRing) α →
          LocallyConstant (PrimeSpectrum c.GenericRing) α) := by
  have hinj := IsLocalization.injective c.GenericRing
    (Submonoid.powers_le.mpr c.natCast_mem_nonZeroDivisors_prodRing)
  constructor
  · intro f g hfg
    ext q
    let U : Set (PrimeSpectrum c.ProdRing) := {x | f x = f q ∧ g x = g q}
    have hU : IsClopen U := (f.isLocallyConstant.isClopen_fiber (f q)).inter
      (g.isLocallyConstant.isClopen_fiber (g q))
    let e := PrimeSpectrum.isIdempotentElemEquivClopens.symm ⟨U, hU⟩
    have hU_eq : (PrimeSpectrum.basicOpen e.val : Set (PrimeSpectrum c.ProdRing)) = U :=
      congrArg SetLike.coe (PrimeSpectrum.isIdempotentElemEquivClopens.apply_symm_apply ⟨U, hU⟩)
    have hne : algebraMap c.ProdRing c.GenericRing e.val ≠ 0 := fun h0 ↦ by
      have he0 : e.val = 0 := hinj (h0.trans (map_zero _).symm)
      have hq : q ∈ (PrimeSpectrum.basicOpen e.val : Set (PrimeSpectrum c.ProdRing)) :=
        hU_eq.symm ▸ ⟨rfl, rfl⟩
      rw [he0, PrimeSpectrum.basicOpen_zero] at hq
      exact hq
    have h1_sub_ne : Ideal.span {1 - algebraMap c.ProdRing c.GenericRing e.val} ≠ ⊤ := by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      intro hu
      exact hne (hu.mul_right_eq_zero.mp <| by
        rw [sub_mul, one_mul, (e.property.map (algebraMap c.ProdRing c.GenericRing)).eq, sub_self])
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ h1_sub_ne
    let q' : PrimeSpectrum c.GenericRing := ⟨m, hm_max.isPrime⟩
    have hq'_mem : algebraMap c.ProdRing c.GenericRing e.val ∉ q'.asIdeal := fun hmem ↦
      hm_max.ne_top <| Ideal.eq_top_of_isUnit_mem _ (by
        simpa using q'.asIdeal.add_mem (hm_le (Ideal.subset_span rfl)) hmem) isUnit_one
    have hmem : PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing) q' ∈ U := hU_eq ▸ hq'_mem
    exact hmem.left.symm.trans ((DFunLike.congr_fun hfg q').trans hmem.right)
  · rcases isEmpty_or_nonempty α with hα | hα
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
  Equiv.ofBijective _ (c.bijective_locallyConstant_comap_genericRing α)

@[simp]
theorem locallyConstantGenericRingEquiv_apply (c : PadicTest p R) (α : Type*)
    (f : LocallyConstant (PrimeSpectrum c.ProdRing) α) (q : PrimeSpectrum c.GenericRing) :
    c.locallyConstantGenericRingEquiv α f q =
      f (PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing) q) := by
  rfl

/-- The natural ring homomorphism from locally constant `ZMod p`-valued functions on
`Spec c.GenericRing` to the tilt `c.TiltRing`. It extends a function to `Spec c.ProdRing`,
restricts to `Spec (ModP c.ProdRing p)`, evaluates via `PrimeSpectrum.locallyConstantAlgHom`, and
takes the constant sequence of `p`-th roots in `Perfection (ModP c.ProdRing p) p`. -/
noncomputable def locConstToTiltRing (c : PadicTest p R) :
    LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p) →+* c.TiltRing := by
  let _ : Algebra (ZMod p) (ModP c.ProdRing p) := ZMod.algebra (ModP c.ProdRing p) p
  let e : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p) →+*
      LocallyConstant (PrimeSpectrum c.ProdRing) (ZMod p) :=
    (RingEquiv.ofBijective
      (LocallyConstant.comapRingHom
        ⟨PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing),
          PrimeSpectrum.continuous_comap _⟩)
      (c.bijective_locallyConstant_comap_genericRing (ZMod p))).symm.toRingHom
  let res : LocallyConstant (PrimeSpectrum c.ProdRing) (ZMod p) →+*
      LocallyConstant (PrimeSpectrum (ModP c.ProdRing p)) (ZMod p) :=
    LocallyConstant.comapRingHom
      ⟨PrimeSpectrum.comap (Ideal.Quotient.mk _), PrimeSpectrum.continuous_comap _⟩
  let toModP : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p) →+* ModP c.ProdRing p :=
    (PrimeSpectrum.locallyConstantAlgHom (ZMod p) (ModP c.ProdRing p)).toRingHom.comp
      (res.comp e)
  refine RingHom.codRestrict (RingHom.pi fun _ ↦ toModP)
    (Perfection.subring (ModP c.ProdRing p) p) fun x n ↦ ?_
  simp only [RingHom.pi_apply, ← map_pow]
  congr 1
  ext q
  exact ZMod.pow_card (x q)

/-- Every coordinate of `c.locConstToTiltRing x` is the evaluation in `ModP c.ProdRing p` of the
extension of `x` to `Spec c.ProdRing` restricted to `Spec (ModP c.ProdRing p)`. -/
@[simp]
theorem coeff_locConstToTiltRing (c : PadicTest p R) (n : ℕ)
    (x : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p)) :
    let _ : Algebra (ZMod p) (ModP c.ProdRing p) := ZMod.algebra (ModP c.ProdRing p) p
    PreTilt.coeff n (c.locConstToTiltRing x) =
      PrimeSpectrum.locallyConstantAlgHom (ZMod p) (ModP c.ProdRing p)
        (((c.locallyConstantGenericRingEquiv (ZMod p)).symm x).comap
          ⟨PrimeSpectrum.comap (Ideal.Quotient.mk _), PrimeSpectrum.continuous_comap _⟩) := by
  rfl

/-- Naturality of `locConstToTiltRing` with respect to a map of `p`-adic tests. -/
theorem locConstToTiltRing_natural {c d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing)
    (x : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p)) :
    PreTilt.map p f.toRingHom (c.locConstToTiltRing x) =
      d.locConstToTiltRing (x.comap
        ⟨PrimeSpectrum.comap (genericRingMap (c := c) f).toRingHom,
          PrimeSpectrum.continuous_comap _⟩) := by
  let _ : Algebra (ZMod p) (ModP c.ProdRing p) := ZMod.algebra (ModP c.ProdRing p) p
  let _ : Algebra (ZMod p) (ModP d.ProdRing p) := ZMod.algebra (ModP d.ProdRing p) p
  refine PreTilt.ext fun n ↦ ?_
  rw [PreTilt.coeff_map, coeff_locConstToTiltRing, coeff_locConstToTiltRing]
  have hcomm : (ModP.map p f.toRingHom).comp (algebraMap (ZMod p) (ModP c.ProdRing p)) =
      (algebraMap (ZMod p) (ModP d.ProdRing p)).comp (RingHom.id (ZMod p)) :=
    RingHom.ext_zmod _ _
  rw [PrimeSpectrum.map_locallyConstantAlgHom (RingHom.id (ZMod p)) (ModP.map p f.toRingHom) hcomm]
  congr 1
  have hext : ((c.locallyConstantGenericRingEquiv (ZMod p)).symm x).comap
        ⟨PrimeSpectrum.comap f.toRingHom, PrimeSpectrum.continuous_comap _⟩ =
      (d.locallyConstantGenericRingEquiv (ZMod p)).symm
        (x.comap ⟨PrimeSpectrum.comap (genericRingMap (c := c) f).toRingHom,
          PrimeSpectrum.continuous_comap _⟩) := by
    apply (d.locallyConstantGenericRingEquiv (ZMod p)).injective
    ext q
    simp only [locallyConstantGenericRingEquiv_apply, Equiv.apply_symm_apply,
      LocallyConstant.coe_comap, Function.comp_apply, ContinuousMap.coe_mk]
    have hsq : PrimeSpectrum.comap f.toRingHom
          (PrimeSpectrum.comap (algebraMap d.ProdRing d.GenericRing) q) =
        PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing)
          (PrimeSpectrum.comap (genericRingMap (c := c) f).toRingHom q) := by
      rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
      congr 1
      exact RingHom.ext fun r ↦ (genericRingMap_algebraMap (c := c) f r).symm
    rw [hsq]
    exact DFunLike.congr_fun
      ((c.locallyConstantGenericRingEquiv (ZMod p)).apply_symm_apply x) _
  ext q
  simp only [LocallyConstant.map_apply, LocallyConstant.coe_comap, Function.comp_apply,
    RingHom.id_apply, ContinuousMap.coe_mk]
  have hmod : PrimeSpectrum.comap (Ideal.Quotient.mk _)
        (PrimeSpectrum.comap (ModP.map p f.toRingHom) q) =
      PrimeSpectrum.comap f.toRingHom (PrimeSpectrum.comap (Ideal.Quotient.mk _) q) := by
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    congr 1
    exact RingHom.ext fun r ↦ ModP.map_mk p f.toRingHom r
  rw [hmod]
  exact DFunLike.congr_fun hext _

/-- The primitive map `PreTilt R p ⊗[ZMod p] LC(c.GenericRing) →ₐ[PreTilt R p] c.TiltRing`,
extending `c.locConstToTiltRing` by `PreTilt R p`-linearity. -/
noncomputable def primitiveMapRing [Fact ¬IsUnit (p : R)] [Algebra (ZMod p) (PreTilt R p)]
    (c : PadicTest p R) :
    PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p) →ₐ[PreTilt R p]
      c.TiltRing :=
  let _ : Algebra (ZMod p) c.TiltRing :=
    ((algebraMap (PreTilt R p) c.TiltRing).comp (algebraMap (ZMod p) (PreTilt R p))).toAlgebra
  let _ : IsScalarTower (ZMod p) (PreTilt R p) c.TiltRing :=
    IsScalarTower.of_algebraMap_eq' rfl
  let g : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p) →ₐ[ZMod p] c.TiltRing :=
    { c.locConstToTiltRing with
      commutes' := fun a ↦
        RingHom.congr_fun (RingHom.ext_zmod (c.locConstToTiltRing.comp (algebraMap (ZMod p) _))
          (algebraMap (ZMod p) c.TiltRing)) a }
  let φ : PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p) →ₐ[ZMod p]
      c.TiltRing :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom (ZMod p) (PreTilt R p) c.TiltRing) g
      fun _ _ ↦ Commute.all _ _
  { φ.toRingHom with
    commutes' := fun a ↦ by
      simp [φ, Algebra.TensorProduct.algebraMap_apply] }

@[simp]
theorem primitiveMapRing_tmul [Fact ¬IsUnit (p : R)] [Algebra (ZMod p) (PreTilt R p)]
    (c : PadicTest p R) (a : PreTilt R p)
    (x : LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p)) :
    c.primitiveMapRing (a ⊗ₜ[ZMod p] x) =
      algebraMap (PreTilt R p) c.TiltRing a * c.locConstToTiltRing x := by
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
    exact (RingHom.congr_fun (coe_tiltAlgHom (c := c) f) _).trans (locConstToTiltRing_natural f x)
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

end TauCeti.PadicTest
