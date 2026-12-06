/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.NearZeros
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt

import TauCeti.RingTheory.Perfectoid.PreTilt.NearZeros

/-!
# Near-zero ideals in tilts of `p`-adic tests

For a `p`-adic test `c : PadicTest p R` with generic ring `T = c.GenericRing = c.ProdRing[1/p]`
and tilt `S♭ = c.TiltRing`, and an ideal `I : Ideal c.GenericRing`, we define the tilt near-zero
ideal `TauCeti.PadicTest.tiltNearZeros c I : Ideal c.TiltRing` consisting of all `y ∈ S♭` for
which some `a ∈ I` has `g♭ y = 0` for every morphism of `p`-adic tests `g : c ⟶ d` making
`1 - a` a unit in `d.GenericRing`.

The quotient `S♭ ⧸ c.tiltNearZeros I` is again a perfect ring of characteristic `p`
(`TauCeti.PadicTest.perfectRing_quotient_tiltNearZeros`), and a morphism of `p`-adic tests
`f : c ⟶ d` kills `I` on generic rings if and only if its tilt `f♭` kills `c.tiltNearZeros I`
(`TauCeti.PadicTest.tiltNearZeros_le_ker_iff`). When `R` is integral perfectoid (so tilting is full
and faithful on `PadicTest p R`), this identifies morphisms `f : c ⟶ d` whose generic-fibre map
kills `I` with `(PreTilt R p)`-algebra homomorphisms `S♭ ⧸ c.tiltNearZeros I →ₐ[PreTilt R p] d♭`
(`TauCeti.PadicTest.homTiltQuotientTiltNearZerosEquiv`).

## Main definitions and results

* `TauCeti.PadicTest.tiltNearZeros`, `mem_tiltNearZeros`, `tiltNearZeros_mono`,
  `tiltNearZeros_bot`: the tilt near-zero ideal of `I : Ideal c.GenericRing` and basic properties.
* `TauCeti.PadicTest.tiltNearZeros_le_ker_iff`: `c.tiltNearZeros I ≤ ker (PreTilt.map p f)` iff
  `I ≤ ker (c.genericRingMap f)`.
* `TauCeti.PadicTest.perfectRing_quotient_tiltNearZeros`: `c.TiltRing ⧸ c.tiltNearZeros I` is
  perfect of characteristic `p`.
* `TauCeti.PadicTest.ker_rTensor_mkₐ_tiltNearZeros_le`: right-tensoring the quotient map
  `c.TiltRing →ₐ[PreTilt R p] c.TiltRing ⧸ c.tiltNearZeros I` with a `PreTilt R p`-module `M` has
  kernel contained in the near-zero submodule of the tensored tilt kernels.
* `TauCeti.PadicTest.homTiltQuotientTiltNearZerosEquiv`,
  `homTiltQuotientTiltNearZerosEquiv_symm_apply`,
  `homTiltQuotientTiltNearZerosEquiv_apply_comp_mkₐ`: when `R` is integral perfectoid, maps
  `c.TiltRing ⧸ c.tiltNearZeros I →ₐ[PreTilt R p] d.TiltRing` correspond bijectively to morphisms
  `f : c ⟶ d` whose generic-fibre map kills `I`.

## Provenance

Adapted and generalized from `New.Variety.PadicTest.tiltNearZeros`,
`New.Variety.PadicTest.le_ker_of_tiltNearZeros_le_ker`,
`New.Variety.PadicTest.perfectRing_quotient_tiltNearZeros`,
`New.Variety.PadicTest.mem_nearZeros_of_rTensor_eq_zero`, and `New.Variety.tiltTheory_supp` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

universe u

open CategoryTheory Ideal

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (c : PadicTest p R)

/-- The ideal of `c.TiltRing` consisting of all elements `y` for which some `a ∈ I` has
`PreTilt.map p g.toRingHom y = 0` for every morphism of `p`-adic tests `g : c ⟶ d` making
`1 - a` a unit in `d.GenericRing`. -/
noncomputable def tiltNearZeros (I : Ideal c.GenericRing) : Ideal c.TiltRing :=
  Ideal.nearZeros I (fun g : Σ d : PadicTest p R, c ⟶ d ↦ (c.genericRingMap g.snd).toRingHom)
    (fun g ↦ RingHom.ker (PreTilt.map p g.snd.toRingHom))

@[simp]
theorem mem_tiltNearZeros {I : Ideal c.GenericRing} {y : c.TiltRing} :
    y ∈ c.tiltNearZeros I ↔
      ∃ a ∈ I, ∀ (d : PadicTest p R) (g : c ⟶ d),
        IsUnit (c.genericRingMap g (1 - a)) → PreTilt.map p g.toRingHom y = 0 := by
  simp [tiltNearZeros, Sigma.forall]

/-- `tiltNearZeros` is monotone in the ideal `I`. -/
theorem tiltNearZeros_mono {I J : Ideal c.GenericRing} (hIJ : I ≤ J) :
    c.tiltNearZeros I ≤ c.tiltNearZeros J :=
  Ideal.nearZeros_mono hIJ fun _ ↦ le_rfl

@[simp]
theorem tiltNearZeros_bot : c.tiltNearZeros ⊥ = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro y hy
  obtain ⟨a, ha, hy⟩ := c.mem_tiltNearZeros.mp hy
  have h1 : IsUnit (c.genericRingMap (𝟙 c) (1 - a)) := by
    rw [Ideal.mem_bot.mp ha, sub_zero, map_one]
    exact isUnit_one
  have h0 := hy c (𝟙 c) h1
  have hid : (𝟙 c : c ⟶ c).toRingHom = RingHom.id c.ProdRing := rfl
  rw [hid, PreTilt.map_id] at h0
  exact Ideal.mem_bot.mpr h0

/-- A morphism `f : c ⟶ d` of `p`-adic tests has `c.genericRingMap f` killing `I` if and only if
its tilt `PreTilt.map p f.toRingHom` kills `c.tiltNearZeros I`. -/
theorem tiltNearZeros_le_ker_iff (I : Ideal c.GenericRing) {d : PadicTest p R} (f : c ⟶ d) :
    c.tiltNearZeros I ≤ RingHom.ker (PreTilt.map p f.toRingHom) ↔
      I ≤ RingHom.ker (c.genericRingMap f : c.GenericRing →+* d.GenericRing) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦
    Ideal.nearZeros_le_of_le_ker (i := (⟨d, f⟩ : Σ d : PadicTest p R, c ⟶ d)) hf⟩
  have hsep : IsHausdorff (Ideal.span {(p : d.ProdRing)}) d.ProdRing :=
    (inferInstance : IsAdicComplete (Ideal.span {(p : d.ProdRing)}) d.ProdRing).toIsHausdorff
  exact PreTilt.le_ker_of_nearZeros_le_ker p
    (fun g ↦ RingHom.ext fun x ↦ (c.genericRingMap_algebraMap g.snd x).symm)
    (fun g ↦ g.fst.algebraMap_genericRing_injective)
    (fun r n ↦ IsTestRing.exists_isIdempotentElem_dvd_mul r ((p : c.ProdRing) ^ n))
    (RingHom.ext fun x ↦ (c.genericRingMap_algebraMap f x).symm) hsep hf

/-- The quotient of the tilt `c.TiltRing` by `c.tiltNearZeros I` is a perfect ring of
characteristic `p`. -/
theorem perfectRing_quotient_tiltNearZeros (I : Ideal c.GenericRing) :
    PerfectRing (c.TiltRing ⧸ c.tiltNearZeros I) p := by
  have : ∀ g : Σ d : PadicTest p R, c ⟶ d, IsReduced g.fst.TiltRing := fun g ↦
    isReduced_of_perfectRing (R := g.fst.TiltRing) (p := p)
  exact Ideal.perfectRing_quotient_nearZeros p I
    (fun g : Σ d : PadicTest p R, c ⟶ d ↦ (c.genericRingMap g.snd).toRingHom)
    fun g ↦ Ideal.isRadical_bot.comap (PreTilt.map p g.snd.toRingHom)

section Algebra

variable [Fact ¬IsUnit (p : R)]

/-- Right-tensoring the quotient map `c.TiltRing →ₐ[PreTilt R p] c.TiltRing ⧸ c.tiltNearZeros I`
with any `PreTilt R p`-module `M` has kernel contained in the near-zero submodule of the tensored
tilt kernels. -/
theorem ker_rTensor_mkₐ_tiltNearZeros_le (I : Ideal c.GenericRing) (M : Type*) [AddCommGroup M]
    [Module (PreTilt R p) M] :
    LinearMap.ker ((Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)).toLinearMap.rTensor M) ≤
      Ideal.nearZeros I (fun g : Σ d : PadicTest p R, c ⟶ d ↦ (c.genericRingMap g.snd).toRingHom)
        fun g ↦ LinearMap.ker ((c.tiltAlgHom g.snd).toLinearMap.rTensor M) := by
  have hker : (fun g : Σ d : PadicTest p R, c ⟶ d ↦ RingHom.ker (PreTilt.map p g.snd.toRingHom)) =
      fun g ↦ RingHom.ker (c.tiltAlgHom g.snd).toRingHom :=
    funext fun g ↦ congrArg RingHom.ker (c.coe_tiltAlgHom g.snd).symm
  rw [tiltNearZeros, hker]
  exact Ideal.ker_rTensor_mkₐ_nearZeros_le (k := PreTilt R p) (M := M) I
    (fun g : Σ d : PadicTest p R, c ⟶ d ↦ (c.genericRingMap g.snd).toRingHom)
    (fun g ↦ c.tiltAlgHom g.snd)

/-- When `R` is integral perfectoid, `(PreTilt R p)`-algebra homomorphisms from the perfect
quotient `c.TiltRing ⧸ c.tiltNearZeros I` into `d.TiltRing` correspond bijectively to morphisms
of `p`-adic tests `f : c ⟶ d` whose generic-fibre map kills `I`. -/
noncomputable def homTiltQuotientTiltNearZerosEquiv [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) (d : PadicTest p R) :
    ((c.TiltRing ⧸ c.tiltNearZeros I) →ₐ[PreTilt R p] d.TiltRing) ≃
      { f : c ⟶ d // I ≤ RingHom.ker (c.genericRingMap f : c.GenericRing →+* d.GenericRing) } where
  toFun φ :=
    ⟨(tilt (p := p) (R := R)).preimage
      (CommAlgCat.ofHom (φ.comp (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)))), by
      set f : c ⟶ d := (tilt (p := p) (R := R)).preimage
        (CommAlgCat.ofHom (φ.comp (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I))))
      refine (c.tiltNearZeros_le_ker_iff I f).mp fun y hy ↦ ?_
      have hf : c.tiltAlgHom f = φ.comp (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)) :=
        congrArg CommAlgCat.Hom.hom ((tilt (p := p) (R := R)).map_preimage _)
      have hval : PreTilt.map p f.toRingHom y = c.tiltAlgHom f y :=
        RingHom.congr_fun (c.coe_tiltAlgHom f).symm y
      rw [RingHom.mem_ker, hval, hf, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]⟩
  invFun f :=
    Ideal.Quotient.liftₐ (c.tiltNearZeros I) (c.tiltAlgHom f.val) fun y hy ↦ by
      have hval : c.tiltAlgHom f.val y = PreTilt.map p f.val.toRingHom y :=
        RingHom.congr_fun (c.coe_tiltAlgHom f.val) y
      rw [hval]
      exact (c.tiltNearZeros_le_ker_iff I f.val).mpr f.property hy
  left_inv φ := by
    refine Ideal.Quotient.algHom_ext (PreTilt R p) ?_
    have h : c.tiltAlgHom ((tilt (p := p) (R := R)).preimage
        (CommAlgCat.ofHom (φ.comp (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I))))) =
        φ.comp (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)) :=
      congrArg CommAlgCat.Hom.hom ((tilt (p := p) (R := R)).map_preimage _)
    rw [Ideal.Quotient.liftₐ_comp, h]
  right_inv f := Subtype.ext <| (tilt (p := p) (R := R)).map_injective <|
    ((tilt (p := p) (R := R)).map_preimage _).trans
      (CommAlgCat.hom_ext (Ideal.Quotient.liftₐ_comp _ _ _))

@[simp]
theorem homTiltQuotientTiltNearZerosEquiv_symm_apply [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) {d : PadicTest p R}
    (f : { f : c ⟶ d // I ≤ RingHom.ker (c.genericRingMap f : c.GenericRing →+* d.GenericRing) })
    (x : c.TiltRing) :
    (c.homTiltQuotientTiltNearZerosEquiv I d).symm f (Ideal.Quotient.mk (c.tiltNearZeros I) x) =
      c.tiltAlgHom f.val x := by
  rfl

@[simp]
theorem homTiltQuotientTiltNearZerosEquiv_apply_comp_mkₐ [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) {d : PadicTest p R}
    (φ : (c.TiltRing ⧸ c.tiltNearZeros I) →ₐ[PreTilt R p] d.TiltRing) :
    c.tiltAlgHom (c.homTiltQuotientTiltNearZerosEquiv I d φ).val =
      φ.comp (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)) :=
  congrArg CommAlgCat.Hom.hom ((tilt (p := p) (R := R)).map_preimage _)

end Algebra

end TauCeti.PadicTest
