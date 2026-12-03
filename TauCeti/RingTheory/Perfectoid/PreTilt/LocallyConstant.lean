/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic

import TauCeti.RingTheory.Idempotents.Combination

/-!
# Locally constant `𝔽_p`-valued functions into the tilt

For a prime `p` and a commutative ring `A` in which `p` is not a unit, each locally constant
function `f : Spec (A ⧸ p) → 𝔽_p` yields a complete orthogonal family of fibre idempotents
`eₐ ∈ A ⧸ p` (`PrimeSpectrum.fiberIdempotent`). Sending `f` to `∑ a, (a : A ⧸ p) * eₐ` gives a
natural injective ring homomorphism `ModP.ofLocallyConstant A p` whose image is fixed by Frobenius
(`a ^ p = a` in `ZMod p`). Passing to constant sequences yields natural ring homomorphisms
`PreTilt.ofLocallyConstantModP A p` and `PreTilt.ofLocallyConstant A p` into the tilt `PreTilt A p`.

## Main definitions and results

* `ModP.ofLocallyConstant`, `ModP.ofLocallyConstant_apply`, `ModP.ofLocallyConstant_pow_prime`,
  `ModP.map_ofLocallyConstant`, `ModP.algebraMap_residueField_ofLocallyConstant`,
  `ModP.ofLocallyConstant_injective`: the canonical Frobenius-fixed, natural, injective ring
  homomorphism `LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p) →+* ModP A p`.
* `PreTilt.ofLocallyConstantModP`, `PreTilt.coeff_ofLocallyConstantModP`,
  `PreTilt.ofLocallyConstantModP_pow_prime`, `PreTilt.map_ofLocallyConstantModP`,
  `PreTilt.ofLocallyConstantModP_injective`: the constant-sequence lift to `PreTilt A p`.
* `PreTilt.ofLocallyConstant`, `PreTilt.ofLocallyConstant_apply`,
  `PreTilt.ofLocallyConstant_pow_prime`, `PreTilt.map_ofLocallyConstant`: restriction along
  `Spec (A ⧸ p) → Spec A` composed with `PreTilt.ofLocallyConstantModP`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` (declaration
  `New.Variety.locConstToTilt`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open Ideal PrimeSpectrum

variable {A B : Type*} [CommRing A] [CommRing B]

namespace ModP

variable (A) (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- The canonical ring homomorphism sending a locally constant `ZMod p`-valued function `f` on
`Spec (ModP A p)` to `∑ a : ZMod p, (a : ModP A p) * eₐ`, where `eₐ` is the fibre idempotent of `f`
at `a`. -/
noncomputable def ofLocallyConstant :
    LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p) →+* ModP A p :=
  let ι : ZMod p →+* ModP A p := ZMod.castHom (dvd_refl p) (ModP A p)
  have h_op (f g : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p))
      (op : ZMod p → ZMod p → ZMod p) :
      ∑ c : ZMod p, ι c * fiberIdempotent (f.isLocallyConstant.comp₂ g.isLocallyConstant op) c =
        ∑ x : ZMod p × ZMod p, ι (op x.fst x.snd) *
          (fiberIdempotent f.isLocallyConstant x.fst *
            fiberIdempotent g.isLocallyConstant x.snd) := by
    let ef := fiberIdempotent f.isLocallyConstant
    let eg := fiberIdempotent g.isLocallyConstant
    have h_fiber (c : ZMod p) :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p × ZMod p ↦ op x.fst x.snd = c),
          ef x.fst * eg x.snd =
        fiberIdempotent (f.isLocallyConstant.comp₂ g.isLocallyConstant op) c := by
      let s := Finset.univ.filter (fun x : ZMod p × ZMod p ↦ op x.fst x.snd = c)
      have h_orth : OrthogonalIdempotents (fun x : s ↦ ef x.val.fst * eg x.val.snd) := by
        refine ⟨fun x ↦ (isIdempotentElem_fiberIdempotent _ _).mul
          (isIdempotentElem_fiberIdempotent _ _), fun x y hxy ↦ ?_⟩
        dsimp only
        have hmul : ef x.val.fst * eg x.val.snd * (ef y.val.fst * eg y.val.snd) =
            (ef x.val.fst * ef y.val.fst) * (eg x.val.snd * eg y.val.snd) := by ring
        rw [hmul]
        by_cases h1 : x.val.fst = y.val.fst
        · rw [fiberIdempotent_mul_fiberIdempotent_of_ne _
            (fun h2 ↦ hxy (Subtype.ext (Prod.ext h1 h2))), mul_zero]
        · rw [fiberIdempotent_mul_fiberIdempotent_of_ne _ h1, zero_mul]
      have h_idem : IsIdempotentElem (∑ x ∈ s, ef x.fst * eg x.snd) := by
        have h := h_orth.isIdempotentElem_sum (s := Finset.univ)
        rwa [Finset.univ_eq_attach, Finset.sum_attach s (fun x ↦ ef x.fst * eg x.snd)] at h
      rw [eq_fiberIdempotent_iff _ h_idem]
      ext q
      simp only [SetLike.mem_coe, mem_basicOpen, Set.mem_preimage, Set.mem_singleton_iff,
        LocallyConstant.toFun_eq_coe]
      have h_ne {x : ZMod p × ZMod p} (hx : x ≠ (f q, g q)) : ef x.fst * eg x.snd ∈ q.asIdeal := by
        by_cases h1 : f q = x.fst
        · exact q.asIdeal.mul_mem_left _ ((fiberIdempotent_mem_iff _).mpr
            fun h2 ↦ hx (Prod.ext h1.symm h2.symm))
        · exact q.asIdeal.mul_mem_right _ ((fiberIdempotent_mem_iff _).mpr h1)
      refine ⟨fun hq ↦ by_contra fun hne ↦ hq (q.asIdeal.sum_mem fun x hx ↦ h_ne ?_),
        fun hq h_in ↦ ?_⟩
      · rintro rfl; exact hne (Finset.mem_filter.mp hx).right
      · rw [← Finset.add_sum_erase _ _ (by simp [s, hq] : (f q, g q) ∈ s)] at h_in
        have h_rest : ∑ x ∈ s.erase (f q, g q), ef x.fst * eg x.snd ∈ q.asIdeal :=
          q.asIdeal.sum_mem fun x hx ↦ h_ne (Finset.ne_of_mem_erase hx)
        rcases q.isPrime.mem_or_mem (by simpa using q.asIdeal.sub_mem h_in h_rest) with h1 | h2
        · exact (fiberIdempotent_mem_iff _).mp h1 rfl
        · exact (fiberIdempotent_mem_iff _).mp h2 rfl
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p × ZMod p ↦ op x.fst x.snd)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← h_fiber c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).right]
  { toFun f := ∑ a : ZMod p, ι a * fiberIdempotent f.isLocallyConstant a
    map_one' := by
      rw [Finset.sum_eq_single (1 : ZMod p)
        (fun a _ ha ↦ by rw [(fiberIdempotent_eq_zero_iff _).mpr (fun ⟨_, h⟩ ↦ ha h.symm),
          mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h), map_one, one_mul, fiberIdempotent_eq_one_iff]
      intro _; rfl
    map_zero' := by
      rw [Finset.sum_eq_single (0 : ZMod p)
        (fun a _ ha ↦ by rw [(fiberIdempotent_eq_zero_iff _).mpr (fun ⟨_, h⟩ ↦ ha h.symm),
          mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h), map_zero, zero_mul]
    map_add' f g := by
      have hsum (h : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
          ∑ a : ZMod p, fiberIdempotent h.isLocallyConstant a = 1 := by
        simpa using (completeOrthogonalIdempotents_fiberIdempotent h.isLocallyConstant
          (s := Finset.univ) (by simp)).complete
      rw [h_op f g (· + ·)]
      simp_rw [map_add, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
      have h1 : ∑ a : ZMod p, ∑ b : ZMod p, ι a * (fiberIdempotent f.isLocallyConstant a *
          fiberIdempotent g.isLocallyConstant b) =
          (∑ a : ZMod p, ι a * fiberIdempotent f.isLocallyConstant a) *
            ∑ b : ZMod p, fiberIdempotent g.isLocallyConstant b := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      have h2 : ∑ a : ZMod p, ∑ b : ZMod p, ι b * (fiberIdempotent f.isLocallyConstant a *
          fiberIdempotent g.isLocallyConstant b) =
          (∑ a : ZMod p, fiberIdempotent f.isLocallyConstant a) *
            ∑ b : ZMod p, ι b * fiberIdempotent g.isLocallyConstant b := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; congr 1; ext a; congr 1; ext b; ring
      rw [h1, h2, hsum f, hsum g, mul_one, one_mul]
    map_mul' f g := by
      rw [h_op f g (· * ·)]
      simp_rw [map_mul, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }

variable {A p}

theorem ofLocallyConstant_apply (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
    ofLocallyConstant A p f =
      ∑ a : ZMod p, ZMod.castHom (dvd_refl p) (ModP A p) a *
        fiberIdempotent f.isLocallyConstant a := by
  simp only [ofLocallyConstant, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]

/-- Every element in the image of `ModP.ofLocallyConstant A p` is fixed by Frobenius `x ↦ x ^ p`. -/
@[simp]
theorem ofLocallyConstant_pow_prime (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
    ofLocallyConstant A p f ^ p = ofLocallyConstant A p f := by
  have h_orth := completeOrthogonalIdempotents_fiberIdempotent f.isLocallyConstant
    (s := Finset.univ) (by simp)
  have hpow : (∑ a : ZMod p, ZMod.castHom (dvd_refl p) (ModP A p) a *
        fiberIdempotent f.isLocallyConstant a) ^ p =
      ∑ a : ZMod p, ZMod.castHom (dvd_refl p) (ModP A p) a ^ p *
        fiberIdempotent f.isLocallyConstant a := by
    simpa [Finset.univ_eq_attach] using h_orth.sum_mul_pow
      (fun a : (Finset.univ : Finset (ZMod p)) ↦ ZMod.castHom (dvd_refl p) (ModP A p) a.val) p
  rw [ofLocallyConstant_apply, hpow]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [← map_pow, ZMod.pow_card]

/-- Naturality of `ModP.ofLocallyConstant` under ring homomorphisms. -/
theorem map_ofLocallyConstant [Fact ¬IsUnit (p : B)] (φ : A →+* B)
    (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
    ModP.map p φ (ofLocallyConstant A p f) =
      ofLocallyConstant B p (f.comap ⟨comap (ModP.map p φ), continuous_comap _⟩) := by
  have hcast (a : ZMod p) :
      ModP.map p φ (ZMod.castHom (dvd_refl p) (ModP A p) a) =
        ZMod.castHom (dvd_refl p) (ModP B p) a :=
    DFunLike.congr_fun (Subsingleton.elim ((ModP.map p φ).comp (ZMod.castHom (dvd_refl p) _))
      (ZMod.castHom (dvd_refl p) _)) a
  simp only [ofLocallyConstant_apply, map_sum, map_mul, map_fiberIdempotent_comap, hcast]

/-- Evaluating `ModP.ofLocallyConstant A p f` in the residue field at a prime `q` recovers `f q`. -/
theorem algebraMap_residueField_ofLocallyConstant
    (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) (q : PrimeSpectrum (ModP A p)) :
    algebraMap (ModP A p) q.asIdeal.ResidueField (ofLocallyConstant A p f) =
      algebraMap (ModP A p) q.asIdeal.ResidueField
        (ZMod.castHom (dvd_refl p) (ModP A p) (f q)) := by
  rw [ofLocallyConstant_apply, algebraMap_residueField_sum_mul_fiberIdempotent]; rfl

/-- `ModP.ofLocallyConstant A p` is injective. -/
theorem ofLocallyConstant_injective : Function.Injective (ofLocallyConstant A p) := by
  intro f g hfg; ext q
  have hq := congrArg (algebraMap (ModP A p) q.asIdeal.ResidueField) hfg
  rw [algebraMap_residueField_ofLocallyConstant, algebraMap_residueField_ofLocallyConstant] at hq
  exact ((algebraMap (ModP A p) q.asIdeal.ResidueField).comp
    (ZMod.castHom (dvd_refl p) (ModP A p))).injective hq

end ModP

namespace PreTilt

variable (A) (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- The canonical ring homomorphism from locally constant `ZMod p`-valued functions on
`Spec (ModP A p)` into `PreTilt A p`, sending `f` to the constant sequence at
`ModP.ofLocallyConstant A p f`. -/
noncomputable def ofLocallyConstantModP :
    LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p) →+* PreTilt A p :=
  let val (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) : PreTilt A p :=
    equivPerfection.symm ⟨fun _ ↦ ModP.ofLocallyConstant A p f,
      fun _ ↦ ModP.ofLocallyConstant_pow_prime f⟩
  have hval (f) (n : ℕ) : coeff n (val f) = ModP.ofLocallyConstant A p f :=
    (coeff_equivPerfection_symm _ n).trans (Perfection.coeff_mk _ _ n)
  { toFun := val
    map_one' := ext fun n ↦ by rw [hval, map_one, map_one]
    map_mul' f g := ext fun n ↦ by rw [hval, map_mul, map_mul, hval, hval]
    map_zero' := ext fun n ↦ by rw [hval, map_zero, map_zero]
    map_add' f g := ext fun n ↦ by rw [hval, map_add, map_add, hval, hval] }

variable {A p}

/-- Every coordinate of `PreTilt.ofLocallyConstantModP A p f` equals
`ModP.ofLocallyConstant A p f`. -/
@[simp]
theorem coeff_ofLocallyConstantModP (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p))
    (n : ℕ) :
    coeff n (ofLocallyConstantModP A p f) = ModP.ofLocallyConstant A p f :=
  (coeff_equivPerfection_symm _ n).trans (Perfection.coeff_mk _ _ n)

/-- Every element in the image of `PreTilt.ofLocallyConstantModP A p` is fixed by Frobenius. -/
@[simp]
theorem ofLocallyConstantModP_pow_prime (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
    ofLocallyConstantModP A p f ^ p = ofLocallyConstantModP A p f :=
  ext fun n ↦ by rw [map_pow, coeff_ofLocallyConstantModP, ModP.ofLocallyConstant_pow_prime]

/-- Naturality of `PreTilt.ofLocallyConstantModP` under ring homomorphisms. -/
theorem map_ofLocallyConstantModP [Fact ¬IsUnit (p : B)] (φ : A →+* B)
    (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
    PreTilt.map p φ (ofLocallyConstantModP A p f) =
      ofLocallyConstantModP B p (f.comap ⟨comap (ModP.map p φ), continuous_comap _⟩) :=
  ext fun n ↦ by simp [ModP.map_ofLocallyConstant]

/-- `PreTilt.ofLocallyConstantModP A p` is injective. -/
theorem ofLocallyConstantModP_injective : Function.Injective (ofLocallyConstantModP A p) :=
  fun _ _ hfg ↦ ModP.ofLocallyConstant_injective <| by simpa using congrArg (coeff 0) hfg

variable (A p) in
/-- The canonical ring homomorphism from locally constant `ZMod p`-valued functions on `Spec A`
into `PreTilt A p`, obtained by restricting to `Spec (ModP A p)`. -/
noncomputable def ofLocallyConstant :
    LocallyConstant (PrimeSpectrum A) (ZMod p) →+* PreTilt A p :=
  (ofLocallyConstantModP A p).comp
    (LocallyConstant.comapRingHom
      ⟨comap (Ideal.Quotient.mk (span {(p : A)})), continuous_comap _⟩)

theorem ofLocallyConstant_apply (f : LocallyConstant (PrimeSpectrum A) (ZMod p)) :
    ofLocallyConstant A p f =
      ofLocallyConstantModP A p
        (f.comap ⟨comap (Ideal.Quotient.mk (span {(p : A)})), continuous_comap _⟩) := by
  rfl

/-- Every element in the image of `PreTilt.ofLocallyConstant A p` is fixed by Frobenius. -/
@[simp]
theorem ofLocallyConstant_pow_prime (f : LocallyConstant (PrimeSpectrum A) (ZMod p)) :
    ofLocallyConstant A p f ^ p = ofLocallyConstant A p f :=
  ofLocallyConstantModP_pow_prime _

/-- Naturality of `PreTilt.ofLocallyConstant` under ring homomorphisms. -/
theorem map_ofLocallyConstant [Fact ¬IsUnit (p : B)] (φ : A →+* B)
    (f : LocallyConstant (PrimeSpectrum A) (ZMod p)) :
    PreTilt.map p φ (ofLocallyConstant A p f) =
      ofLocallyConstant B p (f.comap ⟨comap φ, continuous_comap φ⟩) := by
  rw [ofLocallyConstant_apply, map_ofLocallyConstantModP, ofLocallyConstant_apply]
  congr 1; ext q
  simp only [LocallyConstant.coe_comap, ContinuousMap.coe_mk, Function.comp_apply]
  congr 1; ext x
  simp [comap_asIdeal, ModP.map_mk]

end PreTilt
