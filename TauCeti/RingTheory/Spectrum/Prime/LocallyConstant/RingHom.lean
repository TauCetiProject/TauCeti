/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
public import TauCeti.Topology.LocallyConstant.ClopenRingHom

import TauCeti.Topology.LocallyConstant.CharP

/-!
# Ring homomorphisms from locally constant functions on a prime spectrum

For a commutative ring `R`, a semiring `k`, and a ring homomorphism `ι : k →+* R`, sending a
locally constant function `f : Spec R → k` to `∑ a, ι a * eₐ` — where `eₐ` is the fibre idempotent
`PrimeSpectrum.fiberIdempotent f.isLocallyConstant a` — defines a canonical ring homomorphism
`PrimeSpectrum.ofLocallyConstant ι : LocallyConstant (PrimeSpectrum R) k →+* R`.

This is built directly from `LocallyConstant.ringHomOfClopensMap` applied to the Boolean algebra
isomorphism `PrimeSpectrum.isIdempotentElemEquivClopens.symm`. It is natural in `R`
(`PrimeSpectrum.map_ofLocallyConstant`), evaluates pointwise in every residue field
(`PrimeSpectrum.algebraMap_residueField_ofLocallyConstant`), is injective whenever `k` is a
division ring (`PrimeSpectrum.ofLocallyConstant_injective`), and is fixed by Frobenius when
`k = ZMod p` for a prime `p` (`PrimeSpectrum.ofLocallyConstant_pow_prime`).

## Main definitions and results

* `PrimeSpectrum.ofLocallyConstant`: the canonical ring homomorphism
  `LocallyConstant (PrimeSpectrum R) k →+* R` induced by `ι : k →+* R`.
* `PrimeSpectrum.ofLocallyConstant_apply`, `PrimeSpectrum.ofLocallyConstant_eq_sum_univ`,
  `PrimeSpectrum.ofLocallyConstant_const`, `PrimeSpectrum.ofLocallyConstant_comp_constRingHom`,
  `PrimeSpectrum.ofLocallyConstant_charFn`: explicit sum, constant, and characteristic-function
  formulas.
* `PrimeSpectrum.map_ofLocallyConstant`, `PrimeSpectrum.ofLocallyConstant_comp`: naturality under
  ring homomorphisms in both the base ring and the coefficient semiring.
* `PrimeSpectrum.algebraMap_residueField_ofLocallyConstant`: evaluation in the residue field at
  `q : PrimeSpectrum R` recovers `ι (f q)`.
* `PrimeSpectrum.ofLocallyConstant_injective`: injectivity when `k` is a division ring.
* `PrimeSpectrum.ofLocallyConstant_pow_prime`: Frobenius-invariance when `k = ZMod p` (`p` prime).
-/

public section

open TopologicalSpace

namespace PrimeSpectrum

variable {k R S : Type*} [Semiring k] [CommRing R] [CommRing S]

/-- The canonical ring homomorphism `LocallyConstant (PrimeSpectrum R) k →+* R` induced by
`ι : k →+* R`, sending `f` to `∑ a, ι a * fiberIdempotent f.isLocallyConstant a`. -/
noncomputable def ofLocallyConstant (ι : k →+* R) : LocallyConstant (PrimeSpectrum R) k →+* R :=
  LocallyConstant.ringHomOfClopensMap
    (c := fun U ↦ (isIdempotentElemEquivClopens.symm U).val)
    (congrArg Subtype.val isIdempotentElemEquivClopens_symm_top)
    (fun U V ↦ congrArg Subtype.val (isIdempotentElemEquivClopens_symm_inf U V))
    (fun U ↦ congrArg Subtype.val (isIdempotentElemEquivClopens_symm_compl U))
    ι fun _ _ ↦ Commute.all _ _

/-- `PrimeSpectrum.ofLocallyConstant ι` sends `f` to `∑ a ∈ s, ι a * eₐ` over any finite set `s`
containing the range of `f`. -/
theorem ofLocallyConstant_apply (ι : k →+* R) (f : LocallyConstant (PrimeSpectrum R) k)
    {s : Finset k} (hs : Set.range f ⊆ s) :
    ofLocallyConstant ι f = ∑ a ∈ s, ι a * fiberIdempotent f.isLocallyConstant a := by
  rw [ofLocallyConstant, LocallyConstant.ringHomOfClopensMap_apply _ _ _ _ _ f hs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fiberIdempotent_eq_isIdempotentElemEquivClopens_symm]

/-- For a finite coefficient semiring `k`, `PrimeSpectrum.ofLocallyConstant ι f` equals
`∑ a : k, ι a * fiberIdempotent f.isLocallyConstant a`. -/
theorem ofLocallyConstant_eq_sum_univ [Fintype k] (ι : k →+* R)
    (f : LocallyConstant (PrimeSpectrum R) k) :
    ofLocallyConstant ι f = ∑ a : k, ι a * fiberIdempotent f.isLocallyConstant a :=
  ofLocallyConstant_apply ι f (s := Finset.univ) (by simp)

/-- `PrimeSpectrum.ofLocallyConstant ι` sends a constant function `const _ a` to `ι a`. -/
@[simp]
theorem ofLocallyConstant_const (ι : k →+* R) (a : k) :
    ofLocallyConstant ι (LocallyConstant.const _ a) = ι a :=
  LocallyConstant.ringHomOfClopensMap_const _ _ _ _ _ a

/-- Precomposing `PrimeSpectrum.ofLocallyConstant ι` with `LocallyConstant.constRingHom` recovers
`ι`. -/
@[simp]
theorem ofLocallyConstant_comp_constRingHom (ι : k →+* R) :
    (ofLocallyConstant ι).comp LocallyConstant.constRingHom = ι :=
  RingHom.ext (ofLocallyConstant_const ι)

/-- `PrimeSpectrum.ofLocallyConstant ι` sends the characteristic function of a clopen set `U` to
the corresponding idempotent in `R`. -/
@[simp]
theorem ofLocallyConstant_charFn (ι : k →+* R) (U : Clopens (PrimeSpectrum R)) :
    ofLocallyConstant ι (LocallyConstant.charFn k U.isClopen) =
      (isIdempotentElemEquivClopens.symm U).val :=
  LocallyConstant.ringHomOfClopensMap_charFn _ _ _ _ _ U

/-- Naturality of `PrimeSpectrum.ofLocallyConstant` under ring homomorphisms. -/
theorem map_ofLocallyConstant (ι : k →+* R) (φ : R →+* S)
    (f : LocallyConstant (PrimeSpectrum R) k) :
    φ (ofLocallyConstant ι f) =
      ofLocallyConstant (φ.comp ι) (f.comap ⟨comap φ, continuous_comap φ⟩) := by
  classical
  have hf : Set.range f ⊆ f.range_finite.toFinset := by simp
  have hfc : Set.range (f.comap ⟨comap φ, continuous_comap φ⟩) ⊆ f.range_finite.toFinset := by
    rintro _ ⟨q, rfl⟩
    exact hf ⟨comap φ q, rfl⟩
  rw [ofLocallyConstant_apply ι f hf, ofLocallyConstant_apply (φ.comp ι) _ hfc, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, RingHom.comp_apply, map_fiberIdempotent_comap]

/-- Naturality of `PrimeSpectrum.ofLocallyConstant` under coefficient ring homomorphisms
`ψ : k →+* k'`. -/
theorem ofLocallyConstant_comp {k' : Type*} [Semiring k'] (ι : k' →+* R) (ψ : k →+* k')
    (f : LocallyConstant (PrimeSpectrum R) k) :
    ofLocallyConstant (ι.comp ψ) f = ofLocallyConstant ι (f.map ψ) := by
  let mapHom : LocallyConstant (PrimeSpectrum R) k →+* LocallyConstant (PrimeSpectrum R) k' :=
    { toFun := fun g ↦ g.map ψ
      map_one' := by ext q; simp
      map_mul' := fun _ _ ↦ by ext q; simp
      map_zero' := by ext q; simp
      map_add' := fun _ _ ↦ by ext q; simp }
  exact RingHom.congr_fun
    (LocallyConstant.ringHom_ext_const_charFn
      (φ := ofLocallyConstant (ι.comp ψ)) (ψ := (ofLocallyConstant ι).comp mapHom)
      (fun a ↦ by
        have hconst : mapHom (LocallyConstant.const _ a) = LocallyConstant.const _ (ψ a) := by
          ext q; rfl
        simp [RingHom.comp_apply, hconst])
      (fun U ↦ by
        have hchar : mapHom (LocallyConstant.charFn k U.isClopen) =
            LocallyConstant.charFn k' U.isClopen := by
          ext q; by_cases hq : q ∈ (U : Set (PrimeSpectrum R)) <;>
            simp [mapHom, LocallyConstant.charFn, hq]
        simp [RingHom.comp_apply, hchar])) f

/-- Evaluating `PrimeSpectrum.ofLocallyConstant ι f` in the residue field at `q` recovers
`ι (f q)`. -/
@[simp]
theorem algebraMap_residueField_ofLocallyConstant (ι : k →+* R)
    (f : LocallyConstant (PrimeSpectrum R) k) (q : PrimeSpectrum R) :
    algebraMap R q.asIdeal.ResidueField (ofLocallyConstant ι f) =
      algebraMap R q.asIdeal.ResidueField (ι (f q)) := by
  classical
  have hf : Set.range f ⊆ f.range_finite.toFinset := by simp
  rw [ofLocallyConstant_apply ι f hf, map_sum]
  simp [map_mul, LocallyConstant.toFun_eq_coe, Set.Finite.mem_toFinset]

/-- When `k` is a division ring, `PrimeSpectrum.ofLocallyConstant ι` is injective. -/
theorem ofLocallyConstant_injective {k : Type*} [DivisionRing k] (ι : k →+* R) :
    Function.Injective (ofLocallyConstant ι) := by
  intro f g hfg
  ext q
  have hq := congrArg (algebraMap R q.asIdeal.ResidueField) hfg
  rw [algebraMap_residueField_ofLocallyConstant, algebraMap_residueField_ofLocallyConstant] at hq
  exact ((algebraMap R q.asIdeal.ResidueField).comp ι).injective hq

/-- Every element in the image of `PrimeSpectrum.ofLocallyConstant ι` for `ZMod p`-valued
functions is fixed by the `p`-th power Frobenius when `p` is prime. -/
@[simp]
theorem ofLocallyConstant_pow_prime {p : ℕ} [Fact p.Prime] (ι : ZMod p →+* R)
    (f : LocallyConstant (PrimeSpectrum R) (ZMod p)) :
    ofLocallyConstant ι f ^ p = ofLocallyConstant ι f := by
  rw [← map_pow, LocallyConstant.pow_prime_eq_self]

end PrimeSpectrum
