/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
public import TauCeti.RepresentationTheory.Langlands.FrobeniusSatake
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Recovery of Hecke character blocks by global reciprocity

For the degree-one constituents in Mok, §2.3, (2.3.6), evaluate each Hecke character
at the prime idele class and multiply by the weights of its twist string. When all the
characters factor through the Artin map of one finite abelian extension, the resulting
spectra at almost all places recover the parameter, with multiplicities.

A pair `(μ, n)` denotes the block of dimension `n + 1` with unitary character `μ`.
At a prime of norm `q` its twists have weights `(√q)^(n - 2j)` for `0 ≤ j ≤ n`.
We use arithmetic Frobenius, so a uniformizer contributes the value of the Galois
character on Frobenius itself. The comparison in `heckeSatake_map_ofArtin` transfers
recovery to `eq_of_eventually_characterSatake_eq` without ordering the local spectra.
-/

public noncomputable section

namespace TauCeti

open ClassFieldTheory GlobalNumberFields IsDedekindDomain Filter
open _root_.NumberField _root_.NumberField.Chebotarev
open scoped _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

section Pullback

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

/-- Pull a circle-valued character back along global Artin reciprocity. The kernel
contains the open norm subgroup, so the result is a continuous Hecke character. -/
def GlobalNumberFields.HeckeCharacter.ofArtin (χ : Gal(L/K) →* Circle) : HeckeCharacter K :=
  ⟨(Circle.toUnits.comp χ).comp (ideleClassArtinMap K L),
    MonoidHom.continuous_of_isOpen_ker _ (Subgroup.isOpen_mono
      (((ideleClassArtinMap K L).ker_le_comap _).trans_eq (MonoidHom.comap_ker _ _))
      (isOpen_ker_ideleClassArtinMap K L))⟩

/-- Evaluation of the Hecke character attached to a Galois character. -/
@[simp]
theorem GlobalNumberFields.HeckeCharacter.ofArtin_apply (χ : Gal(L/K) →* Circle)
    (c : IdeleClassGroup (𝓞 K) K) :
    (HeckeCharacter.ofArtin χ c : ℂ) = χ (ideleClassArtinMap K L c) := by
  rw [HeckeCharacter.ofArtin, ContinuousMonoidHom.coe_mk, MonoidHom.comp_apply,
    MonoidHom.comp_apply, Circle.toUnits_apply, Units.val_mk0]

/-- The degree of the extension is a common exponent for the Artin pullbacks. -/
theorem GlobalNumberFields.HeckeCharacter.isFiniteOrder_ofArtin (χ : Gal(L/K) →* Circle) :
    (HeckeCharacter.ofArtin χ).IsFiniteOrder := by
  refine (HeckeCharacter.isFiniteOrder_iff _).mpr ⟨Nat.card Gal(L/K), Nat.card_pos, ?_⟩
  intro c
  change (Circle.toUnits.comp χ) (ideleClassArtinMap K L c) ^ Nat.card Gal(L/K) = 1
  rw [← map_pow, pow_card_eq_one', map_one]

end Pullback

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

/-- At an unramified prime the Artin pullback evaluates to the character value on
any representative of the arithmetic Frobenius class. -/
theorem GlobalNumberFields.HeckeCharacter.ofArtin_primeIdeleClass
    {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(L/K)}
    (hv : v ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)) (χ : Gal(L/K) →* Circle) :
    (HeckeCharacter.ofArtin χ (primeIdeleClass K v) : ℂ) = χ σ := by
  obtain ⟨⟨Q, hQ⟩, hσ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  have := hQ.1
  have := hQ.2
  have := isUnramifiedAt_of_mem_frobeniusPrimeSet hv Q
  have he := _root_.NumberField.isArithFrobAt_eq_of_isUnramifiedAt
    (ideleClassArtinMap_isArithFrobAt L v Q) hσ
  rw [HeckeCharacter.ofArtin_apply, he]

namespace Langlands

open Multiset

/-- The eigenvalues at a finite place of the isobaric sum of Hecke character blocks.
At a place unramified for all characters these are the Satake parameters. At ramified
places the formula uses the fixed uniformizer in `primeIdeleClass` and can depend on it. -/
def heckeSatake (v : HeightOneSpectrum (𝓞 K)) (s : Multiset (HeckeCharacter K × ℕ)) :
    Multiset ℂ :=
  (isobaricTwists s).map fun p =>
    (p.1 (primeIdeleClass K v) : ℂ) * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ p.2

/-- The empty sum has empty spectrum at every prime. -/
@[simp]
theorem heckeSatake_zero (v : HeightOneSpectrum (𝓞 K)) : heckeSatake v 0 = 0 := by
  simp [heckeSatake]

/-- Direct sums of parameters concatenate the local spectra, retaining multiplicities. -/
@[simp]
theorem heckeSatake_add (v : HeightOneSpectrum (𝓞 K)) (s t : Multiset (HeckeCharacter K × ℕ)) :
    heckeSatake v (s + t) = heckeSatake v s + heckeSatake v t := by
  simp [heckeSatake]

/-- A single Hecke block contributes the prime idele value times its twist string. -/
@[simp]
theorem heckeSatake_singleton (v : HeightOneSpectrum (𝓞 K)) (p : HeckeCharacter K × ℕ) :
    heckeSatake v {p} = (twistString p.2).map fun k =>
      (p.1 (primeIdeleClass K v) : ℂ) * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ k := by
  simp [heckeSatake, Multiset.map_map]

/-- Each block contributes its character value times the powers in its twist string. -/
@[simp]
theorem heckeSatake_cons (v : HeightOneSpectrum (𝓞 K)) (p : HeckeCharacter K × ℕ)
    (s : Multiset (HeckeCharacter K × ℕ)) :
    heckeSatake v (p ::ₘ s) =
      ((twistString p.2).map fun k =>
        (p.1 (primeIdeleClass K v) : ℂ) * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ k) +
        heckeSatake v s := by
  rw [← singleton_add, heckeSatake_add, heckeSatake_singleton]

/-- For a single degree-one parameter the sole eigenvalue is the Hecke character
evaluated at the prime idele class. -/
@[simp]
theorem heckeSatake_degree_one (v : HeightOneSpectrum (𝓞 K)) (χ : HeckeCharacter K) :
    heckeSatake v {(χ, 0)} = {(χ (primeIdeleClass K v) : ℂ)} := by
  simp [twistString_def, range_succ]

/-- At an unramified prime, the eigenvalues of the Artin pullbacks are computed by
evaluating the original characters at Frobenius. -/
theorem heckeSatake_map_ofArtin {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(L/K)}
    (hv : v ∈ frobeniusPrimeSet K L (ConjClasses.mk σ))
    (s : Multiset ((Gal(L/K) →* Circle) × ℕ)) :
    heckeSatake v (s.map (Prod.map HeckeCharacter.ofArtin id)) =
      characterSatake σ (Real.sqrt (Ideal.absNorm v.asIdeal)) s := by
  simp only [heckeSatake, characterSatake_def, isobaricTwists_def,
    Multiset.map_bind, Multiset.bind_map, Multiset.map_map,
    Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    HeckeCharacter.ofArtin_primeIdeleClass hv]

/-- The Satake classes of the Hecke characters pulled back by reciprocity determine
even the original Galois character blocks. No matching between eigenvalues at
different places is assumed. -/
theorem eq_of_eventually_heckeSatake_map_ofArtin_eq
    {s t : Multiset ((Gal(L/K) →* Circle) × ℕ)}
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      heckeSatake v (s.map (Prod.map HeckeCharacter.ofArtin id)) =
        heckeSatake v (t.map (Prod.map HeckeCharacter.ofArtin id))) :
    s = t := by
  apply eq_of_eventually_characterSatake_eq (K := K) (L := L)
  filter_upwards [h] with v he C hv
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  refine ⟨σ, rfl, ?_⟩
  rwa [← heckeSatake_map_ofArtin hv, ← heckeSatake_map_ofArtin hv]

/-- Strong multiplicity one for sums of degree-one blocks factoring through a common
finite abelian extension. It suffices that each constituent individually comes from
reciprocity. Neither a choice of lifts nor a matching of the two sums is required. -/
theorem eq_of_eventually_heckeSatake_eq {s t : Multiset (HeckeCharacter K × ℕ)}
    (hs : ∀ p ∈ s, p.1 ∈ Set.range (HeckeCharacter.ofArtin (K := K) (L := L)))
    (ht : ∀ p ∈ t, p.1 ∈ Set.range (HeckeCharacter.ofArtin (K := K) (L := L)))
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, heckeSatake v s = heckeSatake v t) :
    s = t := by
  have lift (u : Multiset (HeckeCharacter K × ℕ))
      (hu : ∀ p ∈ u, p.1 ∈ Set.range (HeckeCharacter.ofArtin (K := K) (L := L))) :
      ∃ a : Multiset ((Gal(L/K) →* Circle) × ℕ),
        a.map (Prod.map HeckeCharacter.ofArtin id) = u := by
    induction u using Multiset.induction_on with
    | empty => exact ⟨0, map_zero _⟩
    | cons p u ih =>
      obtain ⟨χ, hχ⟩ := hu p (mem_cons_self _ _)
      obtain ⟨a, rfl⟩ := ih fun q hq => hu q (mem_cons_of_mem hq)
      exact ⟨(χ, p.2) ::ₘ a, by rw [map_cons]; simp [hχ]⟩
  obtain ⟨a, rfl⟩ := lift s hs
  obtain ⟨b, rfl⟩ := lift t ht
  rw [eq_of_eventually_heckeSatake_map_ofArtin_eq h]

end Langlands

end TauCeti
