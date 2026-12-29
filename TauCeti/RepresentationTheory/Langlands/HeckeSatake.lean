/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Artin
public import TauCeti.RepresentationTheory.Langlands.FrobeniusSatake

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

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

namespace Langlands

open Multiset

/-- The eigenvalues at a finite place of the isobaric sum of Hecke character blocks.
At a place unramified for all characters these are the Satake parameters. At ramified
places the formula uses the fixed uniformizer in `primeIdeleClass` and can depend on it. -/
def heckeSatake (v : HeightOneSpectrum (𝓞 K)) (s : Multiset (HeckeCharacter K × ℕ)) :
    Multiset ℂ :=
  (isobaricTwists s).map fun p =>
    (p.1 (primeIdeleClass K v) : ℂ) * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ p.2

/-- Evaluate the twists of the parameter at the chosen prime idele. -/
theorem heckeSatake_def (v : HeightOneSpectrum (𝓞 K)) (s : Multiset (HeckeCharacter K × ℕ)) :
    heckeSatake v s = (isobaricTwists s).map fun p =>
      (p.1 (primeIdeleClass K v) : ℂ) * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ p.2 := (rfl)

/-- An eigenvalue comes from a twist of one of the constituent blocks. -/
@[simp]
theorem mem_heckeSatake {v : HeightOneSpectrum (𝓞 K)} {z : ℂ}
    {s : Multiset (HeckeCharacter K × ℕ)} :
    z ∈ heckeSatake v s ↔ ∃ χ k, (∃ n, (χ, n) ∈ s ∧ k ∈ twistString n) ∧
      (χ (primeIdeleClass K v) : ℂ) * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ k = z := by
  simp only [heckeSatake_def, Multiset.mem_map, Prod.exists, mem_isobaricTwists]

/-- The empty sum has empty spectrum at every prime. -/
@[simp]
theorem heckeSatake_zero (v : HeightOneSpectrum (𝓞 K)) : heckeSatake v 0 = 0 := by
  simp [heckeSatake_def]

/-- Direct sums of parameters concatenate the local spectra, retaining multiplicities. -/
@[simp]
theorem heckeSatake_add (v : HeightOneSpectrum (𝓞 K)) (s t : Multiset (HeckeCharacter K × ℕ)) :
    heckeSatake v (s + t) = heckeSatake v s + heckeSatake v t := by
  simp [heckeSatake_def]

/-- A single Hecke block contributes the prime idele value times its twist string. -/
@[simp]
theorem heckeSatake_singleton (v : HeightOneSpectrum (𝓞 K)) (p : HeckeCharacter K × ℕ) :
    heckeSatake v {p} = (twistString p.2).map fun k =>
      (p.1 (primeIdeleClass K v) : ℂ) * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ k := by
  simp [heckeSatake_def, Multiset.map_map]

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
  simp only [heckeSatake_def, characterSatake_def, isobaricTwists_def,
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
  let f := HeckeCharacter.ofArtin (K := K) (L := L)
  let P := fun p : HeckeCharacter K × ℕ ↦ p.1 ∈ Set.range f
  let : CanLift (HeckeCharacter K × ℕ) ((Gal(L/K) →* Circle) × ℕ) (Prod.map f id) P :=
    ⟨by
      rintro ⟨μ, n⟩ ⟨χ, rfl⟩
      exact ⟨(χ, n), rfl⟩⟩
  obtain ⟨a, rfl⟩ := (Multiset.canLift (Prod.map f id) P).prf s hs
  obtain ⟨b, rfl⟩ := (Multiset.canLift (Prod.map f id) P).prf t ht
  exact congrArg (Multiset.map (Prod.map f id))
    (eq_of_eventually_heckeSatake_map_ofArtin_eq h)

end Langlands

end TauCeti
