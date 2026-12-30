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
characters have finite order, the resulting spectra at almost all places recover
the parameter, with multiplicities.

A pair `(μ, n)` denotes the block of dimension `n + 1` with Hecke character `μ`.
The definition of `heckeSatake` allows arbitrary Hecke characters. In the recovery
theorems, finite order ensures that each character is unitary.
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
  evalIsobaricTwists (fun μ => (μ (primeIdeleClass K v) : ℂ))
    (Real.sqrt (Ideal.absNorm v.asIdeal)) s

/-- Specialize twist evaluation to the chosen prime idele and the square root of
the residue field cardinality at `v`. -/
theorem heckeSatake_def (v : HeightOneSpectrum (𝓞 K)) (s : Multiset (HeckeCharacter K × ℕ)) :
    heckeSatake v s = evalIsobaricTwists (fun μ => (μ (primeIdeleClass K v) : ℂ))
      (Real.sqrt (Ideal.absNorm v.asIdeal)) s := by
  rw [heckeSatake]

/-- An eigenvalue occurs exactly when a block contributes it at one of its twist exponents. -/
@[simp]
theorem mem_heckeSatake {v : HeightOneSpectrum (𝓞 K)} {s : Multiset (HeckeCharacter K × ℕ)}
    {z : ℂ} :
    z ∈ heckeSatake v s ↔ ∃ μ k, (∃ n, (μ, n) ∈ s ∧ k ∈ twistString n) ∧
      (μ (primeIdeleClass K v) : ℂ) * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ k = z := by
  rw [heckeSatake_def, mem_evalIsobaricTwists]

/-- The number of eigenvalues is the number of twists, at every finite place. -/
@[simp]
theorem card_heckeSatake (v : HeightOneSpectrum (𝓞 K)) (s : Multiset (HeckeCharacter K × ℕ)) :
    (heckeSatake v s).card = (isobaricTwists s).card :=
  card_evalIsobaricTwists _ _ s

/-- The empty sum has empty spectrum. -/
@[simp]
theorem heckeSatake_zero (v : HeightOneSpectrum (𝓞 K)) :
    heckeSatake v 0 = 0 :=
  evalIsobaricTwists_zero (fun χ : HeckeCharacter K => (χ (primeIdeleClass K v) : ℂ))
    (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ)

/-- A sum of parameters adds their spectra with multiplicities. -/
@[simp]
theorem heckeSatake_add (v : HeightOneSpectrum (𝓞 K))
    (s t : Multiset (HeckeCharacter K × ℕ)) :
    heckeSatake v (s + t) = heckeSatake v s + heckeSatake v t :=
  evalIsobaricTwists_add (fun χ : HeckeCharacter K => (χ (primeIdeleClass K v) : ℂ))
    (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) s t

/-- A single block contributes its character value times each weight. -/
@[simp]
theorem heckeSatake_singleton (v : HeightOneSpectrum (𝓞 K))
    (p : HeckeCharacter K × ℕ) :
    heckeSatake v {p} =
      (twistString p.2).map fun k => (p.1 (primeIdeleClass K v) : ℂ) *
        (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ k :=
  evalIsobaricTwists_singleton (fun χ : HeckeCharacter K => (χ (primeIdeleClass K v) : ℂ))
    (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) p

/-- Inserting a block adds its weighted character values to the spectrum. -/
@[simp]
theorem heckeSatake_cons (v : HeightOneSpectrum (𝓞 K))
    (p : HeckeCharacter K × ℕ) (s : Multiset (HeckeCharacter K × ℕ)) :
    heckeSatake v (p ::ₘ s) =
      ((twistString p.2).map fun k => (p.1 (primeIdeleClass K v) : ℂ) *
        (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ k) +
        heckeSatake v s :=
  evalIsobaricTwists_cons (fun χ : HeckeCharacter K => (χ (primeIdeleClass K v) : ℂ))
    (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) p s

/-- For a single degree-one parameter the sole eigenvalue is the Hecke character
evaluated at the prime idele class. -/
@[simp high]
theorem heckeSatake_degree_one (v : HeightOneSpectrum (𝓞 K)) (χ : HeckeCharacter K) :
    heckeSatake v {(χ, 0)} = {(χ (primeIdeleClass K v) : ℂ)} := by
  simp [heckeSatake_def, twistString_def, range_succ]

/-- At an unramified prime, the eigenvalues of the Artin pullbacks are computed by
evaluating the original characters at Frobenius. -/
theorem heckeSatake_map_ofArtin {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(L/K)}
    (hv : v ∈ frobeniusPrimeSet K L (ConjClasses.mk σ))
    (s : Multiset ((Gal(L/K) →* Circle) × ℕ)) :
    heckeSatake v (s.map (Prod.map HeckeCharacter.ofArtin id)) =
      characterSatake σ (Real.sqrt (Ideal.absNorm v.asIdeal)) s := by
  simp only [heckeSatake_def, characterSatake_def, evalIsobaricTwists_map,
    Function.comp_def, HeckeCharacter.ofArtin_primeIdeleClass hv]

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
theorem eq_of_eventually_heckeSatake_eq_of_mem_range {s t : Multiset (HeckeCharacter K × ℕ)}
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

/-- Strong multiplicity one for finite-order Hecke blocks. If the Satake spectra of
`s` and `t` agree at all but finitely many finite places, then the two multisets of blocks
agree, including multiplicities. The characters need not be presented on a common extension. -/
theorem eq_of_eventually_heckeSatake_eq {s t : Multiset (HeckeCharacter K × ℕ)}
    (hs : ∀ p ∈ s, p.1.IsFiniteOrder) (ht : ∀ p ∈ t, p.1.IsFiniteOrder)
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, heckeSatake v s = heckeSatake v t) :
    s = t := by
  classical
  let u := (s + t).toFinset
  obtain ⟨𝔪, h𝔪⟩ := HeckeCharacter.exists_forall_mem_range_ofArtin
    (fun p : ↥u ↦ p.val.1) fun p ↦
      (mem_add.mp (mem_toFinset.mp p.property)).elim (hs _) (ht _)
  exact eq_of_eventually_heckeSatake_eq_of_mem_range (L := rayClassField 𝔪)
    (fun p hp ↦ h𝔪 ⟨p, mem_toFinset.mpr (mem_add.mpr (.inl hp))⟩)
    (fun p hp ↦ h𝔪 ⟨p, mem_toFinset.mpr (mem_add.mpr (.inr hp))⟩) h

end Langlands

end TauCeti
