/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Valuation.LocalSubring
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.DecompGroup

/-!
# Places of a fixed closure above a prime

Let `K` be a number field, `Ω` a field over `K` (for instance a fixed algebraic closure
`Ω` of `ℚ`, with every number field read as a subfield of `Ω`), and `A` a valuation
subring of `Ω`, the valuation subring of a finite place of `Ω` in the sense of
`TauCeti/RingTheory/Valuation/DecompGroup.lean`. This file sets up the vocabulary of
places of `Ω` *above* a finite place `v` of `K` (a nonzero prime of `𝓞 K`, bundled as a
`HeightOneSpectrum`):

* `A.IsPlaceOver v`: `A` lies over `v`, that is `𝓞 K ∩ 𝔪_A = v`, read through the images
  of the integers of `K` in `Ω`: an integer of `K` is a nonunit of `A` exactly when it
  lies in `v`.

The basic calculus is proved: a place of `Ω` lies over at most one `v`
(`ValuationSubring.IsPlaceOver.unique`); an integer of `K` has `A`-valuation `1` exactly
off `v` and `< 1` exactly on `v` (`ValuationSubring.IsPlaceOver.valuation_eq_one_iff`,
`ValuationSubring.IsPlaceOver.valuation_lt_one_iff`); every `v` has a place of the
algebraic closure above it (`ValuationSubring.exists_isPlaceOver_algebraicClosure`,
through the centred valuation subrings of
`TauCeti/NumberTheory/NumberField/AbsoluteGaloisGroup/ValuationSubring.lean`); a
valuation subring whose valuation is bounded by `1` on `𝓞 K` and nontrivial on `K`
lies over some `v` (`ValuationSubring.exists_isPlaceOver`); translating a place by an
automorphism fixing `K` keeps it over the same `v`
(`ValuationSubring.IsPlaceOver.smul_algEquiv`); and a place over a prime of an
extension field `L` is centred at the prime of `K` below it
(`ValuationSubring.IsPlaceOver.isCenteredAt_under`).

What is *not* in this file: the transitivity of the Galois action on the places above
`v` and the `efg` formula are already in the library for the algebraic closure
(`TauCeti.GaloisRep.exists_smul_eq_of_isCenteredAt`,
`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`), and the prime induced
by an embedding into a `p`-adic field, with its extension to completions and finite
adeles, is in `TauCeti/NumberTheory/NumberField/` (the `placeOfEmb` theory); the
finiteness of the ramification set (an open subgroup contains almost all inertia
groups) needs the profinite topology and open subgroups of the Galois group.

## Provenance

The definition and statements follow `New.IsPlaceOver`, `New.IsPlaceOver.unique`,
`New.IsPlaceOver.smul`, `New.FinPlace.isPlaceOver_placeOver` and
`New.exists_isPlaceOver_of_val_ne_one` in `src/Lib/ClassField/Places/ValuationSubrings.lean`
and `src/Lib/ClassField/Places/GaloisDefs.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
restated with Tau Ceti's centred valuation subrings (`ValuationSubring.IsCenteredAt`)
in place of the file's own `FinPlace` type.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

namespace ValuationSubring

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (A : ValuationSubring Ω)
  {v w : HeightOneSpectrum (𝓞 K)}

/-- An integer of `K` maps into every valuation subring of `Ω`. -/
theorem algebraMap_ringOfIntegers_mem (x : 𝓞 K) : algebraMap K Ω (x : K) ∈ A := by
  -- The image of an integer is integral over `ℤ`, and a valuation subring is integrally closed.
  have hb : IsIntegral ℤ (algebraMap K Ω (x : K)) :=
    x.prop.algebraMap
  exact Subring.isIntegrallyClosed_iff.mp inferInstance hb.tower_top

/-- **A place of `Ω` above a prime of `K`.** The valuation subring `A` of `Ω` *lies over*
the finite place `v` of `K` if an integer of `K` is a nonunit of `A` exactly when it lies
in `v`: `𝓞 K ∩ 𝔪_A = v`. -/
def IsPlaceOver (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ x : 𝓞 K, algebraMap K Ω (x : K) ∈ A.nonunits ↔ x ∈ v.asIdeal

/-- Introduction rule for `IsPlaceOver`: `A` lies over `v` exactly when the nonunit
condition of the definition holds for every integer of `K`. This is the definition,
packaged so consumers never unfold `IsPlaceOver` themselves. -/
theorem isPlaceOver_def :
    A.IsPlaceOver v ↔
      ∀ x : 𝓞 K, algebraMap K Ω (x : K) ∈ A.nonunits ↔ x ∈ v.asIdeal :=
  Iff.rfl

namespace IsPlaceOver

/-- The defining property of `IsPlaceOver`, restated. -/
@[simp]
theorem mem_nonunits_iff (h : A.IsPlaceOver v) (x : 𝓞 K) :
    algebraMap K Ω (x : K) ∈ A.nonunits ↔ x ∈ v.asIdeal :=
  h x

/-- **A place of `Ω` lies over at most one prime of `K`.** -/
theorem unique (h : A.IsPlaceOver v) (h' : A.IsPlaceOver w) : v = w := by
  have hvw : v.asIdeal = w.asIdeal := by
    ext x
    rw [← h x, h' x]
  exact HeightOneSpectrum.ext hvw

/-- The `A`-valuation of an integer of `K` is `< 1` exactly on `v`. -/
@[simp]
theorem valuation_lt_one_iff (h : A.IsPlaceOver v) (x : 𝓞 K) :
    A.valuation (algebraMap K Ω (x : K)) < 1 ↔ x ∈ v.asIdeal := by
  rw [← ValuationSubring.mem_nonunits_iff]
  exact h x

/-- The `A`-valuation of an integer of `K` is `1` exactly off `v`: the integers that are
units at `A` are the integers of valuation `0` at `v`. -/
@[simp]
theorem valuation_eq_one_iff (h : A.IsPlaceOver v) (x : 𝓞 K) :
    A.valuation (algebraMap K Ω (x : K)) = 1 ↔ x ∉ v.asIdeal := by
  have hle : A.valuation (algebraMap K Ω (x : K)) ≤ 1 :=
    (A.valuation_le_one_iff _).mpr (A.algebraMap_ringOfIntegers_mem x)
  rw [← h.valuation_lt_one_iff, not_lt]
  exact ⟨fun h1 ↦ h1.ge, fun h1 ↦ le_antisymm hle h1⟩

end IsPlaceOver

/-- **A valuation subring bounded by `1` on `𝓞 K` and nontrivial on `K` lies over some
prime of `K`**: the centre of its valuation on `𝓞 K` is a nonzero prime, bundled as a
`HeightOneSpectrum`. -/
theorem exists_isPlaceOver [NumberField K]
    (hnt : ∃ x : K, x ≠ 0 ∧ A.valuation (algebraMap K Ω x) < 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), A.IsPlaceOver v := by
  have hA : ∀ b : 𝓞 K, A.valuation (algebraMap (𝓞 K) Ω b) ≤ 1 := by
    intro b
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K Ω]
    exact (A.valuation_le_one_iff _).mpr (A.algebraMap_ringOfIntegers_mem b)
  obtain ⟨x, hx0, hx1⟩ := hnt
  have hR : ∀ b : 𝓞 K, (A.valuation.comap (algebraMap K Ω)) (algebraMap (𝓞 K) K b) ≤ 1 := by
    intro b
    rw [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply (𝓞 K) K Ω]
    exact hA b
  have hy1 : (A.valuation.comap (algebraMap K Ω)) x < 1 := hx1
  have hne : (A.valuation.comap (algebraMap K Ω)).centerIdeal (𝓞 K) hR ≠ ⊥ := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
    refine (Submodule.ne_bot_iff _).mpr ⟨a, ?_, ?_⟩
    · rw [Valuation.mem_centerIdeal, ← hab, map_mul]
      exact (mul_le_of_le_one_right' (hR b)).trans_lt hy1
    · rintro rfl
      exact hx0 ((IsLocalization.map_units K b).mul_left_eq_zero.mp (hab.trans (map_zero _)))
  refine ⟨⟨A.valuation.comap (algebraMap K Ω) |>.centerIdeal (𝓞 K) hR,
    Valuation.isPrime_centerIdeal hR, hne⟩, fun b ↦ ?_⟩
  -- The `asIdeal` of the bundled spectrum point constructed above is, by definition,
  -- the centre ideal of the comap valuation, so the goal is that membership statement.
  change algebraMap K Ω (b : K) ∈ A.nonunits ↔
    b ∈ (A.valuation.comap (algebraMap K Ω)).centerIdeal (𝓞 K) hR
  rw [ValuationSubring.mem_nonunits_iff, Valuation.mem_centerIdeal, Valuation.comap_apply]

/-- **Every prime of `K` has a place of the algebraic closure above it.** -/
theorem exists_isPlaceOver_algebraicClosure [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ A : ValuationSubring (AlgebraicClosure K), A.IsPlaceOver v := by
  obtain ⟨A, Q, _hQ, hA, hAQ⟩ := TauCeti.GaloisRep.exists_isCenteredAt_under_eq K v.asIdeal
  refine ⟨A, fun x ↦ ?_⟩
  have hx : algebraMap K (AlgebraicClosure K) (x : K)
      = algebraMap (integralClosure (𝓞 K) (AlgebraicClosure K)) (AlgebraicClosure K)
          (algebraMap (𝓞 K) (integralClosure (𝓞 K) (AlgebraicClosure K)) x) := by
    calc algebraMap K (AlgebraicClosure K) (x : K)
        = algebraMap (𝓞 K) (AlgebraicClosure K) x :=
          (IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K) x).symm
      _ = algebraMap (integralClosure (𝓞 K) (AlgebraicClosure K)) (AlgebraicClosure K)
            (algebraMap (𝓞 K) (integralClosure (𝓞 K) (AlgebraicClosure K)) x) :=
          IsScalarTower.algebraMap_apply (𝓞 K)
            (integralClosure (𝓞 K) (AlgebraicClosure K)) (AlgebraicClosure K) x
  rw [hx, hA.algebraMap_mem_nonunits_iff, ← hAQ]
  exact (Ideal.mem_under (𝓞 K) Q).symm

section Action

/-- **Translates of a place over `v` by `K`-automorphisms of `Ω` lie over `v`.** An
automorphism of `Ω` over `K` fixes the image of `K`, so `g • A` lies over the same prime
as `A`. -/
theorem IsPlaceOver.smul_algEquiv (h : A.IsPlaceOver v) (g : Ω ≃ₐ[K] Ω) :
    (g • A).IsPlaceOver v := by
  intro x
  have key : g⁻¹ • algebraMap K Ω (x : K) = algebraMap K Ω (x : K) := by
    rw [AlgEquiv.smul_def]
    exact (g⁻¹).commutes (x : K)
  have hmem : algebraMap K Ω (x : K) ∈ (g • A).nonunits ↔
      g⁻¹ • algebraMap K Ω (x : K) ∈ A.nonunits := by
    conv_lhs => rw [← smul_inv_smul g (algebraMap K Ω (x : K))]
    exact smul_mem_nonunits_pointwise_smul_iff
  rw [hmem, key]
  exact h x

end Action

section Tower

variable {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
  {u : HeightOneSpectrum (𝓞 L)}

/-- The map of `𝓞 K` into `Ω` factors through `𝓞 L`: an integer of `K`, read in `Ω`
directly, agrees with its image in `𝓞 L` read in `Ω`. -/
theorem algebraMap_ringOfIntegers_under (b : 𝓞 K) :
    algebraMap (𝓞 K) Ω b = algebraMap (𝓞 L) Ω (algebraMap (𝓞 K) (𝓞 L) b) := by
  have key (y : 𝓞 L) : algebraMap (𝓞 L) Ω y = algebraMap L Ω (y : L) :=
    IsScalarTower.algebraMap_apply (𝓞 L) L Ω y
  rw [key]
  -- The `change` is the definitional identification of the coercion `𝓞 K → 𝓞 L → L`
  -- with the algebra map `𝓞 K → L` supplied by the scalar tower.
  change algebraMap (𝓞 K) Ω b =
    algebraMap L Ω (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) b))
  rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
  have h : ∀ x : 𝓞 K, algebraMap (𝓞 K) Ω x = algebraMap L Ω (algebraMap (𝓞 K) L x) := by
    intro x
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, IsScalarTower.algebraMap_apply (𝓞 K) K L,
      ← IsScalarTower.algebraMap_apply K L Ω]
  exact h b

/-- **A place over a prime of an extension lies over the prime below it.** If `A` lies
over the prime `u` of `L`, then `A` is centred at the prime of `𝓞 K` below `u`. -/
theorem IsPlaceOver.isCenteredAt_under (h : A.IsPlaceOver u) :
    A.IsCenteredAt (u.asIdeal.under (𝓞 K)) where
  algebraMap_mem b := by
    have key (y : 𝓞 L) : algebraMap (𝓞 L) Ω y = algebraMap L Ω (y : L) :=
      IsScalarTower.algebraMap_apply (𝓞 L) L Ω y
    rw [algebraMap_ringOfIntegers_under (L := L), key]
    exact A.algebraMap_ringOfIntegers_mem _
  algebraMap_mem_nonunits_iff b := by
    have key (y : 𝓞 L) : algebraMap (𝓞 L) Ω y = algebraMap L Ω (y : L) :=
      IsScalarTower.algebraMap_apply (𝓞 L) L Ω y
    rw [algebraMap_ringOfIntegers_under (L := L), key]
    exact h _

end Tower

end ValuationSubring
