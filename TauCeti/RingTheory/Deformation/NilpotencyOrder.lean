/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Artinian coefficient algebras of bounded nilpotency order

Let `C_Λ` be the category of Artinian local `Λ`-algebras `A` with residue field `k`
(`TauCeti.Deformation.ArtinLocalAlg`). The maximal ideal `𝔪` of such an algebra is nilpotent. This
file defines the property of `A` that `𝔪 ^ n = 0`. The algebras with this property are the
coefficients of the jets of order `n - 1` of a family: for `n = 1` they are isomorphic to `k`, for
`n = 2` they include the dual numbers `k[ε]`, and for `n = 3` they are the coefficients of two-jets,
among them the algebra `k[ε, η] / (ε ^ 2, η ^ 2)`, on which commutators of first-order deformations
are seen.

## Main definitions

* `TauCeti.Deformation.ArtinLocalAlg.maximalIdealPowEqBot Λ k n`: the property `𝔪 ^ n = 0`.
* `TauCeti.Deformation.ArtinLocalAlg.dualNumbersPowEqBot Λ k n`,
  `TauCeti.Deformation.ArtinLocalAlg.dualNumbersToResiduePowEqBot Λ k n`: the dual numbers and their
  reduction `k[ε] → k`, for the property `𝔪 ^ (n + 1) = 0` with `n ≠ 0`.

## Main results

* `TauCeti.Deformation.ArtinLocalAlg.maximalIdealPowEqBot_mono`: the property is monotone in `n`.
* `TauCeti.Deformation.ArtinLocalAlg.exists_maximalIdealPowEqBot`: every object of `C_Λ` has the
  property for some `n`.
* `TauCeti.Deformation.ArtinLocalAlg.maximalIdealPowEqBot_of_surjective`: the property passes to
  quotients.

## References

* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222: the
  category `C_Λ`, and the complete local algebras whose quotients `A ⧸ 𝔪 ^ n` lie in it.
-/

public section

open CategoryTheory IsLocalRing

universe u v

namespace TauCeti.Deformation.ArtinLocalAlg

variable (Λ : Type u) [CommRing Λ] (k : Type v) [Field k] [Algebra Λ k]

/-- The Artinian local algebras in `C_Λ` whose maximal ideal has `n`-th power zero. -/
def maximalIdealPowEqBot (n : ℕ) : ObjectProperty (ArtinLocalAlg Λ k) :=
  fun A ↦ maximalIdeal A.obj.left ^ n = ⊥

variable {Λ k}

theorem maximalIdealPowEqBot_iff {n : ℕ} {A : ArtinLocalAlg Λ k} :
    maximalIdealPowEqBot Λ k n A ↔ maximalIdeal A.obj.left ^ n = ⊥ :=
  Iff.rfl

/-- If `𝔪 ^ m = 0` and `m ≤ n`, then `𝔪 ^ n = 0`. -/
theorem maximalIdealPowEqBot_mono : Monotone (maximalIdealPowEqBot Λ k) :=
  fun _ _ h _ hA ↦ le_bot_iff.1 ((Ideal.pow_le_pow_right h).trans hA.le)

/-- Every object of `C_Λ` has the property `𝔪 ^ n = 0` for some `n`. -/
theorem exists_maximalIdealPowEqBot (A : ArtinLocalAlg Λ k) :
    ∃ n, maximalIdealPowEqBot Λ k n A :=
  (isArtinianRing_iff_isNilpotent_maximalIdeal A.obj.left).mp inferInstance

/-- The residue field `k` has the property for every `n ≠ 0`. -/
theorem maximalIdealPowEqBot_residue {n : ℕ} (hn : n ≠ 0) :
    maximalIdealPowEqBot Λ k n (residue Λ k) := by
  -- The algebra underlying `residue Λ k` is the field `k`, by definition.
  have h : maximalIdeal (residue Λ k).obj.left = ⊥ := maximalIdeal_eq_bot (R := k)
  rw [maximalIdealPowEqBot_iff, h]
  exact Ideal.bot_pow hn

/-- The dual numbers `k[ε]` have the property for every `n ≥ 2`. -/
theorem maximalIdealPowEqBot_dualNumbers {n : ℕ} (hn : 2 ≤ n) :
    maximalIdealPowEqBot Λ k n (dualNumbers Λ k) :=
  -- The algebra underlying `dualNumbers Λ k` is `k[ε]`, by definition.
  maximalIdealPowEqBot_mono hn _
    (maximalIdealPowEqBot_iff.2 (DualNumber.maximalIdeal_sq_eq_bot (k := k)))

variable (Λ k) in
/-- The dual numbers `k[ε]`, as an object of the category of algebras with `𝔪 ^ (n + 1) = 0`, the
coefficients of jets of order `n`, for `n ≠ 0`. -/
abbrev dualNumbersPowEqBot (n : ℕ) [NeZero n] :
    (maximalIdealPowEqBot Λ k (n + 1)).FullSubcategory :=
  ⟨dualNumbers Λ k, maximalIdealPowEqBot_dualNumbers (Nat.succ_le_succ NeZero.one_le)⟩

variable (Λ k) in
/-- The reduction `k[ε] → k`, as a morphism of the category of algebras with `𝔪 ^ (n + 1) = 0`, for
`n ≠ 0`. -/
abbrev dualNumbersToResiduePowEqBot (n : ℕ) [NeZero n] : dualNumbersPowEqBot Λ k n ⟶
    ⟨residue Λ k, maximalIdealPowEqBot_residue n.succ_ne_zero⟩ :=
  ObjectProperty.homMk (toResidue (dualNumbers Λ k))

/-- If `A → B` is a surjective morphism of `C_Λ` and the maximal ideal of `A` has `n`-th power zero,
then so does the maximal ideal of `B`. -/
theorem maximalIdealPowEqBot_of_surjective {n : ℕ} {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (hf : Function.Surjective f.hom.left.hom) (hA : maximalIdealPowEqBot Λ k n A) :
    maximalIdealPowEqBot Λ k n B := by
  rw [maximalIdealPowEqBot_iff] at hA ⊢
  rw [← map_maximalIdeal_of_surjective f.hom.left.hom.toRingHom hf, ← Ideal.map_pow, hA,
    Ideal.map_bot]

instance (n : ℕ) : (maximalIdealPowEqBot Λ k n).IsClosedUnderIsomorphisms where
  of_iso e := maximalIdealPowEqBot_of_surjective e.hom (bijective_of_isIso e.hom).surjective

end TauCeti.Deformation.ArtinLocalAlg
