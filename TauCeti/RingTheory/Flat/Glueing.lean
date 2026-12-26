/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.QuotSMulTop

import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.Flat.EquationalCriterion

/-!
# Glueing flatness along a nonzerodivisor

Let `R` be a commutative ring, `x ∈ R` and `M` an `R`-module, with `x` a nonzerodivisor on both
`R` and `M`. If `M[1/x]` is flat over `R[1/x]` and `M ⧸ x M` is flat over `R ⧸ (x)`, then `M` is
flat over `R`; the same holds with flat replaced by faithfully flat. No noetherian or finiteness
hypothesis is made, and `x` need not lie in the Jacobson radical. Geometrically, flatness over
`Spec R` is checked separately over the open subscheme `D(x)` and over the closed subscheme
`V(x)`.

This is how flatness is established for algebras over a perfectoid ring `A` built by adjoining
roots of polynomials: flatness modulo a pseudouniformizer `ϖ` and flatness after inverting `ϖ`
are each easier to see, and glueing them gives flatness over `A`.

Both regularity hypotheses are needed. For `R = ℤ`, `x = p` and `M = ℤ ⧸ p` one has `M[1/p] = 0`
and `M ⧸ p M = 𝔽_p`, both flat, but `M` is not flat. For the square-zero extension
`R = ℤ ⊕ ℤ[1/p]/ℤ`, `x = p` and `M = ℤ`, on which `p` is regular, both reductions are isomorphic
to those of `R`, but `M` is not flat over `R`.

## Main results

* `Module.Flat.of_isLocalizedModule_of_flat_quotSMulTop`: the glueing of flatness.
* `Module.FaithfullyFlat.of_isLocalizedModule_of_faithfullyFlat_quotSMulTop`: the glueing of
  faithful flatness.

## Implementation notes

The proof is elementary, through the equational criterion for flatness
(`Module.Flat.of_forall_isTrivialRelation`), and does not use `Tor`. Let `∑ i, c i • v i = 0` be a
relation in `M`. Flatness of `M[1/x]`, which is also flat over `R`, makes the relation trivial
after inverting `x`, and clearing denominators shows that `x ^ n • v` is a trivial relation for
some `n`. It remains to divide by `x`, which flatness of `M ⧸ x M` allows
(`Module.Flat.isTrivialRelation_of_isTrivialRelation_smul`).

For faithful flatness, a maximal ideal of `R` either contains `x`, and then comes from a maximal
ideal of `R ⧸ (x)`, or does not, and then extends to a proper ideal of `R[1/x]`.

## References

* [Stacks Project, Lemma 10.99.16](https://stacks.math.columbia.edu/tag/0H7N)
* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, §2.3.6
-/

public section

open Pointwise

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {x : R}
  {Rₓ Mₓ : Type*} [CommRing Rₓ] [Algebra R Rₓ] [IsLocalization.Away x Rₓ] [AddCommGroup Mₓ]
  [Module R Mₓ] [Module Rₓ Mₓ] [IsScalarTower R Rₓ Mₓ]

namespace Flat

variable (Rₓ) in
/-- **Glueing flatness along a nonzerodivisor.** Let `x` be a nonzerodivisor on `R` and on `M`.
If the localization `M[1/x]` is flat over `R[1/x]` and `M ⧸ x M` is flat over `R ⧸ (x)`, then
`M` is flat over `R` (Stacks, Lemma 10.99.16). -/
theorem of_isLocalizedModule_of_flat_quotSMulTop (g : M →ₗ[R] Mₓ)
    [IsLocalizedModule (.powers x) g] [Flat Rₓ Mₓ]
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] (hxR : IsSMulRegular R x)
    (hxM : IsSMulRegular M x) : Flat R M := by
  have : Flat R Mₓ := (flat_iff_of_isLocalization Rₓ (.powers x) Mₓ).mp ‹_›
  have hg := IsLocalizedModule.injective_of_isSMulRegular_powers g hxM
  refine of_forall_isTrivialRelation fun {l c v} hcv ↦ ?_
  -- After inverting `x` the relation becomes trivial over `R`, as `M[1/x]` is flat over `R`.
  obtain ⟨k, a, z, hz, ha⟩ := isTrivialRelation_of_sum_smul_eq_zero (f := c) (x := g ∘ v) <| by
    simpa [map_sum] using congr(g $hcv)
  -- Clearing the denominators of `z` shows that `x ^ n • v` is a trivial relation.
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exist_integer_multiples_of_finite (.powers x) g z
  choose m hm using hn
  have hxn : IsTrivialRelation c (x ^ n • v) := by
    refine ⟨k, a, m, fun i ↦ hg ?_, ha⟩
    have hgv : g (v i) = ∑ j, a i j • z j := hz i
    simp [map_sum, hm, hgv, Finset.smul_sum, smul_comm (x ^ n)]
  -- Dividing by `x` one factor at a time recovers `v`.
  clear hz ha hm
  induction n with
  | zero => simpa using hxn
  | succ n ih =>
    rw [pow_succ', mul_smul] at hxn
    exact ih (isTrivialRelation_of_isTrivialRelation_smul hxR hxM hxn)

end Flat

namespace FaithfullyFlat

variable (Rₓ) in
/-- **Glueing faithful flatness along a nonzerodivisor.** Let `x` be a nonzerodivisor on `R` and
on `M`. If the localization `M[1/x]` is faithfully flat over `R[1/x]` and `M ⧸ x M` is faithfully
flat over `R ⧸ (x)`, then `M` is faithfully flat over `R` (Stacks, Lemma 10.99.16). -/
theorem of_isLocalizedModule_of_faithfullyFlat_quotSMulTop (g : M →ₗ[R] Mₓ)
    [IsLocalizedModule (.powers x) g] [FaithfullyFlat Rₓ Mₓ]
    [FaithfullyFlat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] (hxR : IsSMulRegular R x)
    (hxM : IsSMulRegular M x) : FaithfullyFlat R M := by
  have := Flat.of_isLocalizedModule_of_flat_quotSMulTop Rₓ g hxR hxM
  refine ⟨fun 𝔪 h𝔪 h ↦ ?_⟩
  by_cases hx : x ∈ 𝔪
  · -- The maximal ideal `𝔪` extends to a proper ideal of `R ⧸ (x)`, whose extension to
    -- `M ⧸ x M` would be everything.
    have hne := (Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (f := Ideal.Quotient.mk (Ideal.span {x})) (m := 𝔪)
      (by rwa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem])).ne_top
    refine (iff_flat_and_proper_ideal _ (QuotSMulTop x M)).mp ‹_› |>.2
      (𝔪.map (algebraMap R _)) hne ?_
    rw [← Submodule.restrictScalars_inj R, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top]
    -- `M ⧸ x M` is the image of `M = 𝔪 • M`.
    have := congr(Submodule.map (x • (⊤ : Submodule R M)).mkQ $h)
    rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at this
  · -- The maximal ideal `𝔪` avoids the powers of `x`, so it extends to a proper ideal of
    -- `R[1/x]`, whose extension to `M[1/x]` would be everything.
    have hne : 𝔪.map (algebraMap R Rₓ) ≠ ⊤ :=
      (IsLocalization.map_algebraMap_ne_top_iff_disjoint (.powers x) Rₓ 𝔪).mpr
        ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr hx)
    refine (iff_flat_and_proper_ideal Rₓ Mₓ).mp ‹_› |>.2 _ hne ?_
    -- Localizing `𝔪 • M = M` gives `𝔪 Rₓ • Mₓ = Mₓ`.
    have := Submodule.localized'_smul Rₓ (.powers x) g ⊤ 𝔪
    rw [h, Submodule.localized'_top, Ideal.localized'_eq_map] at this
    exact this.symm

end FaithfullyFlat

end Module
