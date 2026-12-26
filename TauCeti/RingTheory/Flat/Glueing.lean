/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.QuotSMulTop

import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Flat.AdicComplete
import TauCeti.RingTheory.QuotSMulTop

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

* `Module.Flat.isTrivialRelation_of_isTrivialRelation_smul`: if `M ⧸ x M` is flat over `R ⧸ (x)`
  and `x` is regular on `R` and `M`, a vector `v` with `x • v` a trivial relation is itself a
  trivial relation. In terms of `Tor`, `x` is a nonzerodivisor on `Tor₁ ^ R (R ⧸ I, M)` for
  every finitely generated ideal `I`.
* `Module.Flat.of_isLocalizedModule_of_flat_quotSMulTop`: the glueing of flatness.
* `Module.FaithfullyFlat.of_isLocalizedModule_of_faithfullyFlat_quotSMulTop`: the glueing of
  faithful flatness.

## Implementation notes

The proof is elementary, through the equational criterion for flatness
(`Module.Flat.of_forall_isTrivialRelation`), and does not use `Tor`. Let `∑ i, c i • v i = 0` be a
relation in `M`. Flatness of `M[1/x]`, which is also flat over `R`, makes the relation trivial
after inverting `x`, and clearing denominators shows that `x ^ n • v` is a trivial relation for
some `n`. It remains to divide by `x`: if `x • v i = ∑ j, a i j • y j` with `∑ i, c i * a i j = 0`,
flatness of `M ⧸ x M` writes the solution `y` of the system `a` modulo `x M` as a combination of
solutions of the system modulo `x` (`Module.Flat.exists_sub_sum_smul_mem_of_sum_smul_mem`), and
cancelling `x` on `R` and on `M` turns this into a trivialization of `v`.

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

/-- If `x` is a nonzerodivisor on `R` and on `M` and `M ⧸ x M` is flat over `R ⧸ (x)`, then a
vector `v` for which `x • v` is a trivial relation for `c` is itself a trivial relation for `c`.
In particular, `x` is a nonzerodivisor on `Tor₁ ^ R (R ⧸ I, M)` for every finitely generated
ideal `I`, as the quotient of the relations of `c` by the trivial ones is this `Tor` group for
`I` spanned by the entries of `c`. -/
theorem isTrivialRelation_of_isTrivialRelation_smul
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] (hxR : IsSMulRegular R x)
    (hxM : IsSMulRegular M x) {ι : Type*} [Fintype ι] {c : ι → R} {v : ι → M}
    (h : IsTrivialRelation c (x • v)) : IsTrivialRelation c v := by
  obtain ⟨l, a, y, hy, ha⟩ := h
  have : Flat (R ⧸ Ideal.span {x}) (M ⧸ Ideal.span {x} • (⊤ : Submodule R M)) :=
    .of_linearEquiv (QuotSMulTop.quotSpanSingletonSMulTopEquiv x M)
  have hx := Submodule.ideal_span_singleton_smul x (⊤ : Submodule R M)
  -- `y` solves the system `a` modulo `x M`, so modulo `x M` it is a combination of solutions of
  -- the system modulo `x`.
  obtain ⟨k, A, Y, hA, haA⟩ := exists_sub_sum_smul_mem_of_sum_smul_mem a y fun s ↦ by
    rw [← hy s, hx]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  choose w hw using fun j ↦ (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hx ▸ hA j)
  choose E hE using fun s t ↦ Ideal.mem_span_singleton'.mp (haA s t)
  -- Cancelling `x` writes `v` through the generators `Y` and `w`.
  have hv (s : ι) : v s = ∑ t, E s t • Y t + ∑ j, a s j • w j := by
    refine hxM ?_
    have hyw (j : Fin l) : y j = ∑ t, A j t • Y t + x • w j := by rw [(hw j).2]; abel
    calc x • v s = ∑ j, a s j • y j := hy s
      _ = ∑ t, (∑ j, a s j * A j t) • Y t + x • ∑ j, a s j • w j := by
        simp only [hyw, smul_add, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul,
          smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm x, ← smul_smul]
      _ = x • (∑ t, E s t • Y t + ∑ j, a s j • w j) := by
        simp only [← hE, smul_add, Finset.smul_sum, smul_smul, mul_comm x]
  refine ⟨k + l, fun s ↦ Fin.append (E s) (a s), Fin.append Y w, fun s ↦ ?_, fun t ↦ ?_⟩
  · simp [Fin.sum_univ_add, hv s]
  · refine Fin.addCases (fun t ↦ hxR ?_) (fun j ↦ by simpa using ha j) t
    simp only [Fin.append_left, smul_eq_mul, mul_zero, Finset.mul_sum]
    calc ∑ s, x * (c s * E s t) = ∑ s, c s * ∑ j, a s j * A j t := by
          simp only [← hE]; ring_nf
      _ = ∑ j, (∑ s, c s * a s j) * A j t := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = 0 := by simp [ha]

/-- **Glueing flatness along a nonzerodivisor.** Let `x` be a nonzerodivisor on `R` and on `M`.
If the localization `M[1/x]` is flat over `R[1/x]` and `M ⧸ x M` is flat over `R ⧸ (x)`, then
`M` is flat over `R` (Stacks, Lemma 10.99.16). -/
theorem of_isLocalizedModule_of_flat_quotSMulTop (g : M →ₗ[R] Mₓ)
    [IsLocalizedModule (.powers x) g] [Flat Rₓ Mₓ]
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] (hxR : IsSMulRegular R x)
    (hxM : IsSMulRegular M x) : Flat R M := by
  have : Flat R Mₓ := (flat_iff_of_isLocalization Rₓ (.powers x) Mₓ).mp ‹_›
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun m hm ↦ ?_
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers x) g).mp hm
    exact hxM.pow n (hn.trans (smul_zero _).symm)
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

/-- **Glueing faithful flatness along a nonzerodivisor.** Let `x` be a nonzerodivisor on `R` and
on `M`. If the localization `M[1/x]` is faithfully flat over `R[1/x]` and `M ⧸ x M` is faithfully
flat over `R ⧸ (x)`, then `M` is faithfully flat over `R` (Stacks, Lemma 10.99.16). -/
theorem of_isLocalizedModule_of_faithfullyFlat_quotSMulTop (g : M →ₗ[R] Mₓ)
    [IsLocalizedModule (.powers x) g] [FaithfullyFlat Rₓ Mₓ]
    [FaithfullyFlat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] (hxR : IsSMulRegular R x)
    (hxM : IsSMulRegular M x) : FaithfullyFlat R M := by
  have := Flat.of_isLocalizedModule_of_flat_quotSMulTop (Rₓ := Rₓ) g hxR hxM
  refine ⟨fun 𝔪 h𝔪 h ↦ ?_⟩
  by_cases hx : x ∈ 𝔪
  · -- The maximal ideal `𝔪` extends to a proper ideal of `R ⧸ (x)`, whose extension to
    -- `M ⧸ x M` would be everything.
    have hne : 𝔪.map (algebraMap R (R ⧸ Ideal.span {x})) ≠ ⊤ := by
      intro htop
      have := congr(Ideal.comap (Ideal.Quotient.mk (Ideal.span {x})) $htop)
      rw [Ideal.Quotient.algebraMap_eq, Ideal.comap_top,
        Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx)] at this
      exact h𝔪.ne_top this
    refine (iff_flat_and_proper_ideal _ (QuotSMulTop x M)).mp ‹_› |>.2 _ hne ?_
    rw [← Submodule.restrictScalars_inj R, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top, eq_top_iff]
    rintro q -
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    have hy : y ∈ 𝔪 • (⊤ : Submodule R M) := by rw [h]; trivial
    have hmk := Submodule.mem_map_of_mem (f := (x • (⊤ : Submodule R M)).mkQ) hy
    rw [Submodule.map_smul''] at hmk
    exact Submodule.smul_mono le_rfl le_top hmk
  · -- The maximal ideal `𝔪` avoids the powers of `x`, so it extends to a proper ideal of
    -- `R[1/x]`, whose extension to `M[1/x]` would be everything.
    have hdisj : Disjoint (Submonoid.powers x : Set R) 𝔪 := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨n, rfl⟩ hn
      exact hx (h𝔪.isPrime.mem_of_pow_mem n hn)
    have hne := (IsLocalization.isPrime_of_isPrime_disjoint (.powers x) Rₓ 𝔪 h𝔪.isPrime
      hdisj).ne_top
    refine (iff_flat_and_proper_ideal Rₓ Mₓ).mp ‹_› |>.2 _ hne (eq_top_iff.mpr ?_)
    rintro z -
    obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (.powers x) g z
    have hgy : g y ∈ 𝔪.map (algebraMap R Rₓ) • (⊤ : Submodule Rₓ Mₓ) := by
      rw [← Submodule.restrictScalars_mem R, Ideal.smul_restrictScalars,
        Submodule.restrictScalars_top]
      have hy : y ∈ 𝔪 • (⊤ : Submodule R M) := by rw [h]; trivial
      have hgy := Submodule.mem_map_of_mem (f := g) hy
      rw [Submodule.map_smul''] at hgy
      exact Submodule.smul_mono le_rfl le_top hgy
    -- `z` is `g y` divided by the image of `s`, a unit of `R[1/x]`.
    have hu := IsLocalization.map_units Rₓ s
    have : z = (hu.unit⁻¹ : Rₓˣ) • g y := by
      rw [← hs, Submonoid.smul_def, ← algebraMap_smul Rₓ (s : R) z, Units.smul_def, smul_smul,
        IsUnit.val_inv_mul, one_smul]
    rw [this]
    exact Submodule.smul_of_tower_mem _ _ hgy

end FaithfullyFlat

end Module
