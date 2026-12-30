/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Derivation.DerivationIdeal
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Derivative ideals along maps from algebras with projective differentials

Let `R` be a `k`-algebra whose module of Kähler differentials `Ω[R⁄k]` is projective, for instance
a smooth `k`-algebra, and write `D = Ideal.derivativeIdeal k`. Since `Ω[R⁄k]` is a direct summand
of a free module, every `k`-derivation `d` of `R` into an `R`-module `M` is, at each element `r`, a
finite combination `d r = ∑ᵢ Dᵢ r • mᵢ` of the values of `k`-derivations `Dᵢ` of `R` into itself.
Hence `d` maps every ideal `I` of `R` into `D(I) • M`.

Applied to `M = S` for a `k`-algebra map `R → S`, this says that the derivative ideal of the
extension of `I` is contained in the extension of the derivative ideal of `I`,

`D(I·S) ≤ D(I)·S`,

and likewise `D^n(I·S) ≤ D^n(I)·S` for the iterates. Two cases of this are used to compare
derivative ideals, and the coefficient ideals built from them, on different spaces.

* *Restriction.* For `S = R ⧸ (x)` this is the restriction of derivative ideals to the hypersurface
  `H = V(x)`: `D_H(I|_H) ⊆ D(I)|_H`. The inclusion is in general strict: for `I = (xy + y³)` in
  `k[x, y]` and `S = k[x, y] ⧸ (x)`, the image of `D(I) = (x, y)` is `(y)`, while `I·S = (y³)` has
  derivative ideal `(y²)` when `3` is invertible in `k`.
* *Pullback.* For `S` smooth over `R` it is the inclusion `≤` in the equality `D(I·S) = D(I)·S`,
  which says that derivative ideals commute with smooth pullback; the reverse inclusion, which
  needs derivations of `R` to extend to `S`, is not treated here.

The projectivity of `Ω[R⁄k]` cannot be dropped: on the node `R = k[x, y] ⧸ (xy)` every
`k`-derivation maps `x` into `(x)`, so `D((x²)) = (x²)`, while on `S = R ⧸ (y) = k[x]` the image
`(x²)` has derivative ideal `(x)` when `2` is invertible in `k`.

## Main results

* `Derivation.apply_mem_derivativeIdeal_smul_top`: if `Ω[R⁄k]` is projective, every
  `k`-derivation `d : R → M` maps `I` into `D(I) • M`.
* `Ideal.derivativeIdeal_map_le`: `D(I·S) ≤ D(I)·S` for every `k`-algebra map `R → S`.
* `Ideal.iterate_derivativeIdeal_map_le`: `D^n(I·S) ≤ D^n(I)·S`.
-/

public section

namespace Derivation

variable {k R M : Type*} [CommRing k] [CommRing R] [Algebra k R] [Module.Projective R Ω[R⁄k]]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- If `Ω[R⁄k]` is projective over `R`, every `k`-derivation `d` of `R` into an `R`-module `M` maps
an ideal `I` into `D(I) • M`, where `D(I) = I.derivativeIdeal k`. -/
theorem apply_mem_derivativeIdeal_smul_top (d : Derivation k R M) {I : Ideal R} {r : R}
    (hr : r ∈ I) : d r ∈ I.derivativeIdeal k • (⊤ : Submodule R M) := by
  -- A linear functional on `Ω[R⁄k]` composed with the universal derivation is a `k`-derivation of
  -- `R`, so every functional sends `dr` into `D(I)`. By projectivity, `dr ∈ D(I) • Ω[R⁄k]`.
  have h := (Module.forall_dual_apply_mem_iff (I.derivativeIdeal k)
    (KaehlerDifferential.D k R r)).mp fun φ ↦
      Ideal.apply_mem_derivativeIdeal k (φ.compDer (KaehlerDifferential.D k R)) hr
  rw [← d.liftKaehlerDifferential_comp_D r]
  exact Submodule.smul_top_le_comap_smul_top _ d.liftKaehlerDifferential h

end Derivation

namespace Ideal

variable (k : Type*) {R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Module.Projective R Ω[R⁄k]]

/-- If `Ω[R⁄k]` is projective over `R`, the derivative ideal of the extension of an ideal `I`
along a `k`-algebra map `R → S` is contained in the extension of the derivative ideal of `I`:
`D(I·S) ≤ D(I)·S`. For `S = R ⧸ (x)` this is the restriction of derivative ideals to the
hypersurface `V(x)`. -/
theorem derivativeIdeal_map_le (I : Ideal R) :
    (I.map (algebraMap R S)).derivativeIdeal k ≤ (I.derivativeIdeal k).map (algebraMap R S) := by
  conv_lhs => rw [← span_eq I, map_span]
  rw [derivativeIdeal_span, span_le, Set.union_subset_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact mem_map_of_mem _ (le_derivativeIdeal k I hr)
  · simp only [Set.iUnion_subset_iff, Set.image_subset_iff]
    intro δ r hr
    have h := (δ.compAlgebraMap R).apply_mem_derivativeIdeal_smul_top hr
    rw [Derivation.compAlgebraMap_apply, smul_top_eq_map, Submodule.restrictScalars_mem] at h
    exact h

/-- If `Ω[R⁄k]` is projective over `R`, the iterated derivative ideals of the extension of `I`
along a `k`-algebra map `R → S` are contained in the extensions of the iterated derivative ideals
of `I`: `D^n(I·S) ≤ D^n(I)·S`. -/
theorem iterate_derivativeIdeal_map_le (I : Ideal R) (n : ℕ) :
    (derivativeIdeal k)^[n] (I.map (algebraMap R S)) ≤
      ((derivativeIdeal k)^[n] I).map (algebraMap R S) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (derivativeIdeal_mono k ih).trans (derivativeIdeal_map_le k _)

/-- If `Ω[R⁄k]` is projective over `R`, the extension of a differential ideal
(`I.derivativeIdeal k ≤ I`) along any `k`-algebra map `R → S` is again a differential ideal. -/
theorem derivativeIdeal_map_le_self {I : Ideal R} (hI : I.derivativeIdeal k ≤ I) :
    (I.map (algebraMap R S)).derivativeIdeal k ≤ I.map (algebraMap R S) :=
  (derivativeIdeal_map_le k I).trans (Ideal.map_mono hI)

/-- If `Ω[R⁄k]` is projective over `R` and `I` is a differential ideal, then
`I.map (algebraMap R S)` is fixed by all iterates of `derivativeIdeal k`. -/
theorem iterate_derivativeIdeal_map_eq_self {I : Ideal R} (hI : I.derivativeIdeal k ≤ I) (n : ℕ) :
    (derivativeIdeal k)^[n] (I.map (algebraMap R S)) = I.map (algebraMap R S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact le_antisymm (derivativeIdeal_map_le_self k hI) (le_derivativeIdeal k _)

end Ideal
