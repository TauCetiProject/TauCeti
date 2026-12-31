/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivation
-- Public: compiling `semilinearFrobenius` needs `RingHom.toSemilinearMapOfAlgebra`.
public import TauCeti.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import TauCeti.RingTheory.Derivation.Basic

/-!
# `(φ, N)`-algebras

Let `L` be a commutative ring with an automorphism `σ` fixing a coefficient ring `E`, and let
`c ∈ L`. A *`(φ, N)`-algebra* over `(L, σ, c)` is a commutative `L`-algebra `S` with a ring
endomorphism `φ` which is `σ`-semilinear and an `L`-linear derivation `N` satisfying
`N φ = c φ N`. The Frobenius is not assumed bijective: on Fontaine's crystalline and semistable
period rings it is injective but not surjective.

The motivating example is Fontaine's ring of semistable periods `B_st = B_cris[u]`. There `L` is the
maximal unramified extension of `W(k)[1/p]` for the residue field `k` of a `p`-adic field, `c = p`,
the crystalline Frobenius is extended by `φ(u) = p u`, and `N = -d/du`. This presentation makes
sense over any `L`-algebra `S₀` with a `σ`-semilinear endomorphism:
`TauCeti.PhiNAlgebra.adjoinLog` is the polynomial ring `S₀[X]` with `φ(X) = c X` and `N = -d/dX`. If
`S₀` has no additive torsion, the kernel of its monodromy is `S₀`, as `B_st^{N = 0} = B_cris`.

## Main definitions

* `TauCeti.PhiNAlgebra σ c S`: a `(φ, N)`-algebra structure on the `L`-algebra `S`.
* `TauCeti.PhiNAlgebra.horizontalFixedSubalgebra E P`: the `E`-subalgebra `S^{N = 0, φ = 1}`.
  For `B_st` it is `B_e = B_cris^{φ = 1}`.
* `TauCeti.PhiNAlgebra.ofFrobenius`: a ring with a semilinear Frobenius and zero monodromy.
* `TauCeti.PhiNAlgebra.adjoinLog`: the polynomial ring `S₀[X]` with `φ(X) = c X`, `N = -d/dX`.

## Main results

* `TauCeti.PhiNAlgebra.adjoinLog_monodromy_eq_zero_iff`: the monodromy of `S₀[X]` has kernel `S₀`.

## References

* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  `C_st`-conjecture*, Duke Math. J. 174 (2025), §5.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994).
-/

public section

open Polynomial

namespace TauCeti

variable {E L : Type*} [CommRing E] [CommRing L] [Algebra E L]

/-- A **`(φ, N)`-algebra** over `(L, σ)`, for a scalar `c : L`: a commutative `L`-algebra `S` with
a `σ`-semilinear ring endomorphism `φ` and an `L`-linear derivation `N` with `N φ = c φ N`. The
ring of semistable periods is one for `c = p`. -/
@[ext]
structure PhiNAlgebra (σ : L ≃ₐ[E] L) (c : L) (S : Type*) [CommRing S] [Algebra L S] where
  /-- The Frobenius endomorphism. -/
  frobenius : S →+* S
  /-- The Frobenius is `σ`-semilinear. -/
  frobenius_algebraMap (a : L) : frobenius (algebraMap L S a) = algebraMap L S (σ a)
  /-- The monodromy derivation. -/
  monodromy : Derivation L S S
  /-- The Frobenius–monodromy relation `N φ = c φ N`. -/
  monodromy_frobenius (s : S) : monodromy (frobenius s) = c • frobenius (monodromy s)

namespace PhiNAlgebra

attribute [simp] frobenius_algebraMap monodromy_frobenius

variable {σ : L ≃ₐ[E] L} {c : L} {S : Type*} [CommRing S] [Algebra L S] (P : PhiNAlgebra σ c S)

@[simp]
theorem frobenius_smul (a : L) (s : S) : P.frobenius (a • s) = σ a • P.frobenius s := by
  simp [Algebra.smul_def]

/-- The Frobenius of a `(φ, N)`-algebra as a `σ`-semilinear map. -/
def semilinearFrobenius : S →ₛₗ[(σ : L →+* L)] S :=
  P.frobenius.toSemilinearMapOfAlgebra fun a ↦ by simp

@[simp]
theorem semilinearFrobenius_apply (s : S) : P.semilinearFrobenius s = P.frobenius s :=
  P.frobenius.toSemilinearMapOfAlgebra_apply _ s

section HorizontalFixedSubalgebra

variable [Algebra E S] [IsScalarTower E L S]

/-- The Frobenius fixes the coefficients `E`, as `σ` does. -/
@[simp]
theorem frobenius_algebraMap_coeff (e : E) : P.frobenius (algebraMap E S e) = algebraMap E S e := by
  rw [IsScalarTower.algebraMap_apply E L S, frobenius_algebraMap, AlgEquiv.commutes]

variable (E) in
/-- The `E`-subalgebra `S^{N = 0, φ = 1}` of a `(φ, N)`-algebra. For the ring of semistable
periods it is `B_e = B_cris^{φ = 1}`, the ring of functions on the Fargues–Fontaine curve
punctured at `∞`. -/
def horizontalFixedSubalgebra : Subalgebra E S :=
  P.monodromy.kerSubalgebra.restrictScalars E ⊓
    AlgHom.equalizer { P.frobenius with commutes' := P.frobenius_algebraMap_coeff } (AlgHom.id E S)

@[simp]
theorem mem_horizontalFixedSubalgebra_iff {s : S} :
    s ∈ P.horizontalFixedSubalgebra E ↔ P.monodromy s = 0 ∧ P.frobenius s = s := by
  simp [horizontalFixedSubalgebra]

end HorizontalFixedSubalgebra

section Constructions

variable {S₀ : Type*} [CommRing S₀] [Algebra L S₀] {φ₀ : S₀ →+* S₀}
  (hφ₀ : ∀ a : L, φ₀ (algebraMap L S₀ a) = algebraMap L S₀ (σ a))

variable (c φ₀) in
/-- An `L`-algebra with a `σ`-semilinear endomorphism, as a `(φ, N)`-algebra with zero monodromy.
The ring of crystalline periods is one. -/
def ofFrobenius : PhiNAlgebra σ c S₀ where
  frobenius := φ₀
  frobenius_algebraMap := hφ₀
  monodromy := 0
  monodromy_frobenius _ := by simp

@[simp]
theorem ofFrobenius_frobenius : (ofFrobenius c φ₀ hφ₀).frobenius = φ₀ := (rfl)

@[simp]
theorem ofFrobenius_monodromy : (ofFrobenius c φ₀ hφ₀).monodromy = 0 := (rfl)

variable (c φ₀) in
/-- **Adjoining a logarithm.** For an `L`-algebra `S₀` with a `σ`-semilinear endomorphism `φ₀`, the
polynomial ring `S₀[X]` is a `(φ, N)`-algebra with `φ` extending `φ₀` by `φ(X) = c X`, and
`N = -d/dX`. This is Fontaine's presentation `B_st = B_cris[u]`, with `c = p`. -/
noncomputable def adjoinLog : PhiNAlgebra σ c S₀[X] where
  frobenius := (compRingHom (C (algebraMap L S₀ c) * X)).comp (mapRingHom φ₀)
  frobenius_algebraMap a := by simp [Polynomial.algebraMap_apply, hφ₀]
  monodromy := -(derivative' (R := S₀)).restrictScalars L
  monodromy_frobenius f := by
    simp [derivative', derivative_comp, derivative_map, Algebra.smul_def,
      Polynomial.algebraMap_apply]

@[simp]
theorem adjoinLog_frobenius_C (s : S₀) : (adjoinLog c φ₀ hφ₀).frobenius (C s) = C (φ₀ s) := by
  simp [adjoinLog]

/-- The Frobenius multiplies the adjoined logarithm by `c`. -/
@[simp]
theorem adjoinLog_frobenius_X : (adjoinLog c φ₀ hφ₀).frobenius X = c • X := by
  simp [adjoinLog, Algebra.smul_def, Polynomial.algebraMap_apply]

/-- The monodromy of `S₀[X]` is `-d/dX`. -/
@[simp]
theorem adjoinLog_monodromy_apply (f : S₀[X]) :
    (adjoinLog c φ₀ hφ₀).monodromy f = -derivative f := by
  simp [adjoinLog, derivative']

/-- **The kernel of the monodromy** of `S₀[X]` is `S₀` if `S₀` has no additive torsion: this is
`B_st^{N = 0} = B_cris`. -/
theorem adjoinLog_monodromy_eq_zero_iff [HasUniqueDiv S₀] {f : S₀[X]} :
    (adjoinLog c φ₀ hφ₀).monodromy f = 0 ↔ ∃ s, C s = f := by
  rw [adjoinLog_monodromy_apply, neg_eq_zero]
  exact ⟨fun h ↦ ⟨f.coeff 0, (eq_C_of_derivative_eq_zero h).symm⟩, by rintro ⟨s, rfl⟩; simp⟩

end Constructions

end PhiNAlgebra

end TauCeti
