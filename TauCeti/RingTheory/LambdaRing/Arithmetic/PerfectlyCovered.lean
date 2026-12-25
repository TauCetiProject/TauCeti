/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.LambdaRing.Arithmetic.MvPolynomial
public import TauCeti.RingTheory.LambdaRing.Arithmetic.Perfection

import TauCeti.Data.PNat.PrimesLift
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.MvPolynomial.Expand
import TauCeti.RingTheory.MvPolynomial.Flat
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.RingHom.Pure

/-!
# Perfectly covered `Λ`-rings

A commutative ring `A` with an arithmetic `Λ`-structure is *perfectly covered* if there is a
faithfully flat `Λ`-map from `A` to a perfect `Λ`-ring. The following are equivalent:

* `A` is perfectly covered;
* every Adams operation `ψ_n : A → A` is faithfully flat;
* the canonical map `A → A^perf` to the arithmetic perfection is faithfully flat.

The second condition is the definition used here
(`TauCeti.ArithmeticLambdaStructure.IsPerfectlyCovered`), because it does not involve a choice of
universe for the cover. If `f : A → B` is a faithfully flat `Λ`-map and every `ψ_n` of `B` is
faithfully flat, then so is `f ∘ ψ_n = ψ_n ∘ f`, and cancelling `f` shows that `ψ_n` is faithfully
flat on `A`. Conversely, if every `ψ_n` is faithfully flat, then `A^perf` is the union of copies of
`A`, the `n`-th of which is an `A`-algebra along `ψ_n`.

The additive group of a perfectly covered `Λ`-ring is torsion-free, since `n * a = 0` implies
`ψ_n(a) = 0` and `ψ_n` is injective. The same holds for every flat module and every flat algebra
over it. Torsion-freeness does not suffice to be perfectly covered.

Every perfect `Λ`-ring is perfectly covered, for instance `ℤ`, and so is the toric `Λ`-ring
`A[X_i : i ∈ σ]` over a perfectly covered `Λ`-ring `A`.

## Main definitions

* `TauCeti.ArithmeticLambdaStructure.IsPerfectlyCovered`: every Adams operation is faithfully flat.

## Main results

* `TauCeti.ArithmeticLambdaStructure.isPerfectlyCovered_iff_exists`: `A` is perfectly covered
  exactly when it has a faithfully flat `Λ`-map to a perfect `Λ`-ring.
* `TauCeti.ArithmeticLambdaStructure.isPerfectlyCovered_iff_faithfullyFlat_of`: `A` is perfectly
  covered exactly when `A → A^perf` is faithfully flat.
* `TauCeti.ArithmeticLambdaStructure.isPerfectlyCovered_iff_prime`: it suffices that the Adams
  operations at the primes are faithfully flat.
* `TauCeti.ArithmeticLambdaStructure.IsPerfectlyCovered.of_faithfullyFlat`: descent along
  faithfully flat `Λ`-maps.
* `TauCeti.ArithmeticLambdaStructure.IsPerfectlyCovered.hasUniqueDiv`,
  `TauCeti.ArithmeticLambdaStructure.IsPerfectlyCovered.hasUniqueDiv_of_flat`: a perfectly covered
  `Λ`-ring and its flat modules are torsion-free over `ℤ`.
* `TauCeti.ArithmeticLambdaStructure.isPerfectlyCovered_mvPolynomial_iff`: the toric `Λ`-ring
  `A[X_i : i ∈ σ]` is perfectly covered exactly when `A` is.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, Remark 2.47 and its
  footnote, p. 32.
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §1.22(e), p. 12.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 2.28, for the analogous torsion-freeness of a `δ`-ring.
-/

public section

noncomputable section

universe u

namespace TauCeti.ArithmeticLambdaStructure

open MonoidHom (PNatColimit)

variable {A B : Type*} [CommRing A] [CommRing B]

/-- A `Λ`-structure is **perfectly covered** if every Adams operation `ψ_n` is faithfully flat.
Equivalently, there is a faithfully flat `Λ`-map to a perfect `Λ`-ring
(`TauCeti.ArithmeticLambdaStructure.isPerfectlyCovered_iff_exists`). -/
def IsPerfectlyCovered (Λ : ArithmeticLambdaStructure A) : Prop :=
  ∀ n, (Λ.adams n).FaithfullyFlat

variable {Λ : ArithmeticLambdaStructure A} {Λ' : ArithmeticLambdaStructure B}

/-- A `Λ`-structure is perfectly covered exactly when all its Adams operations are faithfully
flat. -/
theorem isPerfectlyCovered_iff : Λ.IsPerfectlyCovered ↔ ∀ n, (Λ.adams n).FaithfullyFlat :=
  Iff.rfl

/-- The Adams operations of a perfectly covered `Λ`-structure are faithfully flat. -/
theorem IsPerfectlyCovered.faithfullyFlat (h : Λ.IsPerfectlyCovered) (n : ℕ+) :
    (Λ.adams n).FaithfullyFlat :=
  h n

/-- A `Λ`-structure is perfectly covered as soon as its Adams operations at the primes are
faithfully flat. -/
theorem isPerfectlyCovered_iff_prime :
    Λ.IsPerfectlyCovered ↔ ∀ p : ℕ+, p.Prime → (Λ.adams p).FaithfullyFlat := by
  refine ⟨fun h p _ ↦ h p, fun h n ↦ ?_⟩
  have hn : n ∈ Submonoid.closure {p : ℕ+ | p.Prime} := by simp [PNat.closure_setOf_prime]
  induction hn using Submonoid.closure_induction with
  | mem p hp => exact h p hp
  | one => exact Λ.adams_one ▸ .of_bijective Function.bijective_id
  | mul m n _ _ hm hn =>
    have hmn : Λ.adams (m * n) = (Λ.adams m).comp (Λ.adams n) :=
      RingHom.ext fun a ↦ (Λ.adams_adams m n a).symm
    exact hmn ▸ hn.comp hm

/-- Perfect `Λ`-rings are perfectly covered. -/
theorem IsPerfect.isPerfectlyCovered (h : Λ.IsPerfect) : Λ.IsPerfectlyCovered :=
  fun n ↦ .of_bijective (h.bijective n)

/-- **Descent.** If `A → B` is a faithfully flat `Λ`-map and `B` is perfectly covered, for instance
perfect, then `A` is perfectly covered. -/
theorem IsPerfectlyCovered.of_faithfullyFlat (h : Λ'.IsPerfectlyCovered)
    (f : ArithmeticLambdaHom Λ Λ') (hf : (f : A →+* B).FaithfullyFlat) :
    Λ.IsPerfectlyCovered := fun n ↦ by
  have hc : (f : A →+* B).comp (Λ.adams n) = (Λ'.adams n).comp f := RingHom.ext (f.map_adams n)
  exact .of_comp_of_isPure (hc ▸ hf.comp (h n)) hf.isPure

/-- A `Λ`-ring `A` is perfectly covered exactly when the canonical map `A → A^perf` to its
arithmetic perfection is faithfully flat. -/
theorem isPerfectlyCovered_iff_faithfullyFlat_of :
    Λ.IsPerfectlyCovered ↔ (PNatColimit.of Λ.adamsMonoidHom).FaithfullyFlat := by
  simp only [PNatColimit.faithfullyFlat_of_iff, adamsMonoidHom_apply, IsPerfectlyCovered]

/-- **Perfectly covered `Λ`-rings.** The Adams operations of a `Λ`-ring `A` are all faithfully flat
exactly when there is a faithfully flat `Λ`-map from `A` to a perfect `Λ`-ring. -/
theorem isPerfectlyCovered_iff_exists {A : Type u} [CommRing A] {Λ : ArithmeticLambdaStructure A} :
    Λ.IsPerfectlyCovered ↔ ∃ (B : Type u) (_ : CommRing B) (Λ' : ArithmeticLambdaStructure B)
      (f : ArithmeticLambdaHom Λ Λ'), Λ'.IsPerfect ∧ (f : A →+* B).FaithfullyFlat := by
  refine ⟨fun h ↦ ⟨Λ.Perfection, inferInstance, Λ.perfection, Perfection.ofHom Λ,
    isPerfect_perfection Λ, ?_⟩, fun ⟨B, _, Λ', f, hΛ', hf⟩ ↦
      hΛ'.isPerfectlyCovered.of_faithfullyFlat f hf⟩
  convert isPerfectlyCovered_iff_faithfullyFlat_of.1 h
  ext a
  simp

namespace IsPerfectlyCovered

/-- The additive group of a perfectly covered `Λ`-ring is torsion-free. -/
theorem hasUniqueDiv (h : Λ.IsPerfectlyCovered) : HasUniqueDiv A :=
  Λ.hasUniqueDiv_of_injective_adams_prime fun p _ ↦ (h p).injective

/-- The additive monoid of a flat module over a perfectly covered `Λ`-ring is torsion-free. This
applies in particular to flat algebras, which need not carry a `Λ`-structure. -/
theorem hasUniqueDiv_of_flat (h : Λ.IsPerfectlyCovered) (M : Type*) [AddCommMonoid M] [Module A M]
    [Module.Flat A M] : HasUniqueDiv M :=
  have := h.hasUniqueDiv
  Module.Flat.hasUniqueDiv A M

end IsPerfectlyCovered

/-! ### Toric polynomial algebras -/

/-- The toric `Λ`-ring `A[X_i : i ∈ σ]` is perfectly covered exactly when `A` is. -/
@[simp]
theorem isPerfectlyCovered_mvPolynomial_iff (σ : Type*) :
    (Λ.mvPolynomial σ).IsPerfectlyCovered ↔ Λ.IsPerfectlyCovered := by
  refine ⟨fun h ↦ h.of_faithfullyFlat (Λ.mvPolynomialC σ) ?_, fun h n ↦ ?_⟩
  · have hC : (Λ.mvPolynomialC σ : A →+* MvPolynomial σ A) = MvPolynomial.C := by ext; simp
    exact hC ▸ MvPolynomial.faithfullyFlat_C σ A
  · rw [mvPolynomial_adams]
    exact (MvPolynomial.faithfullyFlat_map σ (h n)).comp (MvPolynomial.faithfullyFlat_expand n.pos)

/-- The `Λ`-ring `ℤ` is perfect. -/
@[simp]
theorem isPerfect_int : int.IsPerfect :=
  isPerfect_iff.2 fun n ↦ by simpa using Function.bijective_id

/-- The `Λ`-ring `ℤ` is perfectly covered. -/
@[simp]
theorem isPerfectlyCovered_int : int.IsPerfectlyCovered :=
  isPerfect_int.isPerfectlyCovered

/-- The toric `Λ`-ring `ℤ[X_i : i ∈ σ]` is perfectly covered. -/
@[simp]
theorem isPerfectlyCovered_toric (σ : Type*) : (toric σ).IsPerfectlyCovered :=
  mvPolynomial_int (σ := σ) ▸ (isPerfectlyCovered_mvPolynomial_iff σ).2 isPerfectlyCovered_int

end TauCeti.ArithmeticLambdaStructure
