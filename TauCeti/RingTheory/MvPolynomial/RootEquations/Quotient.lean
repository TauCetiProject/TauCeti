/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.MvPolynomial.RootEquations.Basic
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic

/-!
# Faithful flatness of root equations modulo powers

A step toward adjoining roots as in Bhatt and Scholze, *Prisms and prismatic cohomology*,
Theorem 7.14, is to check faithful flatness modulo every power of an element `t`.
Reduction modulo `t ^ n` commutes with the presentation by generators and relations.
The reduced algebra has a basis by `MvPolynomial.basisQuotientRootEquations` since the image
of `t` is nilpotent. The constant monomial belongs to this basis, giving faithful flatness.
-/

public section

namespace MvPolynomial

variable {R σ : Type*} [CommRing R]

/-- If each equation reduces modulo `t` to the `p`-th power of its variable for `p > 0`,
the presented algebra is faithfully flat over the base modulo every power of `t`. -/
theorem faithfullyFlat_quotientMap_rootEquations (p : ℕ) [NeZero p]
    (e : σ → MvPolynomial σ R) {t : R} (he : ∀ i, C t ∣ e i - X i ^ p) (n : ℕ) :
    RingHom.FaithfullyFlat (R := R ⧸ Ideal.span {t ^ n})
      (S := _ ⧸ (Ideal.span {t ^ n}).map
        (algebraMap R (MvPolynomial σ R ⧸ Ideal.span (Set.range e))))
      (Ideal.quotientMap _ (algebraMap R _) Ideal.le_comap_map) := by
  let J := Ideal.span {t ^ n}
  let I := Ideal.span (Set.range e)
  have hi : Ideal.quotientMap (J.map (algebraMap R (MvPolynomial σ R ⧸ I))) (algebraMap R _)
      Ideal.le_comap_map = algebraMap (R ⧸ J) _ :=
    Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simp
  let g : MvPolynomial σ R →+* MvPolynomial σ (R ⧸ J) := map (Ideal.Quotient.mk J)
  have ht : IsNilpotent (Ideal.Quotient.mk J t) := by
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have he' : ∀ i, C (Ideal.Quotient.mk J t) ∣ g (e i) - X i ^ p := by
    intro i
    simpa [g] using map_dvd g (he i)
  have : Module.FaithfullyFlat (R ⧸ J) (MvPolynomial σ (R ⧸ J) ⧸ I.map g) := by
    rw [show I.map g = Ideal.span (Set.range (g ∘ e)) by
      rw [Set.range_comp, ← Ideal.map_span]]
    exact .of_linearEquiv _ _ (basisQuotientRootEquations p (g ∘ e) ht he').repr
  -- Name the module structure underlying the quotient algebra, which instance search misses.
  let := (Ideal.Quotient.algebraQuotientMapQuotient (p := J) (S := MvPolynomial σ R ⧸ I)).toModule
  rw [hi, RingHom.faithfullyFlat_algebraMap_iff]
  exact .of_linearEquiv _ _ (quotQuotEquivQuotMap I J).toLinearEquiv

end MvPolynomial
