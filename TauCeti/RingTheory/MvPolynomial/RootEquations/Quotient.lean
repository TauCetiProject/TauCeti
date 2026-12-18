/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.MvPolynomial.RootEquations.Basic
import Mathlib.RingTheory.Polynomial.Basic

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

/-- Reducing a polynomial quotient modulo a coefficient ideal is equivalent to taking
the quotient of the reduced polynomial ring by the reduced relations. -/
noncomputable def quotQuotEquivQuotMap (I : Ideal (MvPolynomial σ R)) (J : Ideal R) :
    let i := algebraMap R (MvPolynomial σ R ⧸ I)
    letI := Ideal.Quotient.algebraQuotientOfLEComap (P := J.map i) Ideal.le_comap_map
    ((MvPolynomial σ R ⧸ I) ⧸ J.map i) ≃ₐ[R ⧸ J]
      MvPolynomial σ (R ⧸ J) ⧸ I.map (map (Ideal.Quotient.mk J)) := by
  let i := algebraMap R (MvPolynomial σ R ⧸ I)
  letI := Ideal.Quotient.algebraQuotientOfLEComap (P := J.map i) Ideal.le_comap_map
  let g : MvPolynomial σ R →+* MvPolynomial σ (R ⧸ J) := map (Ideal.Quotient.mk J)
  let φ := (Ideal.Quotient.mk (I.map g)).comp g
  have hg : Function.Surjective g := map_surjective _ Ideal.Quotient.mk_surjective
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp hg
  have hker : RingHom.ker φ = I ⊔ J.map C := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective g hg,
      ← RingHom.ker, ker_map, Ideal.mk_ker]
  have hJ : J.map i = (J.map C).map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_map, ← algebraMap_eq, Ideal.Quotient.mk_comp_algebraMap]
  refine AlgEquiv.ofCommutes (((Ideal.quotEquivOfEq hJ).trans
    (DoubleQuot.quotQuotEquivQuotSup I (J.map C))).trans
      ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ))) ?_
  intro r
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  -- The equivalence sends the class of `x` to `φ x`, and the `R ⧸ J`-algebra structure of the
  -- source is `Ideal.quotientMap` by definition of `algebraQuotientOfLEComap`.
  change φ (C r) = Ideal.Quotient.mk _ (C (Ideal.Quotient.mk J r))
  simp [φ, g]

@[simp]
theorem quotQuotEquivQuotMap_mk_mk (I : Ideal (MvPolynomial σ R)) (J : Ideal R)
    (x : MvPolynomial σ R) :
    quotQuotEquivQuotMap I J (Ideal.Quotient.mk _ (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk _ (map (Ideal.Quotient.mk J) x) := by
  simp only [quotQuotEquivQuotMap, AlgEquiv.ofCommutes_apply, RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk]
  rw [← RingHom.comp_apply (Ideal.Quotient.mk _) (Ideal.Quotient.mk I) x,
    ← DoubleQuot.quotQuotMk.eq_1, DoubleQuot.quotQuotEquivQuotSup_quotQuotMk,
    Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk, RingHom.comp_apply]

/-- If each equation reduces modulo `t` to the `p`-th power of its variable for `p > 0`,
the presented algebra is faithfully flat over the base modulo every power of `t`. -/
theorem faithfullyFlat_quotientMap_rootEquations (p : ℕ) [NeZero p]
    (e : σ → MvPolynomial σ R) {t : R} (he : ∀ i, C t ∣ e i - X i ^ p) (n : ℕ) :
    let i := algebraMap R (MvPolynomial σ R ⧸ Ideal.span (Set.range e))
    let J := Ideal.span {t ^ n}
    RingHom.FaithfullyFlat (R := R ⧸ J) (S := _ ⧸ J.map i)
      (Ideal.quotientMap (J.map i) i Ideal.le_comap_map) := by
  let J := Ideal.span {t ^ n}
  let I := Ideal.span (Set.range e)
  let i := algebraMap R (MvPolynomial σ R ⧸ I)
  let alg := Ideal.Quotient.algebraQuotientOfLEComap (P := J.map i) Ideal.le_comap_map
  let := alg.toModule
  -- `algebraQuotientOfLEComap` is an abbreviation whose `algebraMap` is `Ideal.quotientMap`.
  change (algebraMap (R ⧸ J) ((MvPolynomial σ R ⧸ I) ⧸ J.map i)).FaithfullyFlat
  rw [RingHom.faithfullyFlat_algebraMap_iff]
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
  exact .of_linearEquiv _ _ (quotQuotEquivQuotMap I J).toLinearEquiv

end MvPolynomial
