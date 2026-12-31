/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Henselian
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.RingTheory.Henselian.Section
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Polynomial.UniversalFactorizationRing
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Lifting coprime factorizations along a Henselian pair

Let `(R, I)` be a Henselian pair and let `p` be a monic polynomial over `R`. Every factorization
`p ≡ g₀ h₀ (mod I)` into coprime monic polynomials over `R ⧸ I` lifts to a factorization
`p = g h` into monic polynomials over `R` with `g ≡ g₀` and `h ≡ h₀`, and this lift is unique.
So does every factorization into finitely many pairwise coprime monic polynomials. Existence of
such lifts, together with `I` lying in the Jacobson radical, is the definition of a Henselian pair
in the Stacks Project; uniqueness is a consequence. Mathlib's `HenselianRing`
instead asks for lifts of simple roots, which are the factorizations with `g₀` linear. The two
agree (`TauCeti.henselianRing_iff_forall_exists_monic_mul_eq`).

## Main results

* `Ideal.existsUnique_monic_mul_eq`: over a Henselian pair, a factorization into coprime monic
  polynomials modulo `I` lifts uniquely to a factorization into monic polynomials.
* `RingHom.existsUnique_monic_mul_eq_of_surjective`: the same along a surjection `φ : R →+* S`
  whose kernel is Henselian, with the factorization given over `S`.
* `RingHom.existsUnique_monic_prod_eq_of_surjective` and `Ideal.existsUnique_monic_prod_eq`: a
  factorization into finitely many pairwise coprime monic polynomials lifts uniquely, by induction
  on the number of factors.
* `TauCeti.henselianRing_of_forall_exists_monic_mul_eq`: if `I` lies in the Jacobson radical and
  coprime monic factorizations modulo `I` lift, then `(R, I)` is Henselian.
* `TauCeti.henselianRing_iff_forall_exists_monic_mul_eq`: a pair `(R, I)` is Henselian if and only
  if `I` lies in the Jacobson radical and coprime monic factorizations modulo `I` lift.
* `Polynomial.Splits.of_splits_map_of_separable_map`: a polynomial with unit leading coefficient
  whose reduction is separable and splits into linear factors itself splits into linear factors.

## Implementation notes

Factorizations of `p` into coprime monic factors of given degrees are the points of Mathlib's
`Polynomial.UniversalCoprimeFactorizationRing` (Andrew Yang), an étale `R`-algebra. Sections of an
étale algebra lift uniquely along a Henselian pair (`TauCeti.HenselianRing.comp_bijective`), and
this is the lift of factorizations. Coprimality of the lifted factors comes from
`Polynomial.isCoprime_of_isCoprime_map`.

## References

* [Stacks Project, Definition 15.11.1](https://stacks.math.columbia.edu/tag/09XE).
* [Stacks Project, Lemma 15.11.6](https://stacks.math.columbia.edu/tag/09XI).
-/

public section

open Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) [HenselianRing R I]

/-- **Coprime factorizations lift along a Henselian pair.** If `(R, I)` is Henselian and the
reduction of a monic polynomial `p` modulo `I` is a product `g₀ h₀` of coprime monic polynomials,
then there is exactly one pair of monic polynomials `g`, `h` over `R` with `p = g h`, `g ≡ g₀` and
`h ≡ h₀` modulo `I`. -/
@[stacks 09XE "the factorizations of Definition 15.11.1 lift, uniquely"]
theorem existsUnique_monic_mul_eq {p : R[X]} (hp : p.Monic) {g₀ h₀ : (R ⧸ I)[X]}
    (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hgh₀ : IsCoprime g₀ h₀)
    (hp₀ : p.map (Ideal.Quotient.mk I) = g₀ * h₀) :
    ∃! gh : R[X] × R[X], gh.1.Monic ∧ gh.2.Monic ∧ gh.1 * gh.2 = p ∧
      gh.1.map (Ideal.Quotient.mk I) = g₀ ∧ gh.2.map (Ideal.Quotient.mk I) = h₀ := by
  have hjac : I ≤ Ring.jacobson R := HenselianRing.jac
  cases subsingleton_or_nontrivial (R ⧸ I) with
  | inl _ =>
    have := Ideal.subsingleton_of_le_jacobson hjac
    exact ⟨(1, 1), ⟨monic_of_subsingleton _, monic_of_subsingleton _, Subsingleton.elim _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
  | inr _ =>
  set m := g₀.natDegree
  set k := h₀.natDegree
  have hn : p.natDegree = m + k := by
    rw [← hp.natDegree_map (Ideal.Quotient.mk I), hp₀, hg₀.natDegree_mul hh₀]
  let P : MonicDegreeEq R p.natDegree := .mk p hp rfl
  let A := UniversalCoprimeFactorizationRing m k hn P
  -- The given factorization modulo `I` is a point of `A` with values in `R ⧸ I`.
  let ψ : A →ₐ[R] R ⧸ I := (UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I) m k hn P).symm
    ⟨(.mk g₀ hg₀ rfl, .mk h₀ hh₀ rfl), by simpa [P] using hp₀.symm, hgh₀⟩
  -- A factorization over `R` with the given reductions is a point of `A` lifting `ψ`.
  have hpoint : ∀ gh : R[X] × R[X], gh.1.Monic → gh.2.Monic → gh.1 * gh.2 = p →
      gh.1.map (Ideal.Quotient.mk I) = g₀ → gh.2.map (Ideal.Quotient.mk I) = h₀ →
      ∃ φ : A →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp φ = ψ ∧
        ((UniversalCoprimeFactorizationRing.homEquiv R m k hn P φ).val.1.val,
          (UniversalCoprimeFactorizationRing.homEquiv R m k hn P φ).val.2.val) = gh := by
    rintro ⟨g, h⟩ hg hh hgh hgmap hhmap
    have hgdeg : g.natDegree = m := by rw [← hg.natDegree_map (Ideal.Quotient.mk I), hgmap]
    have hhdeg : h.natDegree = k := by rw [← hh.natDegree_map (Ideal.Quotient.mk I), hhmap]
    have hcop : IsCoprime g h :=
      Polynomial.isCoprime_of_isCoprime_map hjac hg (by rwa [hgmap, hhmap])
    refine ⟨(UniversalCoprimeFactorizationRing.homEquiv R m k hn P).symm
      ⟨(.mk g hg hgdeg, .mk h hh hhdeg), by simpa [P] using hgh, hcop⟩, ?_, by simp⟩
    apply (UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I) m k hn P).injective
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · simp [UniversalCoprimeFactorizationRing.homEquiv_mkₐ_comp_fst I m k hn P _, ψ,
        hgmap]
    · simp [UniversalCoprimeFactorizationRing.homEquiv_mkₐ_comp_snd I m k hn P _, ψ,
        hhmap]
  obtain ⟨φ, hφ⟩ := (TauCeti.HenselianRing.comp_bijective I (A := A)).2 ψ
  set q := UniversalCoprimeFactorizationRing.homEquiv R m k hn P φ
  have hq₀ := congrArg (fun φ ↦ (UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I) m k hn P φ).val)
    hφ
  simp only [ψ, Equiv.apply_symm_apply] at hq₀
  refine ⟨(q.val.1.val, q.val.2.val), ⟨q.val.1.monic, q.val.2.monic, by simpa
      [P] using q.property.1, ?_, ?_⟩, ?_⟩
  · simpa [q, UniversalCoprimeFactorizationRing.homEquiv_mkₐ_comp_fst I m k hn P φ]
      using congr(($hq₀).1.val)
  · simpa [q, UniversalCoprimeFactorizationRing.homEquiv_mkₐ_comp_snd I m k hn P φ]
      using congr(($hq₀).2.val)
  · rintro gh ⟨hg, hh, hgh, hgmap, hhmap⟩
    obtain ⟨φ', hφ', rfl⟩ := hpoint gh hg hh hgh hgmap hhmap
    rw [(TauCeti.HenselianRing.comp_bijective I (A := A)).1 (hφ'.trans hφ.symm)]

/-- **Coprime factorizations lift along a Henselian pair.** The existence half of
`Ideal.existsUnique_monic_mul_eq`, recording that the lifted factors are again
coprime. -/
theorem exists_monic_mul_eq {p : R[X]} (hp : p.Monic) {g₀ h₀ : (R ⧸ I)[X]}
    (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hgh₀ : IsCoprime g₀ h₀)
    (hp₀ : p.map (Ideal.Quotient.mk I) = g₀ * h₀) :
    ∃ g h : R[X], g.Monic ∧ h.Monic ∧ g * h = p ∧ IsCoprime g h ∧
      g.map (Ideal.Quotient.mk I) = g₀ ∧ h.map (Ideal.Quotient.mk I) = h₀ := by
  obtain ⟨⟨g, h⟩, ⟨hg, hh, hgh, hgmap, hhmap⟩, -⟩ :=
    I.existsUnique_monic_mul_eq hp hg₀ hh₀ hgh₀ hp₀
  exact ⟨g, h, hg, hh, hgh, Polynomial.isCoprime_of_isCoprime_map HenselianRing.jac hg
    (by rwa [hgmap, hhmap]), hgmap, hhmap⟩

end Ideal

namespace TauCeti

/-- **Henselian pairs from lifted factorizations.** If `I` lies in the Jacobson radical of `R` and
every factorization of a monic polynomial modulo `I` into coprime monic polynomials lifts to a
factorization over `R`, then `(R, I)` is Henselian: a simple root `a₀` modulo `I` of `p` splits off
the coprime factor `X - a₀`, whose lift is `X - a` for a root `a ≡ a₀` of `p`. -/
theorem henselianRing_of_forall_exists_monic_mul_eq {R : Type*} [CommRing R] {I : Ideal R}
    (hjac : I ≤ Ring.jacobson R)
    (H : ∀ p : R[X], p.Monic → ∀ g₀ h₀ : (R ⧸ I)[X], g₀.Monic → h₀.Monic → IsCoprime g₀ h₀ →
      p.map (Ideal.Quotient.mk I) = g₀ * h₀ →
      ∃ g h : R[X], g.Monic ∧ h.Monic ∧ g * h = p ∧
        g.map (Ideal.Quotient.mk I) = g₀ ∧ h.map (Ideal.Quotient.mk I) = h₀) :
    HenselianRing R I where
  jac := hjac
  is_henselian p hp a₀ hpa₀ hunit := by
    cases subsingleton_or_nontrivial (R ⧸ I) with
    | inl _ =>
      have := Ideal.subsingleton_of_le_jacobson hjac
      exact ⟨a₀, Subsingleton.elim _ _, Subsingleton.elim (a₀ - a₀) 0 ▸ I.zero_mem⟩
    | inr _ =>
    -- Modulo `I`, the simple root `a₀` splits off the coprime factor `X - a₀`.
    set π := Ideal.Quotient.mk I
    set q₀ := p.map π /ₘ (X - C (π a₀))
    have hroot : (p.map π).IsRoot (π a₀) := by
      rw [IsRoot, eval_map_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hpa₀
    have hfac : p.map π = (X - C (π a₀)) * q₀ := (mul_divByMonic_eq_iff_isRoot.mpr hroot).symm
    have hcop : IsCoprime (X - C (π a₀)) q₀ := by simpa [q₀, π] using hunit
    obtain ⟨g, h, hg, -, hgh, hgmap, -⟩ := H p hp _ q₀ (monic_X_sub_C _)
      ((monic_X_sub_C _).of_mul_monic_left (hfac ▸ hp.map π)) hcop hfac
    -- The lift of `X - a₀` is `X - a` for a root `a ≡ a₀` of `p`.
    have hgdeg : g.natDegree = 1 := by
      rw [← hg.natDegree_map π, hgmap, natDegree_X_sub_C]
    have hga : g = X - C (-g.coeff 0) := by
      rw [map_neg, sub_neg_eq_add]
      exact hg.eq_X_add_C hgdeg
    refine ⟨-g.coeff 0, ?_, ?_⟩
    · rw [IsRoot, ← hgh, eval_mul, hga]
      simp
    · rw [← Ideal.Quotient.eq, map_neg]
      have := congrArg (fun r : (R ⧸ I)[X] ↦ r.coeff 0) hgmap
      simp only [coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at this
      rw [this, neg_neg]

/-- **Henselian pairs lift coprime factorizations.** A pair `(R, I)` is Henselian if and only if
`I` lies in the Jacobson radical and every factorization of a monic polynomial modulo `I` into
coprime monic polynomials lifts to a factorization over `R`. The right-hand side is the definition
of a Henselian pair in the Stacks Project. -/
@[stacks 09XE "agrees with Mathlib's `HenselianRing`"]
theorem henselianRing_iff_forall_exists_monic_mul_eq {R : Type*} [CommRing R] {I : Ideal R} :
    HenselianRing R I ↔ I ≤ Ring.jacobson R ∧
      ∀ p : R[X], p.Monic → ∀ g₀ h₀ : (R ⧸ I)[X], g₀.Monic → h₀.Monic → IsCoprime g₀ h₀ →
        p.map (Ideal.Quotient.mk I) = g₀ * h₀ →
        ∃ g h : R[X], g.Monic ∧ h.Monic ∧ g * h = p ∧
          g.map (Ideal.Quotient.mk I) = g₀ ∧ h.map (Ideal.Quotient.mk I) = h₀ := by
  refine ⟨fun _ ↦ ⟨HenselianRing.jac, fun p hp g₀ h₀ hg₀ hh₀ hgh₀ hp₀ ↦ ?_⟩,
    fun ⟨hjac, H⟩ ↦ henselianRing_of_forall_exists_monic_mul_eq hjac H⟩
  obtain ⟨g, h, hg, hh, hgh, -, hgmap, hhmap⟩ :=
    I.exists_monic_mul_eq hp hg₀ hh₀ hgh₀ hp₀
  exact ⟨g, h, hg, hh, hgh, hgmap, hhmap⟩

end TauCeti

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S} [HenselianRing R (RingHom.ker φ)]

/-- The monic case of `Polynomial.Splits.of_splits_map_of_separable_map`, with the linear factors of
the reduction as an explicit multiset to induct on. -/
private theorem splits_of_map_eq_multiset_prod (hφ : Function.Surjective φ) (m : Multiset S) :
    ∀ {p : R[X]}, p.Monic → p.map φ = (m.map (X + C ·)).prod → (p.map φ).Separable →
      p.Splits := by
  induction m using Multiset.induction_on with
  | empty =>
    intro p hp hm _
    cases subsingleton_or_nontrivial S with
    | inl _ =>
      have := (RingHom.quotientKerEquivOfSurjective hφ).injective.subsingleton
      have := Ideal.subsingleton_of_le_jacobson (HenselianRing.jac (I := RingHom.ker φ))
      exact Subsingleton.elim 1 p ▸ .one
    | inr _ =>
      refine .of_natDegree_eq_zero ?_
      rw [← hp.natDegree_map φ, hm, Multiset.map_zero, Multiset.prod_zero, natDegree_one]
  | cons b m ih =>
    intro p hp hm hsep
    rw [Multiset.map_cons, Multiset.prod_cons] at hm
    -- `-b` is a simple root of the reduction, so it lifts to a root `a` of `p`.
    obtain ⟨a₀, ha₀⟩ := hφ (-b)
    have hroot : (p.map φ).eval (φ a₀) = 0 := by simp [hm, ha₀]
    have hunit : IsUnit (φ (p.derivative.eval a₀)) := by
      have := (separable_def _).mp hsep |>.map (evalRingHom (φ a₀))
      rwa [coe_evalRingHom, hroot, isCoprime_zero_left, derivative_map, eval_map_apply] at this
    obtain ⟨a, ha, haa₀⟩ := HenselianRing.exists_isRoot (I := RingHom.ker φ) (f := p) (a₀ := a₀)
      (by rwa [RingHom.mem_ker, ← eval_map_apply])
      (by simpa using hunit.map (RingHom.quotientKerEquivOfSurjective hφ).symm)
    have hab : φ a = -b := by rwa [RingHom.mem_ker, map_sub, sub_eq_zero, ha₀] at haa₀
    -- Split off `X - a` and apply the induction hypothesis to the cofactor.
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr ha
    have hq : q.map φ = (m.map (X + C ·)).prod := by
      refine (monic_X_add_C b).isRegular.left ?_
      simpa [hab] using hm
    rw [Polynomial.map_mul] at hsep
    exact (Splits.X_sub_C a).mul
      (ih ((monic_X_sub_C a).of_mul_monic_left hp) hq hsep.of_mul_right)

/-- **Split separable reductions lift along a Henselian pair.** Let `φ : R →+* S` be surjective
with `(R, ker φ)` Henselian, and let `p` be a polynomial over `R` with unit leading coefficient. If
the reduction `p.map φ` is separable and splits into linear factors over `S`, then `p` splits into
linear factors over `R`.

The leading coefficient has to be a unit: over `K⟦t⟧` the reduction of `t X ^ 2 + X` modulo `t` is
`X`, but the factor `t X + 1` has no root. -/
theorem Splits.of_splits_map_of_separable_map (hφ : Function.Surjective φ) {p : R[X]}
    (hs : (p.map φ).Splits) (hsep : (p.map φ).Separable) (hp : IsUnit p.leadingCoeff) :
    p.Splits := by
  obtain ⟨u, hu⟩ := hp
  have hq : (C (↑u⁻¹ : R) * p).Monic := by
    rw [Monic, leadingCoeff_C_mul_of_isUnit u⁻¹.isUnit, ← hu, Units.inv_mul]
  have hmap : (C (↑u⁻¹ : R) * p).map φ = C (φ ↑u⁻¹) * p.map φ := by simp
  have hsplits := hs.C_mul (φ ↑u⁻¹)
  rw [← hmap] at hsplits
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset'.mp hsplits
  rw [(hq.map φ).leadingCoeff, C_1, one_mul] at hm
  have h := splits_of_map_eq_multiset_prod hφ m hq hm
    (hmap ▸ hsep.unit_mul (isUnit_C.mpr (u⁻¹.isUnit.map φ)))
  simpa [← mul_assoc, ← C_mul] using h.C_mul (u : R)

end Polynomial

namespace RingHom

open Function

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) [HenselianRing R (RingHom.ker φ)]

/-- **Coprime factorizations lift along a surjection with Henselian kernel.** Let `φ : R →+* S` be
surjective with `(R, ker φ)` Henselian. If the reduction `p.map φ` of a monic polynomial `p` is a
product `g₀ h₀` of coprime monic polynomials over `S`, then there is exactly one pair of monic
polynomials `g`, `h` over `R` with `p = g h`, `g.map φ = g₀` and `h.map φ = h₀`. This is
`Ideal.existsUnique_monic_mul_eq` for `ker φ`, with `R ⧸ ker φ` identified with `S`. -/
theorem existsUnique_monic_mul_eq_of_surjective (hφ : Function.Surjective φ) {p : R[X]}
    (hp : p.Monic) {g₀ h₀ : S[X]} (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hgh₀ : IsCoprime g₀ h₀)
    (hp₀ : p.map φ = g₀ * h₀) :
    ∃! gh : R[X] × R[X], gh.1.Monic ∧ gh.2.Monic ∧ gh.1 * gh.2 = p ∧
      gh.1.map φ = g₀ ∧ gh.2.map φ = h₀ := by
  set e := RingHom.quotientKerEquivOfSurjective hφ
  -- Reducing modulo `ker φ` is `φ` followed by `e.symm`, which is injective on polynomials.
  have hiff (q : R[X]) (g : S[X]) :
      q.map (Ideal.Quotient.mk (RingHom.ker φ)) = g.map (e.symm : S →+* _) ↔
      q.map φ = g := by
    rw [← RingHom.quotientKerEquivOfSurjective_symm_comp hφ, ← Polynomial.map_map]
    exact (Polynomial.map_injective _ e.symm.injective).eq_iff
  refine (existsUnique_congr fun gh ↦ ?_).mp <| (RingHom.ker φ).existsUnique_monic_mul_eq hp
    (hg₀.map (e.symm : S →+* _)) (hh₀.map (e.symm : S →+* _))
    (by simpa using hgh₀.map (Polynomial.mapRingHom (e.symm : S →+* R ⧸ RingHom.ker φ)))
    (by rw [← Polynomial.map_mul]; exact (hiff p _).mpr hp₀)
  rw [hiff, hiff]

/-- **Pairwise coprime factorizations lift along a surjection with Henselian kernel**, a finset at
a time: the induction behind `RingHom.existsUnique_monic_prod_eq_of_surjective`. -/
private theorem exists_monic_prod_eq_of_surjective (hφ : Function.Surjective φ) {ι : Type*}
    {g₀ : ι → S[X]} (hg₀ : ∀ i, (g₀ i).Monic) (hcop : Pairwise (IsCoprime on g₀))
    (s : Finset ι) {p : R[X]} (hp : p.Monic) (hp₀ : p.map φ = ∏ i ∈ s, g₀ i) :
    ∃ g : ι → R[X], (∀ i ∈ s, (g i).Monic) ∧ ∏ i ∈ s, g i = p ∧ ∀ i ∈ s, (g i).map φ = g₀ i := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    -- `(1, p)` and `(p, 1)` both lift `1 * 1`, so uniqueness forces `p = 1`.
    rw [Finset.prod_empty] at hp₀
    have h := (φ.existsUnique_monic_mul_eq_of_surjective hφ hp monic_one monic_one
      isCoprime_one_left (by rw [hp₀, one_mul])).unique (y₁ := (1, p)) (y₂ := (p, 1))
      ⟨monic_one, hp, one_mul p, Polynomial.map_one φ, hp₀⟩
      ⟨hp, monic_one, mul_one p, hp₀, Polynomial.map_one φ⟩
    exact ⟨fun _ ↦ 1, by simp, by simpa using congrArg Prod.fst h, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hp₀
    -- Split off the factor at `a`, then lift the cofactor over `s`.
    obtain ⟨⟨G, H⟩, ⟨hG, hH, hGH, hGmap, hHmap⟩, -⟩ := φ.existsUnique_monic_mul_eq_of_surjective hφ
      hp (hg₀ a) (monic_prod_of_monic _ _ fun i _ ↦ hg₀ i)
      (IsCoprime.prod_right fun i hi ↦ hcop (ne_of_mem_of_not_mem hi ha).symm) hp₀
    obtain ⟨g, hg, hprod, hmap⟩ := ih hH hHmap
    have hne (i : ι) (hi : i ∈ s) : update g a G i = g i :=
      update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
    refine ⟨update g a G, ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, forall_eq_or_imp, update_self]
      exact ⟨hG, fun i hi ↦ hne i hi ▸ hg i hi⟩
    · rw [Finset.prod_insert ha, Finset.prod_congr rfl hne, hprod, update_self, hGH]
    · simp only [Finset.mem_insert, forall_eq_or_imp, update_self]
      exact ⟨hGmap, fun i hi ↦ hne i hi ▸ hmap i hi⟩

/-- **Uniqueness of lifted pairwise coprime factorizations**, a finset at a time: two families of
monic lifts of the same pairwise coprime reductions with the same product agree on `s`. -/
private theorem eqOn_of_prod_eq_of_surjective (hφ : Function.Surjective φ) {ι : Type*}
    (s : Finset ι) {g g' : ι → R[X]} (hg : ∀ i ∈ s, (g i).Monic)
    (hg' : ∀ i ∈ s, (g' i).Monic) (hcop : (s : Set ι).Pairwise (IsCoprime on fun i ↦ (g i).map φ))
    (hmap : ∀ i ∈ s, (g' i).map φ = (g i).map φ) (hprod : ∏ i ∈ s, g' i = ∏ i ∈ s, g i) :
    ∀ i ∈ s, g' i = g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hg hg' hmap ⊢
    rw [Finset.coe_insert, Set.pairwise_insert_of_notMem (by exact_mod_cast ha)] at hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha] at hprod
    have hs : ∀ i ∈ s, (g i).Monic := hg.2
    -- Both `(g a, ∏ g)` and `(g' a, ∏ g')` lift `g a * ∏ g` with the same coprime reductions.
    have h := (φ.existsUnique_monic_mul_eq_of_surjective hφ
      (hg.1.mul (monic_prod_of_monic _ _ hs)) (hg.1.map φ)
      (monic_prod_of_monic _ _ fun i hi ↦ (hs i hi).map φ)
      (IsCoprime.prod_right fun i hi ↦ (hcop.2 i hi).1)
      (by rw [Polynomial.map_mul, Polynomial.map_prod])).unique
      (y₁ := (g' a, ∏ i ∈ s, g' i)) (y₂ := (g a, ∏ i ∈ s, g i))
      ⟨hg'.1, monic_prod_of_monic _ _ hg'.2, hprod, hmap.1,
        by rw [Polynomial.map_prod]; exact Finset.prod_congr rfl hmap.2⟩
      ⟨hg.1, monic_prod_of_monic _ _ hs, rfl, rfl, Polynomial.map_prod φ g s⟩
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1, ih hs hg'.2 hcop.1 hmap.2 h.2⟩

/-- **Pairwise coprime factorizations lift along a surjection with Henselian kernel.** Let
`φ : R →+* S` be surjective with `(R, ker φ)` Henselian, and let `p` be a monic polynomial over `R`
whose reduction `p.map φ` is a product `∏ i, g₀ i` of finitely many pairwise coprime monic
polynomials. Then there is exactly one family of monic polynomials `g i` over `R` with
`p = ∏ i, g i` and `(g i).map φ = g₀ i` for every `i`. Factors of degree zero, which are `1`, are
allowed. -/
theorem existsUnique_monic_prod_eq_of_surjective (hφ : Function.Surjective φ) {ι : Type*}
    [Fintype ι] {p : R[X]} (hp : p.Monic) {g₀ : ι → S[X]} (hg₀ : ∀ i, (g₀ i).Monic)
    (hcop : Pairwise (IsCoprime on g₀)) (hp₀ : p.map φ = ∏ i, g₀ i) :
    ∃! g : ι → R[X], (∀ i, (g i).Monic) ∧ ∏ i, g i = p ∧ ∀ i, (g i).map φ = g₀ i := by
  obtain ⟨g, hg, hprod, hmap⟩ :=
    exists_monic_prod_eq_of_surjective φ hφ hg₀ hcop Finset.univ hp hp₀
  refine ⟨g, ⟨fun i ↦ hg i (Finset.mem_univ i), hprod, fun i ↦ hmap i (Finset.mem_univ i)⟩, ?_⟩
  rintro g' ⟨hg', hprod', hmap'⟩
  funext i
  refine eqOn_of_prod_eq_of_surjective φ hφ Finset.univ (fun i _ ↦ hg i (Finset.mem_univ i))
    (fun i _ ↦ hg' i) (fun i _ j _ hij ↦ ?_) (fun i _ ↦ ?_) (hprod'.trans hprod.symm) i
    (Finset.mem_univ i)
  · simpa only [Function.onFun, hmap i (Finset.mem_univ i), hmap j (Finset.mem_univ j)]
      using hcop hij
  · rw [hmap' i, hmap i (Finset.mem_univ i)]

end RingHom

namespace Ideal

open Function

variable {R : Type*} [CommRing R] (I : Ideal R) [HenselianRing R I]

/-- **Pairwise coprime factorizations lift along a Henselian pair.** If `(R, I)` is Henselian and
the reduction modulo `I` of a monic polynomial `p` is a product `∏ i, g₀ i` of finitely many
pairwise coprime monic polynomials, then there is exactly one family of monic polynomials `g i`
over `R` with `p = ∏ i, g i` and `g i ≡ g₀ i` modulo `I` for every `i`. -/
theorem existsUnique_monic_prod_eq {ι : Type*} [Fintype ι] {p : R[X]} (hp : p.Monic)
    {g₀ : ι → (R ⧸ I)[X]} (hg₀ : ∀ i, (g₀ i).Monic) (hcop : Pairwise (IsCoprime on g₀))
    (hp₀ : p.map (Ideal.Quotient.mk I) = ∏ i, g₀ i) :
    ∃! g : ι → R[X], (∀ i, (g i).Monic) ∧ ∏ i, g i = p ∧
      ∀ i, (g i).map (Ideal.Quotient.mk I) = g₀ i := by
  have : HenselianRing R (RingHom.ker (Ideal.Quotient.mk I)) := by rwa [Ideal.mk_ker]
  exact (Ideal.Quotient.mk I).existsUnique_monic_prod_eq_of_surjective
    Ideal.Quotient.mk_surjective hp hg₀ hcop hp₀

end Ideal
