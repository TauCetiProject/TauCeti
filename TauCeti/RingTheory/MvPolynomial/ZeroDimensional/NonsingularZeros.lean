/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Etale.JacobianOpen
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.Etale.Splitting
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Bezout
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Finiteness
import TauCeti.RingTheory.PowerSeries.Hensel
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Counting nonsingular zeros of a square system

Let `E₁, …, Eₙ` be polynomials in `n` variables over a field `k`. A *nonsingular zero* of the
system is a point `x ∈ kⁿ` at which every `Eᵢ` vanishes and the Jacobian determinant
`det (∂Eᵢ/∂xⱼ)` does not. There are finitely many of them, at most the product of the total degrees
of the `Eᵢ`
(`finite_setOf_forall_eval_eq_zero_and_eval_jacobian_ne_zero_and_ncard_le_prod_totalDegree`),
so at most `dⁿ` when every `Eᵢ` has total degree at most `d`
(`finite_setOf_forall_eval_eq_zero_and_eval_jacobian_ne_zero_and_ncard_le_pow`).

Unlike Bézout's theorem `TauCeti.MvPolynomial.finite_zeroLocus_and_ncard_le_prod_totalDegree`, no
hypothesis on the solutions at infinity is needed, and the zero locus may have components of
positive dimension besides the nonsingular zeros. The field need not be algebraically closed and
may have any characteristic. Nonsingular zeros are the points of the Jacobian-open algebra
`TauCeti.JacobianOpenAlgebra` (`TauCeti.JacobianOpenAlgebra.natCard_algHom_eq_ncard`), so this
bounds the number of its points with values in any field
(`TauCeti.JacobianOpenAlgebra.finite_algHom_and_natCard_le_pow`) and its dimension
(`TauCeti.JacobianOpenAlgebra.finrank_le_pow`); this is the geometric input of Couveignes' count of
number fields by systems of bounded integer equations.

## Main results

* `TauCeti.MvPolynomial.moduleFinite_quotient_span_map_add_C_mul_X_pow`: for forms `Gᵢ` over `k` of
  degrees `dᵢ` and an element `s` transcendental over `k`, the forms `Gᵢ + s xᵢ^dᵢ` have a
  finite-dimensional quotient.
* `TauCeti.MvPolynomial.finite_zeroLocus_span_map_add_C_mul_X_pow_and_ncard_le_prod_totalDegree`:
  hence, by Bézout's theorem, the deformed polynomials `Eᵢ + s xᵢ^deg Eᵢ` have at most
  `∏ᵢ deg Eᵢ` common zeros.
* `finite_setOf_forall_eval_eq_zero_and_eval_jacobian_ne_zero_and_ncard_le_prod_totalDegree`:
  a square system has finitely many nonsingular zeros, at most the product of the total degrees.
* `finite_setOf_forall_eval_eq_zero_and_eval_jacobian_ne_zero_and_ncard_le_pow`:
  at most `dⁿ` of them for equations of total degree at most `d`.
* `TauCeti.JacobianOpenAlgebra.finite_algHom_and_natCard_le_pow`: hence the Jacobian-open algebra of
  such a system has at most `dⁿ` points with values in a field, and
  `TauCeti.JacobianOpenAlgebra.finrank_le_pow`: it has dimension at most `dⁿ`.

## Implementation notes

The proof deforms the system to `Eᵢ + s xᵢ^dᵢ`, where `dᵢ` is the total degree of `Eᵢ` and `s` is
the variable of the power series ring `k⟦s⟧`. Up to the sign of `s`, this is the perturbation
behind Canny's generalised characteristic polynomial, which removes the solutions at infinity and
the excess components and recovers the original system at `s = 0`. Canny argues through the
resultant of the deformed system; the finiteness argument and the Hensel lift below are different.
Over the fraction field of `k⟦s⟧` the leading forms `Gᵢ + s xᵢ^dᵢ` have a finite-dimensional
quotient: multiplication by `s` preserves the span of the classes of the forms of a large degree
`m`, because each monomial of degree `m` is divisible by some `xᵢ^dᵢ`, so that span is zero, as `s`
is not integral over `k`. Bézout's theorem therefore bounds the zeros of the deformed system by
`∏ᵢ dᵢ`. By the multivariate Hensel lemma in the Henselian local ring `k⟦s⟧`
(`TauCeti.HenselianLocalRing.existsUnique_aeval_eq_zero`), each nonsingular zero of the original
system lifts to a zero of the deformed one with that residue, and distinct zeros have distinct
lifts.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §4, p. 496,
  for the bound on the number of nonsingular zeros in the count of number fields.
* D. Cox, J. Little, D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Springer GTM 185, 2005,
  Chapter 3, Theorem (5.5), p. 115, for Bézout's theorem without solutions at infinity.
* J. Canny, *Generalised characteristic polynomials*, J. Symbolic Comput. 9 (1990), 241–250, for
  the deformation `Eᵢ + s xᵢ^dᵢ`.
-/

public section

open MvPolynomial

namespace MvPolynomial

variable {k σ K : Type*} [Field k] [Field K] [Algebra k K] {s : K}

/-- The deformation `f + s xᵢ ^ deg f` of `f`, for `s` transcendental over `k`, has the same total
degree as `f`: the coefficient of `xᵢ ^ deg f` cannot cancel. -/
private theorem totalDegree_map_add_C_mul_X_pow (hs : Transcendental k s) (f : MvPolynomial σ k)
    (i : σ) : (map (algebraMap k K) f + C s * X i ^ f.totalDegree).totalDegree = f.totalDegree := by
  classical
  refine le_antisymm ((totalDegree_add _ _).trans (max_le (totalDegree_map_le _ f) ?_)) ?_
  · rw [C_mul_X_pow_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simp)
  · have hcoeff : (map (algebraMap k K) f + C s * X i ^ f.totalDegree).coeff
        (Finsupp.single i f.totalDegree) =
          algebraMap k K (f.coeff (Finsupp.single i f.totalDegree)) + s := by
      simp [C_mul_X_pow_eq_monomial, coeff_map]
    have hne : (map (algebraMap k K) f + C s * X i ^ f.totalDegree).coeff
        (Finsupp.single i f.totalDegree) ≠ 0 := by
      rw [hcoeff]
      intro h
      refine hs ?_
      rw [eq_neg_of_add_eq_zero_right h, ← map_neg]
      exact isAlgebraic_algebraMap _
    simpa using le_totalDegree (mem_support_iff.mpr hne)

/-- The leading form of the deformation `f + s xᵢ ^ deg f` is the deformation of the leading form
of `f`. -/
private theorem homogeneousComponent_map_add_C_mul_X_pow (hs : Transcendental k s)
    (f : MvPolynomial σ k) (i : σ) :
    homogeneousComponent (map (algebraMap k K) f + C s * X i ^ f.totalDegree).totalDegree
        (map (algebraMap k K) f + C s * X i ^ f.totalDegree) =
      map (algebraMap k K) (homogeneousComponent f.totalDegree f) + C s * X i ^ f.totalDegree := by
  rw [totalDegree_map_add_C_mul_X_pow hs, map_add, map_homogeneousComponent,
    homogeneousComponent_of_mem (isHomogeneous_C_mul_X_pow s i _)]
  simp

end MvPolynomial

namespace TauCeti.MvPolynomial

variable {k σ : Type*} [Field k] [Fintype σ]

omit [Fintype σ] in
/-- Modulo the forms `Gᵢ + s xᵢ ^ dᵢ`, the monomial `s x^β` is congruent to the negative of a form
over `k` of the same degree as `x^β`, provided some `dᵢ ≤ βᵢ`: write `x^β = x^γ xᵢ ^ dᵢ` and
replace `s xᵢ ^ dᵢ` by `-Gᵢ`. -/
private theorem exists_isHomogeneous_and_C_mul_add_mem_span {K : Type*} [Field K] [Algebra k K]
    (s : K) {G : σ → MvPolynomial σ k} {d : σ → ℕ} (hG : ∀ i, (G i).IsHomogeneous (d i))
    {β : σ →₀ ℕ} {i : σ} (hi : d i ≤ β i) :
    ∃ g : MvPolynomial σ k, g.IsHomogeneous β.degree ∧
      C s * map (algebraMap k K) (monomial β 1) + map (algebraMap k K) g ∈
        Ideal.span (Set.range fun i ↦ map (algebraMap k K) (G i) + C s * X i ^ d i) := by
  set γ := β - Finsupp.single i (d i)
  have hβγ : β = γ + Finsupp.single i (d i) :=
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)).symm
  refine ⟨monomial γ 1 * G i, ?_, ?_⟩
  · have := (isHomogeneous_monomial (d := γ) (1 : k) rfl).mul (hG i)
    rwa [← Finsupp.degree_single i (d i), ← map_add, ← hβγ] at this
  · have hmem : map (algebraMap k K) (G i) + C s * X i ^ d i ∈
        Ideal.span (Set.range fun i ↦ map (algebraMap k K) (G i) + C s * X i ^ d i) :=
      Ideal.subset_span ⟨i, rfl⟩
    have hX : monomial (γ + Finsupp.single i (d i)) (1 : K) = monomial γ 1 * X i ^ d i := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    convert Ideal.mul_mem_left _ (monomial γ (1 : K)) hmem using 1
    rw [map_mul, map_monomial, map_monomial, map_one, hβγ, hX]
    ring

omit [Fintype σ] in
/-- **Deformed forms have no common zero at infinity.** Let `Gᵢ` be forms over a field `k` of
degrees `dᵢ`, one for each variable, and let `s` be an element of an extension field `K`
transcendental over `k`. The quotient of `K[x]` by the forms `Gᵢ + s xᵢ^dᵢ` is
finite-dimensional. -/
theorem moduleFinite_quotient_span_map_add_C_mul_X_pow [Finite σ] {K : Type*} [Field K]
    [Algebra k K] {s : K} (hs : Transcendental k s) {G : σ → MvPolynomial σ k} {d : σ → ℕ}
    (hG : ∀ i, (G i).IsHomogeneous (d i)) :
    Module.Finite K (MvPolynomial σ K ⧸
      Ideal.span (Set.range fun i ↦ map (algebraMap k K) (G i) + C s * X i ^ d i)) := by
  have := Fintype.ofFinite σ
  set I := Ideal.span (Set.range fun i ↦ map (algebraMap k K) (G i) + C s * X i ^ d i)
  set m := ∑ i, (d i - 1) + 1
  let ψ : MvPolynomial σ k →ₗ[k] MvPolynomial σ K ⧸ I :=
    ((Ideal.Quotient.mkₐ k I).comp (mapAlgHom (Algebra.ofId k K))).toLinearMap
  have hψ (f : MvPolynomial σ k) : ψ f = Ideal.Quotient.mk I (map (algebraMap k K) f) := by
    simp [ψ]
  -- The classes of the forms of degree `m` over `k`.
  set U := (homogeneousSubmodule σ k m).map ψ
  -- Multiplication by `s` preserves `U`, as every monomial of degree `m` is divisible by some
  -- `xᵢ ^ dᵢ`, and `s xᵢ ^ dᵢ = - Gᵢ` modulo `I`.
  have hmono (β : σ →₀ ℕ) (hβ : β.degree = m) : s • ψ (monomial β 1) ∈ U := by
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun i ↦ d i - 1)
      (g := β) (by rw [← Finsupp.degree_eq_sum]; omega)
    obtain ⟨g, hg, hmem⟩ := exists_isHomogeneous_and_C_mul_add_mem_span s hG
      (show d i ≤ β i by omega)
    refine ⟨-g, Submodule.neg_mem _ ((mem_homogeneousSubmodule _ _).mpr (hβ ▸ hg)), ?_⟩
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hmem
    rw [map_add, map_mul] at h
    rw [map_neg, hψ, hψ, Algebra.smul_def (A := MvPolynomial σ K ⧸ I),
      ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
    linear_combination -h
  have hU : ∀ u ∈ U, s • u ∈ U := by
    rintro _ ⟨f, hf, rfl⟩
    rw [f.as_sum, map_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun β hβ ↦ ?_
    have hβm : β.degree = m := by
      by_contra h
      exact mem_support_iff.mp hβ (((mem_homogeneousSubmodule _ _).mp hf).coeff_eq_zero h)
    rw [← mul_one (f.coeff β), ← smul_eq_mul, ← smul_monomial, map_smul, smul_comm]
    exact U.smul_mem _ (hmono β hβm)
  -- As `s` is not integral over `k`, `U` is zero.
  have hU0 : U = ⊥ := by
    by_contra hne
    exact hs (isIntegral_of_smul_mem_submodule U hne
      ((homogeneousSubmodule_fg σ k m).map ψ) s hU).isAlgebraic
  refine I.moduleFinite_quotient_of_forall_exists_ne_zero_and_toMvPolynomial_mem fun i ↦
    ⟨Polynomial.X ^ m, pow_ne_zero _ Polynomial.X_ne_zero, ?_⟩
  have h : ψ (X i ^ m) ∈ U :=
    Submodule.mem_map_of_mem ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X_pow i m))
  rw [hU0, Submodule.mem_bot, hψ, Ideal.Quotient.eq_zero_iff_mem] at h
  simpa using h

section Deformation

variable {K : Type*} [Field K] [Algebra k K] {s : K}

/-- **Bézout's theorem for a deformed system.** Let `Eᵢ` be polynomials over a field `k`, one for
each variable, and let `s` be an element of an extension field `K` transcendental over `k`. Over
every extension field of `K`, the deformed polynomials `Eᵢ + s xᵢ ^ deg Eᵢ` have finitely many
common zeros, at most the product of the total degrees of the `Eᵢ`. -/
theorem finite_zeroLocus_span_map_add_C_mul_X_pow_and_ncard_le_prod_totalDegree (L : Type*)
    [Field L] [Algebra K L] (hs : Transcendental k s) (E : σ → MvPolynomial σ k) :
    (zeroLocus L (Ideal.span (Set.range fun i ↦
        map (algebraMap k K) (E i) + C s * X i ^ (E i).totalDegree))).Finite ∧
      (zeroLocus L (Ideal.span (Set.range fun i ↦
        map (algebraMap k K) (E i) + C s * X i ^ (E i).totalDegree))).ncard ≤
        ∏ i, (E i).totalDegree := by
  -- The leading forms of the deformed polynomials are the deformed leading forms.
  have hlead : (fun i ↦ homogeneousComponent
      (map (algebraMap k K) (E i) + C s * X i ^ (E i).totalDegree).totalDegree
        (map (algebraMap k K) (E i) + C s * X i ^ (E i).totalDegree)) = fun i ↦
      map (algebraMap k K) (homogeneousComponent (E i).totalDegree (E i)) +
        C s * X i ^ (E i).totalDegree :=
    funext fun i ↦ homogeneousComponent_map_add_C_mul_X_pow hs (E i) i
  obtain ⟨hfin, hcard⟩ := finite_zeroLocus_and_ncard_le_prod_totalDegree L rfl (by
    rw [hlead]
    exact moduleFinite_quotient_span_map_add_C_mul_X_pow hs fun i ↦
      homogeneousComponent_isHomogeneous _ _)
  simp_rw [totalDegree_map_add_C_mul_X_pow hs] at hcard
  exact ⟨hfin, hcard⟩

end Deformation

/-- A nonsingular zero `x` of a square system `E` over `k` lifts to a zero over `k⟦t⟧` with residue
`x` of the deformed system `Eᵢ + t xᵢ ^ deg Eᵢ`, by the multivariate Hensel lemma. -/
private theorem exists_residue_comp_eq_and_aeval_eq_zero [DecidableEq σ]
    {E : σ → MvPolynomial σ k} {x : σ → k} (hx0 : ∀ i, eval x (E i) = 0)
    (hxJ : eval x (jacobian E) ≠ 0) :
    ∃ y : σ → PowerSeries k,
      IsLocalRing.residue (PowerSeries k) ∘ y = algebraMap k _ ∘ x ∧ ∀ i, aeval y
        (map (algebraMap k (PowerSeries k)) (E i) + C PowerSeries.X * X i ^ (E i).totalDegree) =
          0 := by
  set P : σ → MvPolynomial σ (PowerSeries k) := fun i ↦
    map (algebraMap k _) (E i) + C PowerSeries.X * X i ^ (E i).totalDegree with hPdef
  set x₀ : σ → IsLocalRing.ResidueField (PowerSeries k) := algebraMap k _ ∘ x
  have hE (p : MvPolynomial σ k) :
      aeval x₀ (map (algebraMap k (PowerSeries k)) p) = algebraMap k _ (eval x p) := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, aeval_eq_eval]
  -- The deformation term vanishes in the residue field.
  have hX : aeval x₀ (C PowerSeries.X : MvPolynomial σ (PowerSeries k)) = 0 := by
    rw [aeval_C, IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff,
      PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  have hjac : IsUnit (Matrix.of fun i j ↦ aeval x₀ (pderiv j (P i))).det := by
    have hM : (Matrix.of fun i j ↦ aeval x₀ (pderiv j (P i))) =
        Matrix.of fun i j ↦ aeval x₀ (pderiv j (E i)) := by
      ext i j
      simp only [hPdef, map_add, pderiv_map, pderiv_C_mul, map_mul, hX, zero_mul, add_zero,
        aeval_map_algebraMap, Matrix.of_apply]
    rw [hM, ← aeval_jacobian, aeval_algebraMap_apply, aeval_eq_eval]
    exact ((map_ne_zero _).mpr hxJ).isUnit
  obtain ⟨y, ⟨hyres, hy0⟩, -⟩ := TauCeti.HenselianLocalRing.existsUnique_aeval_eq_zero
    (fun i ↦ by simp only [hPdef, map_add, map_mul, hX, zero_mul, add_zero, hE, hx0 i, map_zero])
    hjac
  exact ⟨y, funext hyres, hy0⟩

/-- **The Bézout bound for nonsingular zeros.** Let `Eᵢ` be polynomials over a field `k`, one for
each variable. The common zeros of the `Eᵢ` in `kⁿ` at which the Jacobian determinant does not
vanish are finitely many, at most the product of the total degrees of the `Eᵢ`. No condition at
infinity is needed, and the zero locus may have other components of positive dimension. -/
theorem finite_setOf_forall_eval_eq_zero_and_eval_jacobian_ne_zero_and_ncard_le_prod_totalDegree
    [DecidableEq σ] (E : σ → MvPolynomial σ k) :
    {x : σ → k | (∀ i, eval x (E i) = 0) ∧ eval x (jacobian E) ≠ 0}.Finite ∧
      {x : σ → k | (∀ i, eval x (E i) = 0) ∧ eval x (jacobian E) ≠ 0}.ncard ≤
        ∏ i, (E i).totalDegree := by
  set Z := {x : σ → k | (∀ i, eval x (E i) = 0) ∧ eval x (jacobian E) ≠ 0}
  -- Deform the system over the Henselian local ring `A = k⟦t⟧`, with fraction field `K`.
  let A := PowerSeries k
  let K := FractionRing A
  let s : K := algebraMap A K PowerSeries.X
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hs : Transcendental k s := (transcendental_algebraMap_iff hinj).mpr
    (PowerSeries.transcendental_of_constantCoeff_eq_zero PowerSeries.constantCoeff_X
      PowerSeries.X_ne_zero)
  have hP (i : σ) : map (algebraMap A K)
      (map (algebraMap k A) (E i) + C PowerSeries.X * X i ^ (E i).totalDegree) =
        map (algebraMap k K) (E i) + C s * X i ^ (E i).totalDegree := by
    simp only [s, map_add, map_mul, map_pow, map_C, map_X, map_map, ← IsScalarTower.algebraMap_eq]
  -- The deformed system has at most `∏ᵢ deg Eᵢ` zeros over `K`; count those with coordinates in
  -- `A`, through their residues.
  set W := zeroLocus K (Ideal.span (Set.range fun i ↦
    map (algebraMap k K) (E i) + C s * X i ^ (E i).totalDegree)) with hWdef
  obtain ⟨hW, hWcard⟩ :=
    finite_zeroLocus_span_map_add_C_mul_X_pow_and_ncard_le_prod_totalDegree K hs E
  set T := (fun y : σ → A ↦ algebraMap A K ∘ y) ⁻¹' W
  have hTinj : Function.Injective fun y : σ → A ↦ algebraMap A K ∘ y := hinj.comp_left
  have hT : T.Finite := hW.preimage hTinj.injOn
  let ρ : (σ → A) → σ → IsLocalRing.ResidueField A := fun y ↦ IsLocalRing.residue A ∘ y
  let φ : (σ → k) → σ → IsLocalRing.ResidueField A := fun x ↦ algebraMap k _ ∘ x
  have hφ : Function.Injective φ := (algebraMap k (IsLocalRing.ResidueField A)).injective.comp_left
  -- Every nonsingular zero is the residue of a zero of the deformed system over `A`.
  have hZT : φ '' Z ⊆ ρ '' T := by
    rintro _ ⟨x, ⟨hx0, hxJ⟩, rfl⟩
    obtain ⟨y, hyres, hy0⟩ := exists_residue_comp_eq_and_aeval_eq_zero hx0 hxJ
    refine ⟨y, ?_, hyres⟩
    rw [Set.mem_preimage, hWdef, zeroLocus_span]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [← hP, aeval_map_algebraMap, aeval_algebraMap_apply, hy0 i, map_zero]
  have hZ : Z.Finite := ((hT.image ρ).subset hZT).of_finite_image hφ.injOn
  refine ⟨hZ, ?_⟩
  calc Z.ncard = (φ '' Z).ncard := (Set.ncard_image_of_injective _ hφ).symm
    _ ≤ (ρ '' T).ncard := Set.ncard_le_ncard hZT (hT.image ρ)
    _ ≤ T.ncard := Set.ncard_image_le hT
    _ ≤ W.ncard := Set.ncard_le_ncard_of_injOn _ (fun _ h ↦ h) hTinj.injOn hW
    _ ≤ _ := hWcard

/-- **Nonsingular zeros of equations of bounded degree.** A system of `n` polynomials in `n`
variables over a field, each of total degree at most `d`, has finitely many common zeros at which
the Jacobian determinant does not vanish, at most `dⁿ`. -/
theorem finite_setOf_forall_eval_eq_zero_and_eval_jacobian_ne_zero_and_ncard_le_pow [DecidableEq σ]
    {E : σ → MvPolynomial σ k} {d : ℕ} (hE : ∀ i, (E i).totalDegree ≤ d) :
    {x : σ → k | (∀ i, eval x (E i) = 0) ∧ eval x (jacobian E) ≠ 0}.Finite ∧
      {x : σ → k | (∀ i, eval x (E i) = 0) ∧ eval x (jacobian E) ≠ 0}.ncard ≤
        d ^ Fintype.card σ := by
  obtain ⟨hfin, hcard⟩ :=
    finite_setOf_forall_eval_eq_zero_and_eval_jacobian_ne_zero_and_ncard_le_prod_totalDegree E
  exact ⟨hfin, hcard.trans (Finset.prod_le_pow_card _ _ _ fun i _ ↦ hE i)⟩

end TauCeti.MvPolynomial

namespace TauCeti.JacobianOpenAlgebra

open MvPolynomial

variable {k σ : Type*} [Fintype σ] [DecidableEq σ]

section CommRing

variable [CommRing k]

/-- The points of the Jacobian-open algebra of a square system `p` over `k` with values in a field
`L` are as many as the nonsingular zeros of `p` in `L`: the common zeros at which the Jacobian
determinant does not vanish. -/
theorem natCard_algHom_eq_ncard (L : Type*) [Field L] [Algebra k L] (p : σ → MvPolynomial σ k) :
    Nat.card (JacobianOpenAlgebra p →ₐ[k] L) =
      {x : σ → L | (∀ i, aeval x (p i) = 0) ∧ aeval x (jacobian p) ≠ 0}.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr ((homEquiv p L).trans
    (Equiv.subtypeEquivRight fun x ↦ and_congr_right' isUnit_iff_ne_zero))

/-- **The Bézout bound for the points of a Jacobian-open algebra.** The Jacobian-open algebra of a
square system over `k` of equations of total degree at most `d` has finitely many points with
values in any field `L`, at most `d ^ card σ`. -/
theorem finite_algHom_and_natCard_le_pow (L : Type*) [Field L] [Algebra k L]
    {p : σ → MvPolynomial σ k} {d : ℕ} (hp : ∀ i, (p i).totalDegree ≤ d) :
    Finite (JacobianOpenAlgebra p →ₐ[k] L) ∧
      Nat.card (JacobianOpenAlgebra p →ₐ[k] L) ≤ d ^ Fintype.card σ := by
  -- The points are the nonsingular zeros in `L` of the system with coefficients mapped to `L`.
  obtain ⟨hfin, hcard⟩ :=
    TauCeti.MvPolynomial.finite_setOf_forall_eval_eq_zero_and_eval_jacobian_ne_zero_and_ncard_le_pow
      (E := fun i ↦ map (algebraMap k L) (p i)) fun i ↦ (totalDegree_map_le _ _).trans (hp i)
  have hset : {x : σ → L | (∀ i, aeval x (p i) = 0) ∧ aeval x (jacobian p) ≠ 0} =
      {x | (∀ i, eval x (map (algebraMap k L) (p i)) = 0) ∧
        eval x (jacobian fun i ↦ map (algebraMap k L) (p i)) ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← map_jacobian, eval_map, ← aeval_def]
  have : Finite {x : σ → L | (∀ i, aeval x (p i) = 0) ∧ aeval x (jacobian p) ≠ 0} :=
    (hset ▸ hfin).to_subtype
  refine ⟨Finite.of_equiv _ ((homEquiv p L).trans
    (Equiv.subtypeEquivRight fun x ↦ and_congr_right' isUnit_iff_ne_zero)).symm, ?_⟩
  rw [natCard_algHom_eq_ncard, hset]
  exact hcard

end CommRing

/-- The Jacobian-open algebra over `k` of a square system of equations of total degree at most
`d` has dimension at most `d ^ card σ` over `k`. -/
theorem finrank_le_pow [Field k] {p : σ → MvPolynomial σ k} {d : ℕ}
    (hp : ∀ i, (p i).totalDegree ≤ d) :
    Module.finrank k (JacobianOpenAlgebra p) ≤ d ^ Fintype.card σ := by
  rw [← TauCeti.Algebra.Etale.card_algHom_eq_finrank k _ (AlgebraicClosure k)]
  exact (finite_algHom_and_natCard_le_pow _ hp).2

end TauCeti.JacobianOpenAlgebra
