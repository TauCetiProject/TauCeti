/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Anisotropic forms of arbitrary degree

A polynomial in several variables is *anisotropic* when it has no nontrivial zero. For a
quadratic form this is `QuadraticMap.Anisotropic`; here the degree is arbitrary, as is needed for
the cubic forms that replace quadratic forms over fields of characteristic two.

For a homogeneous polynomial, anisotropy does not change on passing to the total ring of fractions.
Over a domain in which divisibility is well founded, it can be tested modulo a nonunit `π`: a zero
whose coordinates are all divisible by a nonzero `π` can be divided by `π`, and only the origin
survives this process indefinitely.

## Main declarations

* `MvPolynomial.Anisotropic`: there is no nontrivial zero.
* `MvPolynomial.Anisotropic.aeval_extend`: substituting, into disjoint blocks of variables of an
  anisotropic polynomial, copies of a system of polynomials whose only common zero is the origin
  gives an anisotropic polynomial.
* `AlgEquiv.anisotropic_map_algebraMap_iff`: anisotropy over isomorphic algebras agrees.
* `MvPolynomial.Anisotropic.finite_of_constantCoeff_eq_zero`: over a nontrivial semiring, an
  anisotropic polynomial without constant term, such as a form of positive degree, has only finitely
  many variables.
* `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_iff`: a form is anisotropic exactly when it
  is anisotropic over the total ring of fractions.
* `MvPolynomial.IsHomogeneous.anisotropic_of_forall_dvd`: over a domain with well-founded
  divisibility, a form is anisotropic if a nonzero nonunit `π` divides every coordinate of every
  zero.
* `MvPolynomial.IsHomogeneous.anisotropic_of_quotient_span_singleton`: over a domain with
  well-founded divisibility, a form that is anisotropic modulo a nonunit `π` is anisotropic.
* `MvPolynomial.Anisotropic.map_residue_quotient`: anisotropy over the residue field of a local ring
  `R` passes to the residue field of a local quotient `R ⧸ I`.
-/

public section

namespace MvPolynomial

variable {σ τ R S : Type*}

section CommSemiring

variable [CommSemiring R] [CommSemiring S]

/-- A polynomial is *anisotropic* when it has no nontrivial zero: every zero is the origin. -/
def Anisotropic (f : MvPolynomial σ R) : Prop :=
  ∀ x : σ → R, eval x f = 0 → x = 0

theorem anisotropic_iff {f : MvPolynomial σ R} :
    f.Anisotropic ↔ ∀ x : σ → R, eval x f = 0 → x = 0 :=
  Iff.rfl

theorem Anisotropic.eq_zero {f : MvPolynomial σ R} (h : f.Anisotropic) {x : σ → R}
    (hx : eval x f = 0) : x = 0 :=
  h x hx

theorem not_anisotropic_iff_exists {f : MvPolynomial σ R} :
    ¬f.Anisotropic ↔ ∃ x : σ → R, x ≠ 0 ∧ eval x f = 0 := by
  simp [anisotropic_iff, and_comm]

/-- A polynomial that is anisotropic over a larger ring is anisotropic. -/
theorem Anisotropic.of_map {f : MvPolynomial σ R} {φ : R →+* S} (hφ : Function.Injective φ)
    (h : (map φ f).Anisotropic) : f.Anisotropic := fun x hx ↦ by
  have := h (φ ∘ x) (by rw [← map_eval, hx, map_zero])
  exact _root_.funext fun i ↦ hφ (by simpa using congrFun this i)

/-- Renaming the variables along a bijection preserves anisotropy. -/
@[simp]
theorem _root_.Equiv.anisotropic_rename_iff (e : σ ≃ τ) {f : MvPolynomial σ R} :
    (rename e f).Anisotropic ↔ f.Anisotropic := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have := h (x ∘ e.symm) (by simpa [eval_rename, Function.comp_assoc] using hx)
    exact _root_.funext fun i ↦ by simpa using congrFun this (e i)
  · rw [eval_rename] at hx
    exact _root_.funext fun i ↦ by simpa using congrFun (h _ hx) (e.symm i)

/-- **Substituting a system without common zero into an anisotropic polynomial.** Let `φ` be
anisotropic in the variables `τ`, and let `f j`, for `j : ι`, be polynomials in the variables `σ`
whose only common zero is the origin. For an injective `g : β × ι → τ`, substitute into the variable
`g (b, j)` of `φ` the polynomial `f j`, written in its own copy `{b} × σ` of the variables, and
substitute `0` into the variables of `φ` outside the range of `g`. The result is anisotropic in the
variables `β × σ`. -/
theorem Anisotropic.aeval_extend {φ : MvPolynomial τ R} (hφ : φ.Anisotropic) {β ι : Type*}
    {g : β × ι → τ} (hg : g.Injective) {f : ι → MvPolynomial σ R}
    (hf : ∀ x : σ → R, (∀ j, eval x (f j) = 0) → x = 0) :
    (aeval (Function.extend g (fun p ↦ rename (Prod.mk p.1) (f p.2)) 0) φ).Anisotropic := by
  intro x hx
  rw [← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval] at hx
  have hb (b : β) : (fun s ↦ x (b, s)) = 0 := hf _ fun j ↦ by
    simpa [hg.extend_apply, eval_rename, Function.comp_def] using congrFun (hφ _ hx) (g (b, j))
  exact _root_.funext fun p ↦ congrFun (hb p.1) p.2

/-- Anisotropy over an `R`-algebra depends only on the algebra up to isomorphism. -/
theorem _root_.AlgEquiv.anisotropic_map_algebraMap_iff {A B : Type*} [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {f : MvPolynomial σ R} :
    (map (algebraMap R B) f).Anisotropic ↔ (map (algebraMap R A) f).Anisotropic := by
  have h₁ : map (e : A →+* B) (map (algebraMap R A) f) = map (algebraMap R B) f := by
    rw [map_map]
    exact congrArg (map · f) (RingHom.ext e.commutes)
  have h₂ : map (e.symm : B →+* A) (map (algebraMap R B) f) = map (algebraMap R A) f := by
    rw [map_map]
    exact congrArg (map · f) (RingHom.ext e.symm.commutes)
  exact ⟨fun h ↦ .of_map (φ := (e : A →+* B)) e.injective (by rwa [h₁]),
    fun h ↦ .of_map (φ := (e.symm : B →+* A)) e.symm.injective (by rwa [h₂])⟩

/-- Over a nontrivial semiring, an anisotropic polynomial without constant term involves all of its
variables, so there are only finitely many of them. By `IsHomogeneous.constantCoeff_eq_zero` this
applies to every form of positive degree. -/
theorem Anisotropic.finite_of_constantCoeff_eq_zero [Nontrivial R] {f : MvPolynomial σ R}
    (h : f.Anisotropic) (hf : constantCoeff f = 0) : Finite σ := by
  classical
  refine Set.finite_univ_iff.mp (f.vars.finite_toSet.subset fun i _ ↦ ?_)
  by_contra hi
  -- the `i`-th basis vector is a zero of a polynomial that does not involve the variable `i`
  have h0 : eval (Pi.single i 1) f = 0 := by
    rw [← aeval_eq_eval, aeval_eq_constantCoeff_of_vars fun j hj ↦
      Pi.single_eq_of_ne (by rintro rfl; exact hi hj) _, hf, map_zero]
  simpa using congrFun (h.eq_zero h0) i

end CommSemiring

section CommRing

variable [CommRing R] {f : MvPolynomial σ R} {n : ℕ}

/-- A form is anisotropic exactly when it is anisotropic over the total ring of fractions: the
denominators of a zero can be cleared. -/
theorem IsHomogeneous.anisotropic_map_algebraMap_iff [Finite σ] (hf : f.IsHomogeneous n)
    (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K] :
    (map (algebraMap R K) f).Anisotropic ↔ f.Anisotropic := by
  refine ⟨.of_map (IsFractionRing.injective R K), fun h x hx ↦ ?_⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
  choose y hy using hb
  have hy' : algebraMap R K ∘ y = algebraMap R K b • x := _root_.funext fun i ↦ by
    simpa [Algebra.smul_def, Submonoid.smul_def] using hy i
  have hy0 : y = 0 := h y <| IsFractionRing.injective R K <| by
    rw [map_eval, hy', (hf.map _).eval_smul, hx, mul_zero, map_zero]
  -- The denominator `b` becomes a unit in `K`, so it can be cancelled.
  refine _root_.funext fun i ↦ (IsLocalization.map_units K b).mul_right_eq_zero.mp ?_
  simpa [hy0] using (congrFun hy' i).symm

end CommRing

section IsDomain

variable [CommSemiring R] [IsDomain R] [WfDvdMonoid R] {f : MvPolynomial σ R} {n : ℕ}

/-- **Infinite descent for forms.** Over a domain in which divisibility is well founded, if a
nonzero nonunit `π` divides every coordinate of every zero of a form, then the form is
anisotropic. -/
theorem IsHomogeneous.anisotropic_of_forall_dvd (hf : f.IsHomogeneous n) {π : R}
    (h0 : π ≠ 0) (hu : ¬IsUnit π) (h : ∀ x : σ → R, eval x f = 0 → ∀ i, π ∣ x i) :
    f.Anisotropic := by
  have key (m : ℕ) : ∀ x : σ → R, eval x f = 0 → ∀ i, π ^ m ∣ x i := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro x hx i
      choose y hy using h x hx
      obtain rfl : x = π • y := _root_.funext hy
      rw [hf.eval_smul, mul_eq_zero_iff_left (pow_ne_zero n h0)] at hx
      simpa [pow_succ'] using mul_dvd_mul_left π (ih y hx i)
  refine fun x hx ↦ _root_.funext fun i ↦ by_contra fun hxi ↦ ?_
  exact FiniteMultiplicity.not_iff_forall.mpr (fun m ↦ key m x hx i)
    (FiniteMultiplicity.of_not_isUnit hu hxi)

end IsDomain

section CommRing

variable [CommRing R] [IsDomain R] [WfDvdMonoid R] {f : MvPolynomial σ R} {n : ℕ}

/-- A form over a domain in which divisibility is well founded is anisotropic if it is
anisotropic modulo some nonunit `π`. -/
theorem IsHomogeneous.anisotropic_of_quotient_span_singleton
    (hf : f.IsHomogeneous n) {π : R} (hu : ¬IsUnit π)
    (h : (map (Ideal.Quotient.mk (Ideal.span {π})) f).Anisotropic) : f.Anisotropic := by
  rcases eq_or_ne π 0 with rfl | h0
  · exact h.of_map ((RingHom.injective_iff_ker_eq_bot _).mpr (by simp))
  refine hf.anisotropic_of_forall_dvd h0 hu fun x hx i ↦ ?_
  have := congrFun (h.eq_zero (x := Ideal.Quotient.mk _ ∘ x) (by rw [← map_eval, hx, map_zero])) i
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

end CommRing

section IsLocalRing

open IsLocalRing

/-- The reduction of a polynomial to the residue field of `R ⧸ I` is anisotropic if its reduction to
the residue field of `R` is: the two residue fields are isomorphic. -/
theorem Anisotropic.map_residue_quotient [CommRing R] [IsLocalRing R] {I : Ideal R}
    [IsLocalRing (R ⧸ I)] {f : MvPolynomial σ R}
    (h : (map (residue R) f).Anisotropic) :
    (map (residue (R ⧸ I)) (map (Ideal.Quotient.mk I) f)).Anisotropic := by
  let e := TauCeti.residueFieldEquivOfSurjective (Ideal.Quotient.mk_surjective (I := I))
  have he : (e.symm.toRingHom.comp (residue (R ⧸ I))).comp (Ideal.Quotient.mk I) = residue R :=
    RingHom.ext fun r ↦ by simp [e]
  exact .of_map (φ := e.symm.toRingHom) e.symm.injective (by rwa [map_map, map_map, he])

end IsLocalRing

end MvPolynomial
