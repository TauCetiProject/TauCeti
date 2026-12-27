/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.Polynomial.EvenComp
import TauCeti.RingTheory.Algebraic.Basic

/-!
# Factorially closed subrings

A subring `B` of a commutative ring `A` is *factorially closed* when every factor of a nonzero
element of `B` lies in `B`: if `a * b ∈ B` and `a * b ≠ 0` then `a ∈ B` and `b ∈ B`. The condition
`a * b ≠ 0` is what distinguishes this from Mathlib's `Submonoid.MulSaturated`: since `0 = 0 * a`,
a subring is multiplicatively saturated only when it is the whole ring.

The ring of invariants of an exponential map (an algebraic action of the additive group) on a
domain, and hence the Makar-Limanov invariant, are factorially closed. Much of what is known about
them is a consequence of this property alone, and this file develops it for an arbitrary subring.

## Main definitions

* `Subring.IsFactoriallyClosed`: the predicate that a subring is factorially closed, with its
  characterisation `Subring.isFactoriallyClosed_iff`.

## Main results

* `Subring.IsFactoriallyClosed.mem_of_isUnit`: a factorially closed subring contains every unit.
* `Subring.IsFactoriallyClosed.map_mem`, `Subring.IsFactoriallyClosed.le_of_isField`: a factorially
  closed subring contains the image of every field, in particular every subring that is a field.
* `Subring.IsFactoriallyClosed.coe_dvd_coe_iff`: divisibility between elements of `B` is the same
  in `B` and in `A`; in particular `pA ∩ B = pB` (`comap_span_singleton`).
* `Subring.IsFactoriallyClosed.irreducible_coe_iff`: an element of `B` is irreducible in `B` if and
  only if it is irreducible in `A`.
* `Subring.IsFactoriallyClosed.prime_of_prime_coe`: an element of `B` that is prime in `A` is
  prime in `B`; the converse holds when the element is primal in `A`
  (`prime_coe_iff_of_isPrimal`), for instance when `A` is a decomposition monoid
  (`prime_coe_iff`).
* `Subring.IsFactoriallyClosed.mem_of_isAlgebraic`: in a domain, `B` is algebraically closed in
  `A`; consequently `B` is integrally closed in `A`, and `B` is integrally closed when `A` is.
* `Subring.IsFactoriallyClosed.uniqueFactorizationMonoid`: if `A` has unique factorisation, then
  so has `B`.
* `TauCeti.Subring.isFactoriallyClosed_sInf`: an intersection of factorially closed subrings is
  factorially closed.
* `TauCeti.Subring.isFactoriallyClosed_of_mem_iff_le_zero`: the set where a function that is
  monotone along divisibility, such as a degree, is at most zero is factorially closed.
* `TauCeti.Polynomial.isFactoriallyClosed_range_C` and
  `TauCeti.MvPolynomial.isFactoriallyClosed_range_C`: the constants are factorially closed in a
  polynomial ring over a ring without zero divisors.
* `TauCeti.Polynomial.not_isFactoriallyClosed_adjoin_X_sq`: `k[x²]` is not factorially closed in
  `k[x]`.
* `TauCeti.MvPolynomial.not_isFactoriallyClosed_adjoin_X_mul_X` and
  `TauCeti.MvPolynomial.mem_adjoin_X_mul_X_of_isAlgebraic`: `k[xy]` is not factorially closed in
  `k[x, y]`, although it is algebraically closed there when `k` has no zero divisors. So the
  converse of `Subring.IsFactoriallyClosed.mem_of_isAlgebraic` fails.

## References

* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12, Lemma 2.1.
* S. Kuroda, *A generalization of Nakai's theorem on locally finite iterative higher
  derivations*, Osaka J. Math. 54 (2017), 335–341, §2.
-/

public section

namespace Subring

variable {A : Type*} [CommRing A]

/-- A subring `B` of a commutative ring `A` is *factorially closed* if every factor of a nonzero
element of `B` lies in `B`: `a * b ∈ B` and `a * b ≠ 0` imply `a ∈ B` (and `b ∈ B`, by
commutativity, see `Subring.IsFactoriallyClosed.mem_of_mul_mem_right`). -/
structure IsFactoriallyClosed (B : Subring A) : Prop where
  /-- The left factor of a nonzero element of `B` lies in `B`. -/
  mem_of_mul_mem_left : ∀ ⦃a b : A⦄, a * b ∈ B → a * b ≠ 0 → a ∈ B

namespace IsFactoriallyClosed

variable {B : Subring A} (hB : B.IsFactoriallyClosed)
include hB

/-- The right factor of a nonzero element of a factorially closed subring lies in it. -/
theorem mem_of_mul_mem_right {a b : A} (hab : a * b ∈ B) (h0 : a * b ≠ 0) : b ∈ B :=
  hB.mem_of_mul_mem_left (b := a) (by rwa [mul_comm]) (by rwa [mul_comm])

/-- A nonzero product lies in a factorially closed subring if and only if both factors do. -/
theorem mul_mem_iff {a b : A} (h0 : a * b ≠ 0) : a * b ∈ B ↔ a ∈ B ∧ b ∈ B :=
  ⟨fun h ↦ ⟨hB.mem_of_mul_mem_left h h0, hB.mem_of_mul_mem_right h h0⟩,
    fun h ↦ B.mul_mem h.1 h.2⟩

/-- A factor of a nonzero element of a factorially closed subring lies in it. -/
theorem mem_of_dvd {a b : A} (hab : a ∣ b) (hb : b ∈ B) (h0 : b ≠ 0) : a ∈ B := by
  obtain ⟨c, rfl⟩ := hab
  exact hB.mem_of_mul_mem_left hb h0

/-- A factorially closed subring contains every unit of the ambient ring. -/
theorem mem_of_isUnit {u : A} (hu : IsUnit u) : u ∈ B := by
  rcases subsingleton_or_nontrivial A with _ | _
  · simp [Subsingleton.elim u 0]
  · exact hB.mem_of_dvd hu.dvd B.one_mem one_ne_zero

/-- A factorially closed subring contains the image of every ring homomorphism from a division
semiring, for instance from a field. -/
theorem map_mem {K : Type*} [DivisionSemiring K] (f : K →+* A) (c : K) : f c ∈ B := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact hB.mem_of_isUnit (hc.isUnit.map f)

/-- A factorially closed subring contains every subring that is a field. -/
theorem le_of_isField {K : Subring A} (hK : IsField K) : K ≤ B := fun c hc ↦
  let := hK.toField
  hB.map_mem K.subtype ⟨c, hc⟩

/-- Divisibility between elements of a factorially closed subring is the same there as in the
ambient ring. -/
theorem coe_dvd_coe_iff {x y : B} : (x : A) ∣ (y : A) ↔ x ∣ y := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ map_dvd B.subtype h⟩
  rcases eq_or_ne y 0 with rfl | hy
  · exact dvd_zero x
  have hy' : (y : A) ≠ 0 := by simpa using hy
  have hc' : c ∈ B := hB.mem_of_mul_mem_right (hc ▸ y.property) (hc ▸ hy')
  exact ⟨⟨c, hc'⟩, Subtype.ext hc⟩

/-- An element of a factorially closed subring is a unit there if and only if it is a unit of
the ambient ring. -/
theorem isUnit_coe_iff {x : B} : IsUnit (x : A) ↔ IsUnit x := by
  simpa only [isUnit_iff_dvd_one, Subring.coe_one] using hB.coe_dvd_coe_iff (x := x) (y := 1)

/-- For `p` in a factorially closed subring `B` of `A`, `pA ∩ B = pB`. -/
theorem comap_span_singleton (p : B) :
    (Ideal.span {(p : A)}).comap B.subtype = Ideal.span {p} := by
  ext x
  simp [Ideal.mem_span_singleton, hB.coe_dvd_coe_iff]

/-- An element of a factorially closed subring is irreducible there if and only if it is
irreducible in the ambient ring. -/
theorem irreducible_coe_iff {x : B} : Irreducible (x : A) ↔ Irreducible x := by
  have : IsLocalHom B.subtype := ⟨fun _ h ↦ hB.isUnit_coe_iff.mp h⟩
  refine ⟨Irreducible.of_map (f := B.subtype),
    fun hx ↦ ⟨fun h ↦ hx.not_isUnit (hB.isUnit_coe_iff.mp h), fun a b hab ↦ ?_⟩⟩
  have h0 : a * b ≠ 0 := by
    rw [← hab]
    simpa using hx.ne_zero
  obtain ⟨ha, hb⟩ := (hB.mul_mem_iff h0).mp (hab ▸ x.property)
  simpa only [← hB.isUnit_coe_iff] using
    hx.isUnit_or_isUnit (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (Subtype.ext hab)

/-- An element of a factorially closed subring that is prime in the ambient ring is prime in the
subring. -/
theorem prime_of_prime_coe {p : B} (hp : Prime (p : A)) : Prime p := by
  refine ⟨fun h ↦ hp.ne_zero (by simp [h]), fun h ↦ hp.not_isUnit (h.map B.subtype),
    fun a b hab ↦ ?_⟩
  simpa only [← hB.coe_dvd_coe_iff] using hp.dvd_or_dvd (by simpa using map_dvd B.subtype hab)

/-- An element of a factorially closed subring that is primal in the ambient ring is prime there
if and only if it is prime in the subring. -/
theorem prime_coe_iff_of_isPrimal {p : B} (hpA : IsPrimal (p : A)) : Prime (p : A) ↔ Prime p := by
  refine ⟨hB.prime_of_prime_coe, fun hp ↦ ⟨by simpa using hp.ne_zero,
    fun h ↦ hp.not_isUnit (hB.isUnit_coe_iff.mp h), fun a b hab ↦ ?_⟩⟩
  obtain ⟨d, e, hda, heb, hde⟩ := hpA hab
  have h0 : d * e ≠ 0 := hde ▸ by simpa using hp.ne_zero
  obtain ⟨hd, he⟩ := (hB.mul_mem_iff h0).mp (hde ▸ p.property)
  have hpde : p ∣ ⟨d, hd⟩ * ⟨e, he⟩ := ⟨1, Subtype.ext (by simp [hde])⟩
  rcases hp.dvd_or_dvd hpde with h | h
  · exact .inl ((map_dvd B.subtype h).trans hda)
  · exact .inr ((map_dvd B.subtype h).trans heb)

/-- If `A` is a decomposition monoid (for instance a unique factorisation monoid), an element of
a factorially closed subring is prime there if and only if it is prime in `A`. -/
theorem prime_coe_iff [DecompositionMonoid A] {p : B} : Prime (p : A) ↔ Prime p :=
  hB.prime_coe_iff_of_isPrimal (DecompositionMonoid.primal _)

section NoZeroDivisors

variable [NoZeroDivisors A]

/-- A factorially closed subring `B` of a ring `A` without zero divisors is algebraically closed
in `A`: every element of `A` algebraic over `B` lies in `B`. -/
theorem mem_of_isAlgebraic {a : A} (ha : IsAlgebraic B a) : a ∈ B := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact B.zero_mem
  obtain ⟨r, hr, hdvd⟩ := ha.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero ha0)
  exact hB.mem_of_dvd hdvd r.property (by simpa using hr)

/-- A factorially closed subring of a ring without zero divisors is integrally closed in it. -/
theorem isIntegrallyClosedIn : IsIntegrallyClosedIn B A := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun a ha ↦ ?_
  rcases subsingleton_or_nontrivial A with _ | _
  · simp [Subsingleton.elim a 0]
  · exact hB.mem_of_isAlgebraic ha.isAlgebraic

end NoZeroDivisors

/-- A factorially closed subring of an integrally closed domain is integrally closed. -/
theorem isIntegrallyClosed [IsDomain A] [IsIntegrallyClosed A] : IsIntegrallyClosed B :=
  have := hB.isIntegrallyClosedIn
  .of_isIntegrallyClosed_of_isIntegrallyClosedIn B A

/-- A factorially closed subring of a unique factorisation monoid (for instance of a unique
factorisation domain) has unique factorisation. -/
theorem uniqueFactorizationMonoid [UniqueFactorizationMonoid A] : UniqueFactorizationMonoid B where
  toWellFounded := by
    refine Subrelation.wf (fun {x y} hxy ↦ ?_) (InvImage.wf (fun x : B ↦ (x : A))
      (UniqueFactorizationMonoid.toWellFounded (α := A)))
    obtain ⟨hx, c, hc, rfl⟩ := hxy
    exact ⟨by simpa using hx, c, by rwa [hB.isUnit_coe_iff], by simp⟩
  irreducible_iff_prime {p} := by
    rw [← hB.irreducible_coe_iff, ← hB.prime_coe_iff,
      UniqueFactorizationMonoid.irreducible_iff_prime]

end IsFactoriallyClosed

/-- A subring is factorially closed if and only if both factors of each of its nonzero elements
lie in it. -/
theorem isFactoriallyClosed_iff (B : Subring A) :
    B.IsFactoriallyClosed ↔ ∀ ⦃a b : A⦄, a * b ∈ B → a * b ≠ 0 → a ∈ B ∧ b ∈ B :=
  ⟨fun hB _ _ hab h0 ↦ (hB.mul_mem_iff h0).mp hab, fun h ↦ ⟨fun _ _ hab h0 ↦ (h hab h0).1⟩⟩

/-- The intersection of two factorially closed subrings is factorially closed. -/
theorem IsFactoriallyClosed.inf {B B' : Subring A} (hB : B.IsFactoriallyClosed)
    (hB' : B'.IsFactoriallyClosed) : (B ⊓ B').IsFactoriallyClosed :=
  ⟨fun _ _ hab h0 ↦ mem_inf.mpr
    ⟨hB.mem_of_mul_mem_left (mem_inf.mp hab).1 h0, hB'.mem_of_mul_mem_left (mem_inf.mp hab).2 h0⟩⟩

end Subring

namespace TauCeti

namespace Subring

variable {A : Type*} [CommRing A]

/-- The whole ring is factorially closed in itself. -/
@[simp]
theorem isFactoriallyClosed_top : (⊤ : _root_.Subring A).IsFactoriallyClosed :=
  ⟨fun _ _ _ _ ↦ _root_.Subring.mem_top _⟩

/-- An intersection of factorially closed subrings is factorially closed. -/
theorem isFactoriallyClosed_sInf {S : Set (_root_.Subring A)}
    (hS : ∀ B ∈ S, B.IsFactoriallyClosed) : (sInf S).IsFactoriallyClosed :=
  ⟨fun _ _ hab h0 ↦ _root_.Subring.mem_sInf.mpr fun B hB ↦
    (hS B hB).mem_of_mul_mem_left (_root_.Subring.mem_sInf.mp hab B hB) h0⟩

/-- An intersection of factorially closed subrings is factorially closed. -/
theorem isFactoriallyClosed_iInf {ι : Sort*} {B : ι → _root_.Subring A}
    (hB : ∀ i, (B i).IsFactoriallyClosed) : (⨅ i, B i).IsFactoriallyClosed :=
  isFactoriallyClosed_sInf (by simpa using hB)

/-- A subring is factorially closed if it is the set where a function `d : A → D`, such as a
degree, is at most zero, provided `d` is monotone along divisibility of nonzero elements:
`a ∣ b` and `b ≠ 0` imply `d a ≤ d b`. -/
theorem isFactoriallyClosed_of_mem_iff_le_zero {D : Type*} [Preorder D] [Zero D]
    {B : _root_.Subring A} (d : A → D) (hd : ∀ ⦃a b : A⦄, a ∣ b → b ≠ 0 → d a ≤ d b)
    (hB : ∀ a, a ∈ B ↔ d a ≤ 0) : B.IsFactoriallyClosed :=
  ⟨fun a b hab h0 ↦ (hB a).mpr <| (hd (dvd_mul_right a b) h0).trans ((hB _).mp hab)⟩

end Subring

section Constants

variable {σ R : Type*} [CommRing R] [NoZeroDivisors R]

/-- The constants form a factorially closed subring of the polynomial ring over a ring without
zero divisors. -/
@[simp]
theorem Polynomial.isFactoriallyClosed_range_C :
    (Polynomial.C : R →+* Polynomial R).range.IsFactoriallyClosed :=
  Subring.isFactoriallyClosed_of_mem_iff_le_zero _ (fun _ _ ↦ Polynomial.natDegree_le_of_dvd)
    fun _ ↦ RingHom.mem_range.trans (Polynomial.natDegree_eq_zero.symm.trans Nat.le_zero.symm)

/-- The constants form a factorially closed subring of a multivariate polynomial ring over a ring
without zero divisors. -/
@[simp]
theorem MvPolynomial.isFactoriallyClosed_range_C :
    (MvPolynomial.C : R →+* MvPolynomial σ R).range.IsFactoriallyClosed :=
  Subring.isFactoriallyClosed_of_mem_iff_le_zero _
    (fun _ _ ↦ MvPolynomial.totalDegree_le_of_dvd_of_isDomain) fun f ↦ Iff.trans
    ⟨by rintro ⟨r, rfl⟩; simp, fun h ↦ ⟨_, (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h).symm⟩⟩
    Nat.le_zero.symm

end Constants

section Adjoin

variable {k : Type*} [CommRing k]

/-- `k[x²]` is not factorially closed in `k[x]`: it contains `x * x` but not `x`. -/
theorem Polynomial.not_isFactoriallyClosed_adjoin_X_sq [Nontrivial k] :
    ¬ (Algebra.adjoin k {(.X : Polynomial k) ^ 2}).toSubring.IsFactoriallyClosed := fun h ↦ by
  refine Polynomial.X_notMem_adjoin_X_sq (R := k) (Subalgebra.mem_toSubring.mp ?_)
  refine h.mem_of_mul_mem_left (b := .X) ?_ ?_
  · simp [← sq, Algebra.self_mem_adjoin_singleton]
  · simpa only [← sq] using (Polynomial.monic_X_pow (R := k) 2).ne_zero

open _root_.MvPolynomial

/-- `k[xy]` is not factorially closed in `k[x, y]`: it contains `x * y` but not `x`. -/
theorem MvPolynomial.not_isFactoriallyClosed_adjoin_X_mul_X [Nontrivial k] :
    ¬ (Algebra.adjoin k {(X 0 * X 1 : MvPolynomial (Fin 2) k)}).toSubring.IsFactoriallyClosed :=
  fun h ↦ by
  -- the specialisation `x ↦ x`, `y ↦ 0` sends `k[xy]` to constants
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 0]
  let χ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := aeval ![1, Polynomial.X]
  have h0 : (X 0 * X 1 : MvPolynomial (Fin 2) k) ≠ 0 := fun h ↦
    Polynomial.X_ne_zero (R := k) <| by simpa [χ] using congrArg χ h
  have hX : (X 0 : MvPolynomial (Fin 2) k) ∈ Algebra.adjoin k {X 0 * X 1} :=
    h.mem_of_mul_mem_left (Algebra.self_mem_adjoin_singleton k _) h0
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hX
  obtain ⟨f, hf⟩ := hX
  have hdeg := congrArg (fun p ↦ (ψ p).natDegree) hf
  simp [ψ, ← Polynomial.aeval_algHom_apply, ← Polynomial.coeff_zero_eq_aeval_zero'] at hdeg

/-- `k[xy]` is algebraically closed in `k[x, y]` when `k` has no zero divisors. With
`TauCeti.MvPolynomial.not_isFactoriallyClosed_adjoin_X_mul_X`, this shows that being factorially
closed is strictly stronger than being algebraically closed in the ambient ring. -/
theorem MvPolynomial.mem_adjoin_X_mul_X_of_isAlgebraic [NoZeroDivisors k]
    {a : MvPolynomial (Fin 2) k}
    (ha : IsAlgebraic (Algebra.adjoin k {(X 0 * X 1 : MvPolynomial (Fin 2) k)}) a) :
    a ∈ Algebra.adjoin k {(X 0 * X 1 : MvPolynomial (Fin 2) k)} := by
  -- `x ↦ 1, y ↦ xy` is a retraction onto `k[xy]`
  let ρ : MvPolynomial (Fin 2) k →ₐ[k] Algebra.adjoin k {(X 0 * X 1 : MvPolynomial (Fin 2) k)} :=
    aeval ![1, ⟨X 0 * X 1, Algebra.self_mem_adjoin_singleton k _⟩]
  have hρ : ρ.comp (Subalgebra.val _) = AlgHom.id k _ :=
    AlgHom.adjoin_ext fun x hx ↦ by
      obtain rfl := Set.mem_singleton_iff.mp hx
      ext
      simp [ρ]
  have h : (ρ a : MvPolynomial (Fin 2) k) = a :=
    ha.algebraMap_apply_of_leftInverse (ψ := ρ.toRingHom) fun b ↦ DFunLike.congr_fun hρ b
  exact h ▸ (ρ a).property

end Adjoin

end TauCeti
