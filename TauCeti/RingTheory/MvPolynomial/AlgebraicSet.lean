/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.ZeroLocus
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Algebraic sets in a coordinate system

An algebraic set is the common zero set of polynomials in the given
coordinates. The coordinate map need not be injective. The ideal
`coordVanishingIdeal` consists of the polynomials that vanish on the set.
Algebraic sets are closed under intersections and polynomial preimages.
For coordinates `c ∘ f` they are exactly the preimages under `f` of algebraic sets for `c`.
The predicate `HasAlgebraicTranslates c` says that each two-sided translation
pulls back algebraic sets to algebraic sets in the coordinates `c`. This property
allows the minimal algebraic support argument to translate a minimal set.

Over a domain, a polynomial path that meets an algebraic set at infinitely
many times lies in that set.

If the polynomial
semiring is Noetherian, the ascending chain condition for ideals gives
minimal algebraic sets with a specified property. This includes finitely
many coordinates over a Noetherian commutative ring.
-/

public section

open Set
open MvPolynomial (eval aeval aeval_eq_eval)

namespace TauCeti

variable {G ι R : Type*} [CommSemiring R]

/-- A set cut out by polynomial equations in the coordinates `c`. -/
def IsAlgebraicSet (c : G → ι → R) (S : Set G) : Prop :=
  ∀ x : G, (∀ p : MvPolynomial ι R, (∀ y ∈ S, eval (c y) p = 0) → eval (c x) p = 0) → x ∈ S

variable {c : G → ι → R} {S T : Set G}

/-- To prove algebraicity, it suffices to test the polynomials that vanish on the set. -/
theorem isAlgebraicSet_iff :
    IsAlgebraicSet c S ↔
      ∀ x : G, (∀ p : MvPolynomial ι R, (∀ y ∈ S, eval (c y) p = 0) → eval (c x) p = 0) →
        x ∈ S := Iff.rfl

/-- The ideal of all polynomials that vanish on the coordinate image of `S`. -/
noncomputable def coordVanishingIdeal (c : G → ι → R) (S : Set G) : Ideal (MvPolynomial ι R) :=
  ⨅ x ∈ S, RingHom.ker (eval (c x))

@[simp]
theorem mem_coordVanishingIdeal_iff {p : MvPolynomial ι R} :
    p ∈ coordVanishingIdeal c S ↔ ∀ x ∈ S, eval (c x) p = 0 := by
  simp only [coordVanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker]

/-- The constant polynomial one vanishes on the set exactly when the set is empty. -/
theorem one_mem_coordVanishingIdeal_iff [Nontrivial R] :
    1 ∈ coordVanishingIdeal c S ↔ S = ∅ := by
  simp only [mem_coordVanishingIdeal_iff, map_one, one_ne_zero]
  exact ⟨fun h ↦ Set.eq_empty_of_forall_notMem h, by rintro rfl x hx; exact hx⟩

/-- A larger set imposes more conditions on its vanishing ideal. -/
theorem coordVanishingIdeal_antitone (c : G → ι → R) : Antitone (coordVanishingIdeal c) := by
  intro S T h
  unfold coordVanishingIdeal
  exact iInf_le_iInf_of_subset h

/-- Over a field this is the vanishing ideal of the coordinate image. -/
theorem coordVanishingIdeal_eq_mvPolynomial_vanishingIdeal_image {K : Type*} [Field K]
    (c : G → ι → K) (S : Set G) :
    coordVanishingIdeal c S = MvPolynomial.vanishingIdeal K (c '' S) := by
  ext p
  simp only [mem_coordVanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff, Set.forall_mem_image,
    MvPolynomial.aeval_eq_eval]

namespace IsAlgebraicSet

/-- A point belongs to an algebraic set if and only if all polynomials in its
vanishing ideal vanish at the point. -/
theorem mem_iff (hS : IsAlgebraicSet c S) {x : G} :
    x ∈ S ↔ ∀ p ∈ coordVanishingIdeal c S, eval (c x) p = 0 :=
  ⟨fun hx _ hp ↦ mem_coordVanishingIdeal_iff.mp hp x hx,
    fun h ↦ hS x fun p hp ↦ h p (mem_coordVanishingIdeal_iff.mpr hp)⟩

theorem subset_of_coordVanishingIdeal_le (hT : IsAlgebraicSet c T)
    (h : coordVanishingIdeal c T ≤ coordVanishingIdeal c S) : S ⊆ T :=
  fun x hx ↦ hT.mem_iff.mpr fun _ hp ↦ mem_coordVanishingIdeal_iff.mp (h hp) x hx

end IsAlgebraicSet

/-- Algebraic sets are precisely the common zero sets of families of polynomials. -/
theorem isAlgebraicSet_iff_exists :
    IsAlgebraicSet c S ↔
      ∃ P : Set (MvPolynomial ι R),
        S = c ⁻¹' affineZeroLocus (fun p : P ↦ (p : MvPolynomial ι R)) := by
  constructor
  · intro h
    refine ⟨↑(coordVanishingIdeal c S), ?_⟩
    ext x
    rw [h.mem_iff, mem_preimage, mem_affineZeroLocus]
    exact ⟨fun h p ↦ h p.val p.property, fun h p hp ↦ h ⟨p, hp⟩⟩
  rintro ⟨P, rfl⟩ x hx
  refine mem_affineZeroLocus.mpr fun p ↦ hx p.val fun y hy ↦ ?_
  exact mem_affineZeroLocus.mp hy p

/-- The algebraic sets in the coordinates `c ∘ f` are exactly the preimages
under `f` of algebraic sets in the coordinates `c`. -/
theorem isAlgebraicSet_comp_iff {H : Type*} {f : H → G} {A : Set H} :
    IsAlgebraicSet (c ∘ f) A ↔ ∃ B, IsAlgebraicSet c B ∧ A = f ⁻¹' B := by
  constructor
  · intro h
    obtain ⟨P, rfl⟩ := isAlgebraicSet_iff_exists.mp h
    rw [preimage_comp]
    exact ⟨_, isAlgebraicSet_iff_exists.mpr ⟨P, rfl⟩, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨P, rfl⟩ := isAlgebraicSet_iff_exists.mp hB
    rw [← preimage_comp]
    exact isAlgebraicSet_iff_exists.mpr ⟨P, rfl⟩

/-- The zero set of one polynomial in the given coordinates is algebraic. -/
theorem isAlgebraicSet_setOf_eval_eq_zero (c : G → ι → R) (p : MvPolynomial ι R) :
    IsAlgebraicSet c {x | eval (c x) p = 0} :=
  isAlgebraicSet_iff.mpr fun _ h ↦ h p fun _ hx ↦ hx

theorem isAlgebraicSet_univ (c : G → ι → R) : IsAlgebraicSet c Set.univ := fun _ _ ↦ trivial

theorem isAlgebraicSet_iInter {κ : Sort*} {s : κ → Set G} (h : ∀ i, IsAlgebraicSet c (s i)) :
    IsAlgebraicSet c (⋂ i, s i) := by
  intro x hx
  exact mem_iInter.mpr fun i ↦ h i x fun p hp ↦ hx p fun y hy ↦ hp y (mem_iInter.mp hy i)

namespace IsAlgebraicSet

theorem inter (hS : IsAlgebraicSet c S) (hT : IsAlgebraicSet c T) :
    IsAlgebraicSet c (S ∩ T) := fun x h ↦
  ⟨hS x fun p hp ↦ h p fun y hy ↦ hp y hy.1, hT x fun p hp ↦ h p fun y hy ↦ hp y hy.2⟩

/-- Inverse images under polynomial changes of coordinates are algebraic. -/
theorem preimage (h : IsAlgebraicSet c S) {H κ : Type*} {d : H → κ → R} {f : H → G}
    (hf : ∀ i, ∃ q : MvPolynomial κ R, ∀ y, eval (d y) q = c (f y) i) :
    IsAlgebraicSet d (f ⁻¹' S) := by
  choose q hq using hf
  have hei (y : H) (p : MvPolynomial ι R) :
      eval (d y) (aeval q p) = eval (c (f y)) p := by
    rw [← aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    simp only [aeval_eq_eval, hq]
  intro x hx
  apply h
  intro p hp
  rw [← hei]
  apply hx
  intro y hy
  rw [hei]
  exact hp _ hy

end IsAlgebraicSet

/-- Every two-sided translation has algebraic preimages of algebraic sets. -/
def HasAlgebraicTranslates [Mul G] (c : G → ι → R) : Prop :=
  ∀ (S : Set G), IsAlgebraicSet c S → ∀ (a b : G),
    IsAlgebraicSet c ((fun x ↦ a * x * b) ⁻¹' S)

/-- Test algebraicity of the preimage for each pair of translating elements. -/
theorem hasAlgebraicTranslates_iff [Mul G] :
    HasAlgebraicTranslates c ↔ ∀ (S : Set G), IsAlgebraicSet c S → ∀ (a b : G),
      IsAlgebraicSet c ((fun x ↦ a * x * b) ⁻¹' S) := Iff.rfl

namespace IsAlgebraicSet

/-- Right translation has algebraic preimages of algebraic sets. -/
theorem preimage_mul_right [MulOneClass G] (hM : IsAlgebraicSet c S)
    (ha : HasAlgebraicTranslates c) (b : G) : IsAlgebraicSet c ((· * b) ⁻¹' S) := by
  simpa only [one_mul] using hasAlgebraicTranslates_iff.mp ha _ hM 1 b

/-- Left translation preserves algebraic sets. -/
theorem image_mul_left [Group G] (hM : IsAlgebraicSet c S)
    (ha : HasAlgebraicTranslates c) (a : G) : IsAlgebraicSet c ((a * ·) '' S) := by
  rw [Set.image_mul_left]
  simpa only [mul_one] using hasAlgebraicTranslates_iff.mp ha _ hM a⁻¹ 1

/-- The times at which a polynomial path belongs to an algebraic set are
either finite or all times. No uniform bound on the degrees is necessary. -/
theorem mem_of_polynomial_path {K G ι : Type*} [CommRing K] [IsDomain K]
    {c : G → ι → K} {S : Set G} (hS : IsAlgebraicSet c S) {f : K → G}
    (hp : ∀ i, ∃ q : Polynomial K, ∀ t, q.eval t = c (f t) i)
    (hs : (f ⁻¹' S).Infinite) (t : K) : f t ∈ S := by
  choose q hq using hp
  apply isAlgebraicSet_iff.mp hS
  intro p h
  have he (s : K) : (MvPolynomial.aeval q p).eval s = MvPolynomial.eval (c (f s)) p := by
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    simp only [Polynomial.coe_aeval_eq_eval, hq, aeval_eq_eval]
  have hz : MvPolynomial.aeval q p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hs.mono ?_
    intro s hmem
    rw [Set.mem_ofPred_eq, he, h _ (Set.mem_preimage.mp hmem), Polynomial.eval_zero]
  rw [← he, hz, Polynomial.eval_zero]

/-- Minimize an arbitrary property among algebraic subsets of a given set. -/
theorem exists_minimal [IsNoetherianRing (MvPolynomial ι R)] (hS : IsAlgebraicSet c S)
    {P : Set G → Prop} (h : P S) :
    ∃ M ⊆ S, IsAlgebraicSet c M ∧ P M ∧
      ∀ T ⊆ M, IsAlgebraicSet c T → P T → T = M := by
  let F := {T | T ⊆ S ∧ IsAlgebraicSet c T ∧ P T}
  obtain ⟨M, ⟨hMS, hM, hp⟩, hm⟩ := exists_maximalFor_of_wellFoundedGT
    (· ∈ F) (coordVanishingIdeal c) ⟨S, Subset.rfl, hS, h⟩
  refine ⟨M, hMS, hM, hp, fun T hTM hT ht ↦ Subset.antisymm hTM ?_⟩
  exact hT.subset_of_coordVanishingIdeal_le
    (hm ⟨hTM.trans hMS, hT, ht⟩ (coordVanishingIdeal_antitone c hTM))

end IsAlgebraicSet

end TauCeti
