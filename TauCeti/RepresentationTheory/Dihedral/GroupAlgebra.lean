/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.FiniteType

/-!
# Dihedral group algebras in characteristic two

For the representation-theoretic application see Ringel, *The indecomposable representations
of the dihedral 2-groups* (1975). In Mathlib's notation the group with four times q elements
is indexed by twice q. The two generators of the algebra are the differences between
adjacent reflections and the identity.

We first span the presented algebra by alternating words. In the group algebra the sum of
the two length-two words is the sum of a rotation and its inverse. Taking powers of two
gives the top relation. The rank comparison takes place in the group algebra, so we need
no freeness assumption on the quotient.
-/

public section

open Module

open DihedralGroup

namespace TauCeti.Dihedral

noncomputable section

variable (R : Type*) [CommSemiring R] (q : ℕ)

/-- Two square-zero generators with equal alternating products of length twice q. -/
inductive WordRel : FreeAlgebra R Bool → FreeAlgebra R Bool → Prop
  | square (i : Bool) : WordRel (FreeAlgebra.ι R i * FreeAlgebra.ι R i) 0
  | top : WordRel ((FreeAlgebra.ι R false * FreeAlgebra.ι R true) ^ q)
      ((FreeAlgebra.ι R true * FreeAlgebra.ι R false) ^ q)

/-- The dihedral presentation, defined independently of the characteristic. -/
abbrev WordAlgebra := RingQuot (WordRel R q)

namespace WordAlgebra

/-- The two letters, with false standing for x and true for y. -/
def letter (i : Bool) : WordAlgebra R q :=
  RingQuot.mkAlgHom R (WordRel R q) (FreeAlgebra.ι R i)

@[simp]
theorem letter_mul_self (i : Bool) : letter R q i * letter R q i = 0 := by
  simpa only [letter, map_mul, map_zero] using
    RingQuot.mkAlgHom_rel R (WordRel.square (R := R) (q := q) i)

/-- The two alternating words of length twice q coincide. -/
theorem top_eq :
    (letter R q false * letter R q true) ^ q =
      (letter R q true * letter R q false) ^ q := by
  simpa only [letter, map_pow, map_mul] using
    RingQuot.mkAlgHom_rel R (WordRel.top (R := R) (q := q))

variable {R q}

/-- Evaluate words in a pair of elements satisfying the three relations. -/
def lift {A : Type*} [Semiring A] [Algebra R A] (f : Bool → A)
    (hs : ∀ i, f i * f i = 0) (ht : (f false * f true) ^ q = (f true * f false) ^ q) :
    WordAlgebra R q →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    intro a b h
    cases h with
    | square i => simp [hs]
    | top => simpa using ht⟩

@[simp]
theorem lift_letter {A : Type*} [Semiring A] [Algebra R A] (f : Bool → A)
    (hs : ∀ i, f i * f i = 0) (ht : (f false * f true) ^ q = (f true * f false) ^ q)
    (i : Bool) : lift f hs ht (letter R q i) = f i := by
  rw [lift, letter, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

variable (R q)

local notation "X" => letter R q false
local notation "Y" => letter R q true

/-- Normal words are an optional x, followed by fewer than q copies of yx, then
an optional y. For positive q this lists the unit and just one longest word. -/
def word (j : Bool × Fin q × Bool) : WordAlgebra R q :=
  (if j.1 then X else 1) * (Y * X) ^ j.2.1.val * (if j.2.2 then Y else 1)

theorem word_def (j : Bool × Fin q × Bool) :
    word R q j =
      (if j.1 then X else 1) * (Y * X) ^ j.2.1.val * (if j.2.2 then Y else 1) := (rfl)

private lemma letter_mul_word_mem (i : Bool) (j : Bool × Fin q × Bool) :
    letter R q i * word R q j ∈ Submodule.span R (Set.range (word R q)) := by
  let S := Submodule.span R (Set.range (word R q))
  have mem (a : Bool) (k : Fin q) (b : Bool) : word R q (a, k, b) ∈ S :=
    Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨a, k, b⟩ := j
  have : NeZero q := ⟨by have := k.isLt; omega⟩
  cases i <;> cases a
  · simpa [word, mul_assoc] using mem true k b
  · simp [word, ← mul_assoc]
  · by_cases h : k.val = 0
    · cases b
      · simpa [word, h] using mem false 0 true
      · simp [word, h]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp [word, hm, pow_succ', ← mul_assoc]
  · by_cases h : k.val + 1 < q
    · simpa [word, pow_succ', mul_assoc] using mem false ⟨_, h⟩ b
    have e : k.val + 1 = q := by omega
    have ht : Y * (X * (Y * X) ^ k.val) = X * (Y * X) ^ k.val * Y := by
      calc
        _ = (Y * X) ^ (k.val + 1) := by rw [pow_succ', mul_assoc]
        _ = (X * Y) ^ (k.val + 1) := by rw [e, top_eq]
        _ = _ := by rw [pow_succ, ← mul_assoc, mul_pow_mul]
    cases b
    · simpa [word, ht] using mem true k true
    · simp only [word, ite_true, ← mul_assoc Y (X * _) Y, ht,
        mul_assoc _ Y Y, letter_mul_self, mul_zero, Submodule.zero_mem]

/-- For positive q the normal words span, over any commutative semiring. -/
theorem span_word [NeZero q] : Submodule.span R (Set.range (word R q)) = ⊤ := by
  let S := Submodule.span R (Set.range (word R q))
  let π := RingQuot.mkAlgHom R (WordRel R q)
  have stable (a : FreeAlgebra R Bool) : ∀ z ∈ S, π a * z ∈ S := by
    induction a using FreeAlgebra.induction with
    | grade0 c =>
      intro z hz
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact S.smul_mem c hz
    | grade1 i =>
      intro z hz
      -- The quotient map sends the free generator to the corresponding letter.
      change letter R q i * z ∈ S
      induction hz using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        exact letter_mul_word_mem R q i j
      | zero => rw [mul_zero]; exact S.zero_mem
      | add u v _ _ hu hv => rw [mul_add]; exact S.add_mem hu hv
      | smul c u _ hu => rw [mul_smul_comm]; exact S.smul_mem c hu
    | mul a b ha hb =>
      intro z hz
      rw [map_mul, mul_assoc]
      exact ha _ (hb _ hz)
    | add a b ha hb =>
      intro z hz
      rw [map_add, add_mul]
      exact S.add_mem (ha z hz) (hb z hz)
  refine top_unique fun a _ => ?_
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R (WordRel R q) a
  simpa only [mul_one] using stable b 1 (Submodule.subset_span
    ⟨(false, 0, false), by simp [word]⟩)

variable {R q}

/-- Maps out of the presentation are determined by the two letters. -/
@[ext]
theorem hom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : WordAlgebra R q →ₐ[R] A}
    (h : ∀ i, f (letter R q i) = g (letter R q i)) : f = g :=
  RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext h))

end WordAlgebra

end

noncomputable section

open WordAlgebra

variable (R : Type*) [CommRing R] (n : ℕ)

local notation "D" => DihedralGroup (2 * 2 ^ n)
local notation "ι" => MonoidAlgebra.of R D

/-- The two adjacent reflections minus the identity, in the order x, y. -/
def reflectionDiff (i : Bool) : MonoidAlgebra R D :=
  ι (sr (if i then 1 else 0)) - 1

theorem reflectionDiff_def (i : Bool) :
    reflectionDiff R n i = ι (sr (if i then 1 else 0)) - 1 := (rfl)

variable [CharP R 2]

local instance : CharP (MonoidAlgebra R D) 2 := charP_of_injective_algebraMap' R 2

local notation "x₀" => reflectionDiff R n false
local notation "y₀" => reflectionDiff R n true

@[simp]
theorem reflectionDiff_mul_self (i : Bool) : reflectionDiff R n i * reflectionDiff R n i = 0 := by
  rw [reflectionDiff, CharTwo.sub_eq_add, add_mul, mul_add, one_mul, mul_one, ← map_mul,
    sr_mul_self, map_one, add_comm 1, CharTwo.add_self_eq_zero]

/-- The anticommutator of the two differences is supported on the two rotations by one step. -/
theorem reflectionDiff_mul_add_mul :
    x₀ * y₀ + y₀ * x₀ = ι (r 1) + ι ((r 1)⁻¹) := by
  simp only [reflectionDiff, Bool.false_eq_true, ↓reduceIte, CharTwo.sub_eq_add, add_mul,
    mul_add, one_mul, mul_one, ← map_mul, sr_mul_sr, sub_zero, zero_sub, inv_r]
  let z := ι (sr 0) + ι (sr 1) + 1
  calc
    _ = ι (r 1) + ι (r (-1)) + (z + z) := by unfold z; ac_rfl
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- The two words of maximal length agree by Frobenius on commuting pairs. -/
theorem reflectionDiff_top :
    (x₀ * y₀) ^ (2 ^ n) = (y₀ * x₀) ^ (2 ^ n) := by
  have hc : Commute (x₀ * y₀) (y₀ * x₀) := by
    rw [Commute, SemiconjBy]
    rw [← mul_assoc, mul_assoc x₀ y₀ y₀, reflectionDiff_mul_self, mul_zero, zero_mul,
      ← mul_assoc, mul_assoc y₀ x₀ x₀, reflectionDiff_mul_self, mul_zero, zero_mul]
  have hr : (r 1 : D) ^ (2 ^ n) = (r 1)⁻¹ ^ (2 ^ n) := by
    rw [inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, ← two_mul, r_one_pow_n]
  rw [← CharTwo.add_eq_zero, ← add_pow_char_pow_of_commute 2 n hc,
    reflectionDiff_mul_add_mul,
    add_pow_char_pow_of_commute 2 n ((Commute.refl (r 1 : D)).inv_right.map ι),
    ← map_pow, ← map_pow, hr, CharTwo.add_self_eq_zero]

/-- Evaluate the presented algebra at the two reflection differences. -/
def toGroupAlgebra : WordAlgebra R (2 ^ n) →ₐ[R] MonoidAlgebra R D :=
  lift (reflectionDiff R n) (reflectionDiff_mul_self R n) (reflectionDiff_top R n)

@[simp]
theorem toGroupAlgebra_letter (i : Bool) :
    toGroupAlgebra R n (letter R (2 ^ n) i) = reflectionDiff R n i :=
  lift_letter _ _ _ _

/-- Adjacent reflections generate all rotations and all reflections. -/
theorem toGroupAlgebra_surjective : Function.Surjective (toGroupAlgebra R n) := by
  let S := (toGroupAlgebra R n).range
  have hs (i : Bool) : ι (sr (if i then 1 else 0)) ∈ S := by
    have h : reflectionDiff R n i ∈ S := ⟨_, toGroupAlgebra_letter R n i⟩
    simpa only [reflectionDiff, sub_add_cancel] using S.add_mem h S.one_mem
  have h₀ : ι (sr 0) ∈ S := hs false
  have h₁ : ι (sr 1) ∈ S := hs true
  have hr (k : ZMod (2 * 2 ^ n)) : ι (r k) ∈ S := by
    have h : ι (r 1) ∈ S := by
      simpa only [← map_mul, sr_mul_sr, sub_zero] using S.mul_mem h₀ h₁
    simpa only [← map_pow, r_one_pow, ZMod.natCast_zmod_val] using S.pow_mem h k.val
  intro a
  -- Express the required preimage as membership in the range subalgebra.
  change a ∈ S
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    cases g with
    | r k => exact hr k
    | sr k => simpa only [← map_mul, sr_mul_r, zero_add] using S.mul_mem h₀ (hr k)
  | add a b ha hb => exact S.add_mem ha hb
  | smul c a ha => exact S.toSubmodule.smul_mem c ha

/-- The images of the normal words are independent by the rank of the group algebra. -/
theorem linearIndependent_toGroupAlgebra_word :
    LinearIndependent R ((toGroupAlgebra R n).toLinearMap ∘ word R (2 ^ n)) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (v := 2) (by decide)
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [Set.range_comp, ← Submodule.map_span, span_word, Submodule.map_top,
      LinearMap.range_eq_top.mpr (toGroupAlgebra_surjective R n)]
  · rw [(MonoidAlgebra.coeffLinearEquiv R (S := R) (M := D)).finrank_eq, finrank_finsupp_self,
      DihedralGroup.card]
    simp [Fintype.card_prod, Nat.mul_comm]

/-- The relation ideal is complete, since the kernel meets the span of the words trivially. -/
theorem toGroupAlgebra_injective : Function.Injective (toGroupAlgebra R n) := by
  have h := Submodule.range_ker_disjoint (linearIndependent_toGroupAlgebra_word R n)
  rw [span_word, top_disjoint] at h
  exact LinearMap.ker_eq_bot.mp h

/-- Presentation of the group algebra of the dihedral group of order four times
the nth power of two, including the Klein four group at n = 0. -/
def groupAlgebraEquiv : WordAlgebra R (2 ^ n) ≃ₐ[R] MonoidAlgebra R D :=
  AlgEquiv.ofBijective (toGroupAlgebra R n)
    ⟨toGroupAlgebra_injective R n, toGroupAlgebra_surjective R n⟩

@[simp]
theorem groupAlgebraEquiv_letter (i : Bool) :
    groupAlgebraEquiv R n (letter R (2 ^ n) i) = reflectionDiff R n i :=
  toGroupAlgebra_letter R n i

/-- The alternating words form a basis of the presentation. -/
def wordBasis : Basis (Bool × Fin (2 ^ n) × Bool) R (WordAlgebra R (2 ^ n)) :=
  Basis.mk (LinearIndependent.of_comp _ (linearIndependent_toGroupAlgebra_word R n))
    (span_word R _).ge

@[simp]
theorem wordBasis_apply (j : Bool × Fin (2 ^ n) × Bool) :
    wordBasis R n j = word R (2 ^ n) j := by
  rw [wordBasis, Basis.coe_mk]

/-- Rank of the presented algebra, also for non-field coefficient rings. -/
theorem finrank_wordAlgebra : finrank R (WordAlgebra R (2 ^ n)) = 4 * 2 ^ n := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (v := 2) (by decide)
  rw [finrank_eq_card_basis (wordBasis R n)]
  simp [Fintype.card_prod, Nat.mul_comm]
  omega

/-- In the Klein four case the two square-zero letters commute. -/
theorem kleinFour_commute (S : Type*) [CommSemiring S] :
    Commute (letter S 1 false) (letter S 1 true) := by
  simpa only [Commute, SemiconjBy, pow_one] using top_eq S 1

end

end TauCeti.Dihedral
