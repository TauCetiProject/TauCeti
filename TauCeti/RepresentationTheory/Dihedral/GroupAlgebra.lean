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
public import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.FiniteType
import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.MonoidAlgebra.Adjoin
import TauCeti.GroupTheory.Coxeter.NilCoxeter.Algebra
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Dihedral group algebras in characteristic two

For positive `q`, the algebra with relations `x² = y² = 0` and `(xy)^q = (yx)^q` has the
basis `wordBasis` of words `x^a (yx)^i y^b` with `a,b ∈ {0,1}` and `0 ≤ i < q`.
Independence follows by mapping to the dihedral nilCoxeter algebra and using its basis indexed
by group elements. This works over any commutative semiring. Over a nontrivial commutative ring
the rank is `4q`.

For a commutative ring of characteristic two and `q = 2^n`, `groupAlgebraEquiv` identifies this
presentation with the group algebra of `DihedralGroup (2 * q)`, sending the letters to adjacent
reflections minus one. This gives the alternating paths used in the representation theory of
dihedral 2-groups. See Ringel, *The indecomposable representations of the dihedral 2-groups*
(1975).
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
  | mul_pow_comm : WordRel ((FreeAlgebra.ι R false * FreeAlgebra.ι R true) ^ q)
      ((FreeAlgebra.ι R true * FreeAlgebra.ι R false) ^ q)

/-- The algebra on x and y with `x² = y² = 0` and `(xy)^q = (yx)^q`.
For `q = 2^n` in characteristic two see `groupAlgebraEquiv` for its group algebra description. -/
abbrev WordAlgebra := RingQuot (WordRel R q)

namespace WordAlgebra

/-- The two letters, with false standing for x and true for y. -/
def letter (i : Bool) : WordAlgebra R q :=
  RingQuot.mkAlgHom R (WordRel R q) (FreeAlgebra.ι R i)

@[simp]
theorem mkAlgHom_ι (i : Bool) :
    RingQuot.mkAlgHom R (WordRel R q) (FreeAlgebra.ι R i) = letter R q i := by
  rfl

@[simp]
theorem letter_mul_self (i : Bool) : letter R q i * letter R q i = 0 := by
  simpa only [letter, map_mul, map_zero] using
    RingQuot.mkAlgHom_rel R (WordRel.square (R := R) (q := q) i)

/-- The two alternating words of length twice q coincide. -/
theorem letter_mul_pow_comm :
    (letter R q false * letter R q true) ^ q =
      (letter R q true * letter R q false) ^ q := by
  simpa only [letter, map_pow, map_mul] using
    RingQuot.mkAlgHom_rel R (WordRel.mul_pow_comm (R := R) (q := q))

variable {R q}

/-- Evaluate words in a pair of elements satisfying the three relations. -/
def lift {A : Type*} [Semiring A] [Algebra R A] (f : Bool → A)
    (hs : ∀ i, f i * f i = 0) (ht : (f false * f true) ^ q = (f true * f false) ^ q) :
    WordAlgebra R q →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    intro a b h
    cases h with
    | square i => simp [hs]
    | mul_pow_comm => simpa using ht⟩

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
        _ = (X * Y) ^ (k.val + 1) := by rw [e, letter_mul_pow_comm]
        _ = _ := by rw [pow_succ, ← mul_assoc, mul_pow_mul]
    cases b
    · simpa [word, ht] using mem true k true
    · simp only [word, ite_true, ← mul_assoc Y (X * _) Y, ht,
        mul_assoc _ Y Y, letter_mul_self, mul_zero, Submodule.zero_mem]

/-- For positive q the normal words span, over any commutative semiring. -/
@[simp]
theorem span_range_word_eq_top [NeZero q] : Submodule.span R (Set.range (word R q)) = ⊤ := by
  let S := Submodule.span R (Set.range (word R q))
  refine top_unique fun a ha ↦ ?_
  clear ha
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R (WordRel R q) a
  induction b using FreeAlgebra.induction_ι_mul with
  | one =>
    rw [map_one]
    exact Submodule.subset_span ⟨(false, 0, false), by simp [word]⟩
  | smul c b hb => rw [map_smul]; exact S.smul_mem c hb
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | ι_mul i b hb =>
    rw [map_mul, mkAlgHom_ι]
    have hs : S ≤ S.comap (LinearMap.mulLeft R (letter R q i)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact letter_mul_word_mem R q i j
    exact hs hb

/-- At q = 1 the letters commute, as in the Klein four group algebra in characteristic two. -/
theorem commute_letter_wordAlgebra_one : Commute (letter R 1 false) (letter R 1 true) := by
  simpa only [Commute, SemiconjBy, pow_one] using letter_mul_pow_comm R 1

variable {R q}

/-- Maps out of the presentation are determined by the two letters. -/
@[ext]
theorem hom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : WordAlgebra R q →ₐ[R] A}
    (h : ∀ i, f (letter R q i) = g (letter R q i)) : f = g :=
  RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext h))

section Model

open CoxeterSystem

variable (R q)

private abbrev matrix (q : ℕ) := CoxeterMatrix.I (2 * q - 2)

local notation "C" => (matrix q).toCoxeterSystem
local notation "J" => Bool × Fin q × Bool
local notation "T" => (C).nilCoxeterT R

private theorem entry [NeZero q] {i j : Fin 2} (h : i ≠ j) : matrix q i j = 2 * q := by
  rw [matrix, CoxeterMatrix.I_apply_of_ne _ h]
  have := NeZero.pos q
  omega

private theorem alternating_even {A : Type*} [Monoid A] (f : Fin 2 → A)
    (i j : Fin 2) (n : ℕ) :
    ((alternatingWord i j (2 * n)).map f).prod = (f i * f j) ^ n := by
  induction n with
  | zero => simp [alternatingWord]
  | succ n ih =>
    rw [Nat.mul_succ, show 2 * n + 2 = 2 * n + 1 + 1 from rfl,
      alternatingWord_succ, alternatingWord_succ]
    simp only [List.concat_eq_append, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, pow_succ, mul_assoc]

private def model [NeZero q] : WordAlgebra R q →ₐ[R] (C).nilCoxeterAlgebra R :=
  WordAlgebra.lift (fun b ↦ T ((C).simple (if b then 1 else 0)))
    (fun _ ↦ (C).nilCoxeterT_simple_mul_self R _) (by
      have h := (C).prod_map_nilCoxeterT_braidWord R 0 1
      rw [braidWord, braidWord, entry q zero_ne_one, entry q one_ne_zero,
        alternating_even, alternating_even] at h
      exact h)

-- The final bit determines the last letter. The empty and longest words occur only once.
private def normal (j : J) : List (Fin 2) :=
  let n := 2 * j.2.1.val + j.1.toNat + j.2.2.toNat
  if j.2.2 then alternatingWord 0 1 n else alternatingWord 1 0 n

private theorem reduced [NeZero q] (j : J) : (C).IsReduced (normal q j) := by
  obtain ⟨a, k, b⟩ := j
  cases b <;> simp only [normal, Bool.false_eq_true, ↓reduceIte] <;>
    apply (C).isReduced_alternatingWord <;> left <;>
    simp only [entry q zero_ne_one, entry q one_ne_zero] <;>
    cases a <;> simp only [Bool.toNat] <;> omega

private theorem normal_length (j : J) :
    (normal q j).length = 2 * j.2.1.val + j.1.toNat + j.2.2.toNat := by
  simp only [normal]
  split <;> rw [length_alternatingWord]

-- In the interior, alternating products with opposite last letters cannot coincide:
-- their equality would kill a positive power smaller than the order of the rotation.
private theorem distinct [NeZero q] {m : ℕ} (hm : 0 < m) (hlt : m < 2 * q) :
    (C).wordProd (alternatingWord 0 1 m) ≠ (C).wordProd (alternatingWord 1 0 m) := by
  intro h
  have hd := orderOf_dvd_of_pow_eq_one (((C).wordProd_alternatingWord_eq_comm_iff 0 1 m).mp h)
  rw [(C).orderOf_simple_mul_simple, entry q zero_ne_one] at hd
  exact hlt.not_ge (Nat.le_of_dvd hm hd)

private theorem normal_injective [NeZero q] :
    Function.Injective (fun j : J ↦ (C).wordProd (normal q j)) := by
  intro x y h
  change (C).wordProd (normal q x) = (C).wordProd (normal q y) at h
  have e := congrArg (C).length h
  rw [(reduced q x).eq, (reduced q y).eq, normal_length, normal_length] at e
  obtain ⟨a, k, b⟩ := x
  obtain ⟨c, l, d⟩ := y
  change 2 * k.val + a.toNat + b.toNat = 2 * l.val + c.toNat + d.toNat at e
  simp only [normal] at h
  rw [e] at h
  cases b <;> cases d
  · cases a <;> cases c <;> simp [Fin.ext_iff, Bool.toNat] at e ⊢ <;> omega
  · apply False.elim
    refine distinct q (m := 2 * l.val + c.toNat + true.toNat) ?_ ?_ h.symm
    all_goals cases a <;> cases c <;> simp only [Bool.toNat] at e ⊢ <;> omega
  · apply False.elim
    refine distinct q (m := 2 * l.val + c.toNat + false.toNat) ?_ ?_ h
    all_goals cases a <;> cases c <;> simp only [Bool.toNat] at e ⊢ <;> omega
  · cases a <;> cases c <;> simp [Fin.ext_iff, Bool.toNat] at e ⊢ <;> omega

private theorem model_word [NeZero q] (j : J) :
    model R q (word R q j) = (C).nilCoxeterBasis R ((C).wordProd (normal q j)) := by
  rw [CoxeterSystem.nilCoxeterBasis_apply, (C).nilCoxeterT_wordProd R (reduced q j)]
  obtain ⟨a, k, b⟩ := j
  cases a <;> cases b <;>
    simp only [normal, word, model, map_mul, map_one, map_pow, lift_letter,
      Bool.toNat, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, one_mul, mul_one]
  · rw [alternating_even]
  · rw [alternatingWord_succ, List.concat_eq_append, List.map_append, List.prod_append,
      alternating_even]
    simp
  · rw [alternatingWord_succ' _ _ _, if_pos (even_two_mul _), List.map_cons,
      List.prod_cons, alternating_even]
  · rw [alternatingWord_succ, List.concat_eq_append, List.map_append, List.prod_append,
      alternatingWord_succ' _ _ _, if_pos (even_two_mul _), List.map_cons, List.prod_cons,
      alternating_even]
    simp

/-- The normal words are independent over any commutative semiring.
At zero the indexing type is empty. -/
theorem linearIndependent_word : LinearIndependent R (word R q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact linearIndependent_empty_type
  let : NeZero q := ⟨hq⟩
  apply LinearIndependent.of_comp (model R q).toLinearMap
  have he : (model R q).toLinearMap ∘ word R q =
      (C).nilCoxeterBasis R ∘ (fun j ↦ (C).wordProd (normal q j)) := funext (model_word R q)
  rw [he]
  exact ((C).nilCoxeterBasis R).linearIndependent.comp _ (normal_injective q)

end Model

/-- Over a nontrivial commutative semiring, the presentation with trivial power
relation at exponent zero has infinite rank. -/
theorem aleph0_le_rank_wordAlgebra_zero [Nontrivial R] :
    Cardinal.aleph0 ≤ Module.rank R (WordAlgebra R 0) := by
  apply Cardinal.aleph0_le.mpr
  intro n
  cases n with
  | zero => simp
  | succ n =>
    let f : WordAlgebra R 0 →ₐ[R] WordAlgebra R (n + 1) :=
      lift (letter R (n + 1)) (letter_mul_self R (n + 1)) (by simp)
    let v := fun i : Fin (n + 1) => (letter R 0 true * letter R 0 false) ^ i.val
    refine Module.le_rank_iff.mpr ⟨v, LinearIndependent.of_comp f.toLinearMap ?_⟩
    have he : f.toLinearMap ∘ v = word R (n + 1) ∘ (fun i => (false, i, false)) := by
      funext i
      simp [v, f, word]
    rw [he]
    exact (linearIndependent_word R (n + 1)).comp _ (by intro i j h; simpa using h)

end WordAlgebra

/-- For positive q, the words x^a (yx)^i y^b form a basis over any commutative semiring. -/
def wordBasis [NeZero q] : Basis (Bool × Fin q × Bool) R (WordAlgebra R q) :=
  Basis.mk (WordAlgebra.linearIndependent_word R q) (WordAlgebra.span_range_word_eq_top R q).ge

/-- The alternating words freely generate the underlying module for positive `q`. -/
instance [NeZero q] : Module.Free R (WordAlgebra R q) :=
  Module.Free.of_basis (wordBasis R q)

/-- The alternating word basis is finite for positive `q`. -/
instance [NeZero q] : Module.Finite R (WordAlgebra R q) :=
  Module.Finite.of_basis (wordBasis R q)

@[simp]
theorem wordBasis_apply [NeZero q] (j : Bool × Fin q × Bool) :
    wordBasis R q j = WordAlgebra.word R q j := by
  rw [wordBasis, Basis.coe_mk]

/-- For positive q over a commutative semiring satisfying the strong rank condition,
the presentation has rank 4q. At zero its infinite rank gives finrank zero. -/
@[simp]
theorem finrank_wordAlgebra [StrongRankCondition R] :
    finrank R (WordAlgebra R q) = 4 * q := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [mul_zero]
    exact Cardinal.toNat_eq_zero.mpr (.inr (WordAlgebra.aleph0_le_rank_wordAlgebra_zero (R := R)))
  let : NeZero q := ⟨hq⟩
  rw [finrank_eq_card_basis (wordBasis R q)]
  simp [Fintype.card_prod, Nat.mul_comm]
  omega

end

noncomputable section

open WordAlgebra

variable (R : Type*) [CommRing R] (m : ℕ)

local notation "D" => DihedralGroup m
local notation "ι" => MonoidAlgebra.of R D

/-- The two adjacent reflections minus the identity, in the order x, y. -/
def reflectionDiff (i : Bool) : MonoidAlgebra R D :=
  ι (sr (if i then 1 else 0)) - 1

theorem reflectionDiff_def (i : Bool) :
    reflectionDiff R m i = ι (sr (if i then 1 else 0)) - 1 := (rfl)

open scoped Pointwise in
/-- The two adjacent reflection differences generate the entire group algebra. -/
@[simp↓]
theorem adjoin_range_reflectionDiff :
    Algebra.adjoin R (Set.range (reflectionDiff R m)) = ⊤ := by
  let S := Algebra.adjoin R (Set.range (reflectionDiff R m))
  have hs (i : Bool) : ι (sr (if i then 1 else 0)) ∈ S := by
    have h : reflectionDiff R m i ∈ S := Algebra.subset_adjoin ⟨i, rfl⟩
    simpa only [reflectionDiff, sub_add_cancel] using S.add_mem h S.one_mem
  have hM : Submonoid.closure ({sr 0, sr 1} : Set D) = ⊤ := by
    simpa [Subgroup.closure_toSubmonoid, Set.inv_insert, inv_sr] using
      congrArg Subgroup.toSubmonoid (closure_dihedralSr_add_one (0 : ZMod m))
  have h : Algebra.adjoin R (ι '' {sr 0, sr 1}) = ⊤ :=
    top_unique fun f _ => MonoidAlgebra.mem_adjoin_image_of_iff.mpr (by simp [hM])
  rw [← top_le_iff, ← h]
  apply Algebra.adjoin_le
  rintro _ ⟨_, (rfl | rfl), rfl⟩
  exacts [hs false, hs true]

variable [CharP R 2]

local notation "x₀" => reflectionDiff R m false
local notation "y₀" => reflectionDiff R m true

@[simp]
theorem reflectionDiff_mul_self (i : Bool) : reflectionDiff R m i * reflectionDiff R m i = 0 := by
  have : CharP (MonoidAlgebra R D) 2 := charP_of_injective_algebraMap' R 2
  simp only [reflectionDiff, CharTwo.sub_eq_add, add_mul, mul_add, one_mul, mul_one,
    ← map_mul, sr_mul_self, map_one]
  rw [add_comm 1, CharTwo.add_self_eq_zero]

/-- The anticommutator of the two differences is supported on the two rotations by one step. -/
theorem reflectionDiff_mul_add_mul :
    x₀ * y₀ + y₀ * x₀ = ι (r 1) + ι ((r 1)⁻¹) := by
  have : CharP (MonoidAlgebra R D) 2 := charP_of_injective_algebraMap' R 2
  simp only [reflectionDiff, Bool.false_eq_true, ↓reduceIte, CharTwo.sub_eq_add, add_mul,
    mul_add, one_mul, mul_one, ← map_mul, sr_mul_sr, sub_zero, zero_sub, inv_r]
  let z := ι (sr 0) + ι (sr 1) + 1
  calc
    _ = ι (r 1) + ι (r (-1)) + (z + z) := by unfold z; ac_rfl
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

end

noncomputable section

open WordAlgebra

variable (R : Type*) [CommRing R] [CharP R 2] (n : ℕ)

local notation "D" => DihedralGroup (2 * 2 ^ n)
local notation "ι" => MonoidAlgebra.of R D
local notation "x₀" => reflectionDiff R (2 * 2 ^ n) false
local notation "y₀" => reflectionDiff R (2 * 2 ^ n) true

/-- The two alternating products of reflection differences of length `2 * 2^n` agree. -/
theorem reflectionDiff_mul_pow_comm :
    (x₀ * y₀) ^ (2 ^ n) = (y₀ * x₀) ^ (2 ^ n) := by
  have : CharP (MonoidAlgebra R D) 2 := charP_of_injective_algebraMap' R 2
  have hc : Commute (x₀ * y₀) (y₀ * x₀) := by
    rw [Commute, SemiconjBy]
    simp only [← mul_assoc]
    simp only [mul_assoc x₀ y₀ y₀, mul_assoc y₀ x₀ x₀, reflectionDiff_mul_self,
      zero_mul, mul_zero]
  have hr : (r 1 : D) ^ (2 ^ n) = (r 1)⁻¹ ^ (2 ^ n) := by
    rw [inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, ← two_mul, r_one_pow_n]
  rw [← CharTwo.add_eq_zero, ← add_pow_char_pow_of_commute 2 n hc,
    reflectionDiff_mul_add_mul,
    add_pow_char_pow_of_commute 2 n ((Commute.refl (r 1 : D)).inv_right.map ι),
    ← map_pow, ← map_pow, hr, CharTwo.add_self_eq_zero]

/-- Evaluate the presented algebra at the two reflection differences. -/
private def toGroupAlgebra : WordAlgebra R (2 ^ n) →ₐ[R] MonoidAlgebra R D :=
  lift (reflectionDiff R (2 * 2 ^ n)) (reflectionDiff_mul_self R (2 * 2 ^ n))
    (reflectionDiff_mul_pow_comm R n)

private theorem toGroupAlgebra_letter (i : Bool) :
    toGroupAlgebra R n (letter R (2 ^ n) i) = reflectionDiff R (2 * 2 ^ n) i :=
  lift_letter _ _ _ _

private theorem toGroupAlgebra_surjective : Function.Surjective (toGroupAlgebra R n) := by
  refine (AlgHom.range_eq_top _).mp ?_
  rw [← top_le_iff, ← adjoin_range_reflectionDiff R (2 * 2 ^ n)]
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  exact ⟨_, toGroupAlgebra_letter R n i⟩

/-- Over a commutative ring of characteristic two, the algebra for `q = 2^n` is the group
algebra of the dihedral group of order `4 * 2^n`. Letters map to reflection differences. -/
def groupAlgebraEquiv : WordAlgebra R (2 ^ n) ≃ₐ[R] MonoidAlgebra R D :=
  AlgEquiv.ofBijective (toGroupAlgebra R n) (by
    have : Nontrivial R := CharP.nontrivial_of_char_ne_one (v := 2) (by decide)
    refine OrzechProperty.bijective_of_surjective_of_finrank_le
      (toGroupAlgebra R n).toLinearMap (toGroupAlgebra_surjective R n) ?_
    rw [finrank_wordAlgebra, (MonoidAlgebra.coeffLinearEquiv R (S := R) (M := D)).finrank_eq,
      finrank_finsupp_self, DihedralGroup.card]
    omega)

@[simp]
theorem groupAlgebraEquiv_letter (i : Bool) :
    groupAlgebraEquiv R n (letter R (2 ^ n) i) = reflectionDiff R (2 * 2 ^ n) i := by
  -- The bijectivity proof is for the underlying linear map, so match its coercion
  -- with that of the algebra homomorphism in ofBijective_apply.
  erw [groupAlgebraEquiv, AlgEquiv.ofBijective_apply, toGroupAlgebra_letter]

@[simp]
theorem groupAlgebraEquiv_symm_reflectionDiff (i : Bool) :
    (groupAlgebraEquiv R n).symm (reflectionDiff R (2 * 2 ^ n) i) = letter R (2 ^ n) i :=
  (groupAlgebraEquiv R n).symm_apply_eq.mpr (groupAlgebraEquiv_letter R n i).symm

/-- The inverse sends either distinguished reflection to the corresponding letter plus one. -/
@[simp]
theorem groupAlgebraEquiv_symm_single_sr (i : Bool) :
    (groupAlgebraEquiv R n).symm (MonoidAlgebra.single (sr (if i then 1 else 0)) 1) =
      letter R (2 ^ n) i + 1 := by
  apply (groupAlgebraEquiv R n).symm_apply_eq.mpr
  rw [map_add, map_one, groupAlgebraEquiv_letter, reflectionDiff_def, sub_add_cancel,
    MonoidAlgebra.of_apply]

@[simp]
theorem groupAlgebraEquiv_symm_single_sr_zero :
    (groupAlgebraEquiv R n).symm (MonoidAlgebra.single (sr 0) 1) =
      letter R (2 ^ n) false + 1 :=
  groupAlgebraEquiv_symm_single_sr R n false

@[simp]
theorem groupAlgebraEquiv_symm_single_sr_one :
    (groupAlgebraEquiv R n).symm (MonoidAlgebra.single (sr 1) 1) =
      letter R (2 ^ n) true + 1 :=
  groupAlgebraEquiv_symm_single_sr R n true

end

end TauCeti.Dihedral
