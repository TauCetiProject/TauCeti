/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.RingTheory.MvPolynomial.Demazure.Laurent.Basic
import TauCeti.GroupTheory.Coxeter.Matsumoto
import TauCeti.RingTheory.MvPolynomial.Demazure.Laurent.Span
import TauCeti.Algebra.MvPolynomial.Laurent.IndependentRenaming
import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.Tactic.LinearCombination

/-!
# Laurent independence of the Demazure–Lusztig operators

The adjacent Laurent operators determine an operator for every permutation via its reduced
expressions. Over a domain, the expansion in fraction-field multiples of variable renamings is
triangular in Coxeter length. Its leading coefficient is the product of the successive
conjugates of the adjacent swap coefficients. Consequently these operators are linearly
independent over the Laurent ring, with coefficients multiplying the outputs.

The triangular argument adapts `TauCeti.linearIndependent_demazurePerm`. For the rational
expansion method, see Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*,
(4.3.10)–(4.3.11).
-/

public section

namespace TauCeti.LaurentRing

open BraidGroup CoxeterSystem Finset

variable {R : Type*} [CommRing R] {n : ℕ}

local notation "L" => LaurentRing R (Fin n)
local notation "F" => FractionRing L
local notation "P" => Equiv.Perm (Fin n)
local notation "Cox" => permCoxeterSystem n
local notation "ι" => algebraMap L F

/-- The adjacent Laurent Demazure–Lusztig operators satisfy the type-A braid words. -/
theorem prod_map_adjDemazureLusztig_braidWord (t : R) (r s : Fin (n - 1)) :
    ((braidWord (CoxeterMatrix.A (n - 1)) r s).map (adjDemazureLusztig t n)).prod =
      ((braidWord (CoxeterMatrix.A (n - 1)) s r).map (adjDemazureLusztig t n)).prod := by
  rcases eq_or_ne r s with rfl | hrs
  · rfl
  have hv : (r : ℕ) ≠ s := fun h ↦ hrs (Fin.ext h)
  by_cases hadj : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r
  · rw [braidWord, coxeterMatrixA_eq_three hadj, braidWord, coxeterMatrixA_eq_three hadj.symm,
      prod_map_alternatingWord_three, prod_map_alternatingWord_three]
    rcases hadj with h | h
    · exact (adjDemazureLusztig_braid t n h).symm
    · exact adjDemazureLusztig_braid t n h
  · have h2 : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r := by omega
    rw [braidWord, coxeterMatrixA_eq_two h2, braidWord, coxeterMatrixA_eq_two h2.symm,
      prod_map_alternatingWord_two, prod_map_alternatingWord_two]
    rcases h2 with h | h
    · exact (adjDemazureLusztig_comm t n (by omega : (r : ℕ) + 1 < s)).eq
    · exact (adjDemazureLusztig_comm t n (by omega : (s : ℕ) + 1 < r)).eq.symm

/-- The Laurent Demazure–Lusztig operator computed along a reduced expression of a permutation. -/
noncomputable def demazureLusztigPerm (t : R) (w : P) : Module.End R L :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (adjDemazureLusztig t n)
    (prod_map_adjDemazureLusztig_braidWord t)).choose w

/-- Every reduced expression computes the same Laurent Demazure–Lusztig operator. -/
theorem demazureLusztigPerm_wordProd (t : R) {ω : List (Fin (n - 1))} (hω : (Cox).IsReduced ω) :
    demazureLusztigPerm t ((Cox).wordProd ω) = (ω.map (adjDemazureLusztig t n)).prod :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (adjDemazureLusztig t n)
    (prod_map_adjDemazureLusztig_braidWord t)).choose_spec.1 ω hω

/-- The Laurent span of the reduced-word operators, with coefficients multiplying on the
left, is contained in the Laurent operator algebra. -/
theorem span_mulLeft_demazureLusztigPerm_le (t : R) :
    Submodule.span R {x | ∃ (p : L) (w : P),
      x = LinearMap.mulLeft R p * demazureLusztigPerm t w} ≤
      (demazureLusztigSubalgebra t n).toSubmodule := by
  rw [demazureLusztigSubalgebra_eq_span_mulLeft]
  apply Submodule.span_mono
  rintro x ⟨p, w, rfl⟩
  refine ⟨p, demazureLusztigPerm t w, ?_, rfl⟩
  obtain ⟨ω, hω, rfl⟩ := (Cox).exists_isReduced w
  rw [demazureLusztigPerm_wordProd t hω]
  apply Subalgebra.list_prod_mem
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact Algebra.subset_adjoin ⟨i, rfl⟩

variable [IsDomain R]

local notation "ρ" => (fun w : P ↦
  (IsFractionRing.ringEquivOfRingEquiv (AlgEquiv.toRingEquiv (renameEquiv (R := R) w)) : F ≃+* F))

section Swap

variable {σ : Type*} {i j : σ}

local notation "A" => LaurentRing R σ
local notation "ιA" => algebraMap A (FractionRing A)

/-- The coefficient of the swap of variables `i` and `j` in the rational action. -/
noncomputable def demazureLusztigSwapCoeff (t : R) (i j : σ) : FractionRing A :=
  ιA (algebraMap R A t * X i - X j) / ιA (X i - X j)

/-- The swap coefficient is the parameter-weighted difference divided by the variable
difference. -/
theorem demazureLusztigSwapCoeff_def (t : R) (i j : σ) :
    demazureLusztigSwapCoeff t i j =
      ιA (algebraMap R A t * X i - X j) / ιA (X i - X j) := (rfl)

/-- The swap coefficient for distinct variables is nonzero for every parameter. -/
theorem demazureLusztigSwapCoeff_ne_zero (t : R) (hij : i ≠ j) :
    demazureLusztigSwapCoeff t i j ≠ 0 := by
  classical
  rw [demazureLusztigSwapCoeff_def]
  apply div_ne_zero
  · intro hm
    have h := (IsFractionRing.injective A (FractionRing A)) (hm.trans (map_zero ιA).symm)
    have ht : t = 1 := by
      apply sub_eq_zero.mp
      simpa using congrArg (aeval (R := R) (fun _ : σ ↦ (1 : Rˣ))) h
    subst t
    rw [map_one, one_mul] at h
    exact (isRegular_X_sub_X (R := R) hij).ne_zero h
  · exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (isRegular_X_sub_X (R := R) hij).mem_nonZeroDivisors

/-- In the fraction field, the Demazure–Lusztig operator is a combination of the
swap of the two variables and the identity. -/
theorem algebraMap_demazureLusztig_apply [DecidableEq σ] (t : R) (hij : i ≠ j) (f : A) :
    ιA (demazureLusztig t hij f) =
      demazureLusztigSwapCoeff t i j * ιA (rename (Equiv.swap i j) f) +
        (ιA (algebraMap R A t) - demazureLusztigSwapCoeff t i j) * ιA f := by
  have h := congrArg (algebraMap A (FractionRing A)) (X_sub_X_mul_demazureLusztig t hij f)
  simp only [map_mul, map_add, map_sub] at h
  have hden : ιA (X i - X j) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (isRegular_X_sub_X (R := R) hij).mem_nonZeroDivisors
  have hc : ιA (X i - X j) * demazureLusztigSwapCoeff t i j =
      ιA (algebraMap R A t * X i - X j) := by
    rw [demazureLusztigSwapCoeff_def, mul_comm, div_mul_cancel₀ _ hden]
  apply mul_left_cancel₀ hden
  simp only [map_sub, map_mul] at hc ⊢
  linear_combination h - (ιA (rename (Equiv.swap i j) f) - ιA f) * hc

end Swap

local notation "adjSwapCoeff" => (fun t (r : Fin (n - 1)) ↦
  demazureLusztigSwapCoeff t (strand r) (strandSucc r))

private theorem algebraMap_adjDemazureLusztig_apply (t : R) (r : Fin (n - 1)) (f : L) :
    ι (adjDemazureLusztig t n r f) =
      adjSwapCoeff t r * ι (rename (transposition r) f) +
        (ι (algebraMap R L t) - adjSwapCoeff t r) * ι f := by
  have he : adjDemazureLusztig t n r = demazureLusztig t (strand_ne_strandSucc r) := by
    rw [adjDemazureLusztig_def]
    exact demazureLusztig_congr t (Fin.ext (val_strand r).symm)
      (Fin.ext (val_strandSucc r).symm) _ _
  rw [he, algebraMap_demazureLusztig_apply, ← transposition_eq_swap]

/-- The coefficient of a variable permutation in the rational expansion of a word in the
adjacent operators. The two summands correspond to using or omitting the first swap. -/
noncomputable def demazureLusztigWordCoeff (t : R) : List (Fin (n - 1)) → P → F
  | [], v => if v = 1 then 1 else 0
  | r :: ω, v =>
    adjSwapCoeff t r * ρ (transposition r)
        (demazureLusztigWordCoeff t ω (transposition r * v)) +
      (ι (algebraMap R L t) - adjSwapCoeff t r) * demazureLusztigWordCoeff t ω v

/-- The empty word has only the identity term. -/
@[simp] theorem demazureLusztigWordCoeff_nil (t : R) (v : P) :
    demazureLusztigWordCoeff t [] v = if v = 1 then 1 else 0 := (rfl)

/-- Prepending a generator either permutes the preceding coefficients or leaves them in place. -/
theorem demazureLusztigWordCoeff_cons (t : R) (r : Fin (n - 1)) (ω : List (Fin (n - 1))) (v : P) :
    demazureLusztigWordCoeff t (r :: ω) v =
      adjSwapCoeff t r * ρ (transposition r)
          (demazureLusztigWordCoeff t ω (transposition r * v)) +
        (ι (algebraMap R L t) - adjSwapCoeff t r) *
          demazureLusztigWordCoeff t ω v := (rfl)

/-- At or above a word's length, only its full product can occur in the rational expansion. -/
theorem demazureLusztigWordCoeff_eq_zero (t : R) {ω : List (Fin (n - 1))}
    (v : P) (hv : ω.length ≤ (Cox).length v) (hne : v ≠ (Cox).wordProd ω) :
    demazureLusztigWordCoeff t ω v = 0 := by
  induction ω generalizing v with
  | nil =>
    rw [CoxeterSystem.wordProd_nil] at hne
    simp [hne]
  | cons r ω ih =>
    simp only [List.length_cons] at hv
    have hskip : demazureLusztigWordCoeff t ω v = 0 := by
      apply ih v (by omega)
      intro he
      rw [he] at hv
      have := (Cox).length_wordProd_le ω
      omega
    have hlen := (Cox).length_simple_mul v r
    rw [permCoxeterSystem_simple] at hlen
    have hswap : demazureLusztigWordCoeff t ω (transposition r * v) = 0 := by
      apply ih _ (by omega)
      intro he
      apply hne
      simpa only [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple, ← mul_assoc,
        transposition_mul_self, one_mul] using congrArg (transposition r * ·) he
    rw [demazureLusztigWordCoeff_cons, hskip, hswap]
    simp

/-- The leading coefficient of a reduced word is the product of the first swap coefficient
and the conjugate of the leading coefficient of the tail. Iterating this formula starting
from the empty word gives the product of successive conjugates. -/
private theorem demazureLusztigWordCoeff_wordProd_cons (t : R) {r : Fin (n - 1)}
    {ω : List (Fin (n - 1))} (hω : (Cox).IsReduced (r :: ω)) :
    demazureLusztigWordCoeff t (r :: ω) ((Cox).wordProd (r :: ω)) =
      adjSwapCoeff t r *
        ρ (transposition r) (demazureLusztigWordCoeff t ω ((Cox).wordProd ω)) := by
  have hlen : ω.length < (Cox).length ((Cox).wordProd (r :: ω)) := by
    rw [hω.eq]
    simp
  have hskip := demazureLusztigWordCoeff_eq_zero t ((Cox).wordProd (r :: ω))
    (Nat.le_of_lt hlen) (fun he ↦ by
      rw [he] at hlen
      exact (Nat.not_lt_of_ge ((Cox).length_wordProd_le ω)) hlen)
  rw [demazureLusztigWordCoeff_cons, hskip, mul_zero, add_zero]
  simp [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple, ← mul_assoc,
    transposition_mul_self]

/-- The leading coefficient is the product of successive conjugates of the adjacent swap
coefficients. The right fold takes the product from the last generator to the first, conjugating
the accumulated product by the next swap before multiplying by its coefficient. -/
theorem demazureLusztigWordCoeff_wordProd (t : R) {ω : List (Fin (n - 1))}
    (hω : (Cox).IsReduced ω) :
    demazureLusztigWordCoeff t ω ((Cox).wordProd ω) =
      ω.foldr (fun r b ↦ adjSwapCoeff t r * ρ (transposition r) b) 1 := by
  induction ω with
  | nil => simp
  | cons r ω ih =>
    rw [demazureLusztigWordCoeff_wordProd_cons t hω, List.foldr_cons,
      ih (by simpa using hω.drop 1)]

/-- Every reduced word has a nonzero leading coefficient in the rational expansion. -/
theorem demazureLusztigWordCoeff_wordProd_ne_zero (t : R) {ω : List (Fin (n - 1))}
    (hω : (Cox).IsReduced ω) : demazureLusztigWordCoeff t ω ((Cox).wordProd ω) ≠ 0 := by
  rw [demazureLusztigWordCoeff_wordProd t hω]
  clear hω
  induction ω with
  | nil => simp
  | cons r ω ih =>
    exact mul_ne_zero (demazureLusztigSwapCoeff_ne_zero t (strand_ne_strandSucc r))
      ((map_ne_zero _).2 ih)

/-- After embedding into the fraction field, the action of a word is the sum of its
variable-permutation terms with their rational coefficients. -/
theorem algebraMap_prod_adjDemazureLusztig_apply (t : R) (ω : List (Fin (n - 1))) (f : L) :
    ι ((ω.map (adjDemazureLusztig t n)).prod f) =
      ∑ v : P, demazureLusztigWordCoeff t ω v * ι (rename v f) := by
  classical
  induction ω with
  | nil =>
    simp [demazureLusztigWordCoeff_nil, ite_mul]
  | cons r ω ih =>
    let g : L := (ω.map (adjDemazureLusztig t n)).prod f
    let s := transposition r
    have hswap : ι (rename s g) =
        ∑ v : P, ρ s (demazureLusztigWordCoeff t ω (s * v)) * ι (rename v f) := by
      have h := congrArg (ρ s) ih
      simp only [IsFractionRing.ringEquivOfRingEquiv_algebraMap, map_sum, map_mul,
        AlgEquiv.coe_toRingEquiv, renameEquiv_apply,
        rename_rename, ← Equiv.Perm.coe_mul] at h
      rw [h]
      simpa only [Equiv.coe_mulLeft, ← mul_assoc, s, transposition_mul_self, one_mul] using
        (Equiv.sum_comp (Equiv.mulLeft s)
          (fun v => ρ s (demazureLusztigWordCoeff t ω v) * ι (rename (s * v) f))).symm
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      algebraMap_adjDemazureLusztig_apply, demazureLusztigWordCoeff_cons]
    rw [hswap, ih]
    simp only [s, mul_sum, ← sum_add_distrib, add_mul, mul_assoc]

private theorem sum_mul_demazureLusztigWordCoeff_eq_zero (a : P → P → F) (t : R)
    (hexpand : ∀ w f, ι (demazureLusztigPerm t w f) = ∑ v, a w v * ι (rename v f))
    (p : P → F) (hrel : ∀ f, ∑ w, p w * ι (demazureLusztigPerm t w f) = 0) :
    ∀ v, ∑ w, p w * a w v = 0 := by
  classical
  let c (v : P) := ∑ w, p w * a w v
  have hvanish (f : L) : ∑ v, c v * ι (rename v f) = 0 := by
    simp only [c, sum_mul]
    rw [sum_comm]
    simpa only [hexpand, mul_sum, mul_assoc] using hrel f
  -- Clear a common denominator to use the Laurent renaming independence theorem.
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors L) univ c
  choose b hb using fun v ↦ hd v (mem_univ v)
  have hind : LinearIndependent L (fun v : P ↦ (rename v : L → L)) :=
    (linearIndependent_rename R (Fin n) (Fin n)).comp _
      (fun _ _ h ↦ Equiv.ext (congrFun h))
  have hscaled : (∑ v, b v • (fun f : L ↦ rename v f)) = 0 := by
    funext f
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    apply IsFractionRing.injective L F
    have he := congrArg (fun z : F ↦ ι (d : L) * z) (hvanish f)
    simpa only [map_sum, map_mul, map_zero, hb, Algebra.smul_def, mul_sum, ← mul_assoc,
      mul_zero] using he
  have hb0 := Fintype.linearIndependent_iff.mp hind _ hscaled
  intro v
  have he := hb v
  rw [hb0 v, map_zero, Algebra.smul_def] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property)

/-- The permutation-indexed Laurent Demazure–Lusztig operators are linearly independent
over the Laurent ring, acting by multiplication on the left. -/
theorem linearIndependent_demazureLusztigPerm (t : R) :
    LinearIndependent L (fun w : P ↦ (demazureLusztigPerm t w : L → L)) := by
  classical
  choose ω hω hprod using fun w : P ↦ (Cox).exists_isReduced w
  have hw (w : P) : (Cox).wordProd (ω w) = w := by
    exact (hprod w).symm
  let a (w v : P) := demazureLusztigWordCoeff t (ω w) v
  have hexpand (w : P) (f : L) :
      ι (demazureLusztigPerm t w f) = ∑ v, a w v * ι (rename v f) := by
    have hop : demazureLusztigPerm t w = ((ω w).map (adjDemazureLusztig t n)).prod := by
      simpa only [hw w] using demazureLusztigPerm_wordProd t (hω w)
    rw [hop]
    exact algebraMap_prod_adjDemazureLusztig_apply t (ω w) f
  rw [Fintype.linearIndependent_iff]
  intro p hp
  have hrel (f : L) : ∑ w, ι (p w) * ι (demazureLusztigPerm t w f) = 0 := by
    have h : ∑ w, p w * demazureLusztigPerm t w f = 0 := by
      simpa using congrFun hp f
    simpa using congrArg (algebraMap L F) h
  have hz := sum_mul_demazureLusztigWordCoeff_eq_zero a t hexpand (fun w ↦ ι (p w)) hrel
  have hp0 : ∀ w, ι (p w) = 0 := by
    apply Matrix.forall_eq_zero_of_sum_mul_eq_zero a (Cox).length
    · intro v
      apply (isRegular_iff_ne_zero.mpr _).right
      simpa only [a, hw v] using demazureLusztigWordCoeff_wordProd_ne_zero t (hω v)
    · intro u v huv hne
      apply demazureLusztigWordCoeff_eq_zero t v _ _
      · simpa only [← (hω u).eq, hw u] using huv
      · simpa only [hw u] using hne
    · exact hz
  exact fun w ↦ IsFractionRing.injective L F (by simpa only [map_zero] using hp0 w)

end TauCeti.LaurentRing
