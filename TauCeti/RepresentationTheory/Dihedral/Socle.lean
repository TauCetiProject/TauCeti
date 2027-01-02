/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Dihedral.Complement
public import TauCeti.RingTheory.SimpleModule.Essential
import TauCeti.RingTheory.KrullSchmidt.Regular

/-!
# Regular modules of the dihedral word algebra

Over a field, for positive `q`, the common alternating product of length `2q` spans both
the left and the right socle. The regular module is indecomposable and nonuniserial.
Thus killing this single word gives the full socle quotient used for representations of
dihedral 2-groups in characteristic two. See C. M. Ringel, *The indecomposable
representations of the dihedral 2-groups* (1975).
-/

public section

namespace TauCeti.Dihedral.WordAlgebra

/-- Over any nontrivial commutative semiring the submodules of the left regular module
are not totally ordered, for every `q` including zero. -/
theorem not_total_submodule (R : Type*) [CommSemiring R] [Nontrivial R] (q : ℕ) :
    ¬ Std.Total (α := Submodule (WordAlgebra R q) (WordAlgebra R q)) (· ≤ ·) := by
  -- Each generator can vanish under a homomorphism in which the other survives.
  have hx : letter R 1 false ≠ 0 := by
    intro h
    exact longest_ne_zero R 1 (by simp [longest_def, h])
  let f (i j : Bool) := if j = i then 0 else letter R 1 false
  let g (i : Bool) : WordAlgebra R q →ₐ[R] WordAlgebra R 1 :=
    lift (f i) (by intro j; by_cases h : j = i <;> simp [f, h]) (by cases i <;> simp [f])
  let K (i : Bool) := RingHom.ker (g i).toRingHom
  have mem (i j : Bool) : letter R q j ∈ K i ↔ j = i := by
    simp [K, RingHom.mem_ker, g, f, hx]
  have eq {i j : Bool} (h : K i ≤ K j) : i = j :=
    (mem j i).mp (h ((mem i i).mpr rfl))
  intro ht
  exact (total_of (· ≤ ·) (K false) (K true)).elim
    (fun h ↦ Bool.false_ne_true (eq h)) (fun h ↦ Bool.false_ne_true (eq h).symm)

section Semifield

variable (k : Type*) [Semifield k] (q : ℕ)

-- Use the same least-submodule argument for multiplication on either side.
private theorem isAtom_and_isEssential_span_longest (S : Type*) [Semiring S] [SMul k S]
    [Module S (WordAlgebra k q)] [IsScalarTower k S (WordAlgebra k q)]
    (h : ∀ a : WordAlgebra k q, a ≠ 0 → ∃ (b : S) (c : k), c ≠ 0 ∧ b • a = c • longest k q) :
    IsAtom (Submodule.span S {longest k q}) ∧ IsEssential (Submodule.span S {longest k q}) := by
  refine isLeast_ne_bot_iff_isAtom_and_isEssential.mp
    ⟨Submodule.span_singleton_eq_bot.not.mpr (longest_ne_zero k q), ?_⟩
  intro U hU
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨b, c, hc, hb⟩ := h a ha0
  rw [Submodule.span_singleton_le_iff_mem, ← U.smul_mem_iff hc, ← hb]
  exact U.smul_mem b ha

variable [NeZero q]

/-- Every nonzero left ideal contains the minimal left ideal of the longest word. -/
theorem isAtom_and_isEssential_longestIdeal :
    IsAtom (longestIdeal k q) ∧ IsEssential (longestIdeal k q) := by
  rw [longestIdeal_def]
  apply isAtom_and_isEssential_span_longest
  intro a ha
  obtain ⟨b, c, hc, hb, _⟩ := exists_mul_eq_smul_longest ha
  exact ⟨b, c, hc, (smul_eq_mul b a).trans hb⟩

/-- Every nonzero right ideal contains the minimal right ideal of the longest word. -/
theorem isAtom_and_isEssential_span_longest_op :
    IsAtom (Submodule.span (WordAlgebra k q)ᵐᵒᵖ {longest k q}) ∧
      IsEssential (Submodule.span (WordAlgebra k q)ᵐᵒᵖ {longest k q}) := by
  apply isAtom_and_isEssential_span_longest
  intro a ha
  obtain ⟨b, c, hc, _, hb⟩ := exists_mul_eq_smul_longest ha
  exact ⟨MulOpposite.op b, c, hc, (op_smul_eq_mul b a).trans hb⟩

end Semifield

open Polynomial in
/-- The left regular module is indecomposable if the coefficient semiring is
indecomposable over itself. This includes the infinite word algebra at exponent zero. -/
theorem isIndecomposableModule (R : Type*) [CommSemiring R] (q : ℕ)
    (hR : IsIndecomposableModule R R) :
    IsIndecomposableModule (WordAlgebra R q) (WordAlgebra R q) := by
  let A := WordAlgebra R q
  let ε : A →ₐ[R] R := lift (fun _ ↦ 0) (by simp) (by simp)
  let g (i : Bool) : A[X] := C (letter R q i) * X
  have mul (i j : Bool) : g i * g j = C (letter R q i * letter R q j) * (X * X) := by
    rw [map_mul, ← (commute_X _).mul_mul_mul_comm]
  have pow (i j : Bool) : (g i * g j) ^ q =
      C ((letter R q i * letter R q j) ^ q) * (X * X) ^ q := by
    rw [mul, map_pow, ((commute_X _).symm.mul_right (commute_X _).symm).mul_pow]
  let f : A →ₐ[R] A[X] := lift g (by simp [mul]) (by rw [pow, pow, letter_mul_pow_comm])
  let atOne := eval₂AlgHom (AlgHom.id R A) 1 (fun _ ↦ Commute.one_right _)
  let atZero := eval₂AlgHom (AlgHom.id R A) 0 (fun _ ↦ Commute.zero_right _)
  have h₁ : atOne.comp f = AlgHom.id R A := by
    apply hom_ext
    intro i
    simp [f, g, atOne, A]
  have h₀ : atZero.comp f = (Algebra.ofId R A).comp ε := by
    apply hom_ext
    intro i
    simp [f, g, atZero, ε]
  apply hR.of_injective_polynomial ε f
  · exact Function.LeftInverse.injective (g := atOne) (fun a ↦ DFunLike.congr_fun h₁ a)
  · intro a
    simpa [atZero, eval₂_at_zero] using DFunLike.congr_fun h₀ a

variable (k : Type*) [Field k] (q : ℕ) [NeZero q]

/-- The left socle is the two-sided ideal generated by the common longest word. -/
theorem socle_eq_longestIdeal :
    socle (WordAlgebra k q) (WordAlgebra k q) = longestIdeal k q := by
  obtain ⟨ha, he⟩ := isAtom_and_isEssential_longestIdeal k q
  have := isSimpleModule_iff_isAtom.mpr ha
  exact (he.eq_socle_of_isSemisimpleModule inferInstance).symm

/-- The right socle is the same one-dimensional subspace as the left socle. -/
theorem restrictScalars_socle_op :
    (socle (WordAlgebra k q)ᵐᵒᵖ (WordAlgebra k q)).restrictScalars k =
      Submodule.span k {longest k q} := by
  obtain ⟨ha, he⟩ := isAtom_and_isEssential_span_longest_op k q
  have := isSimpleModule_iff_isAtom.mpr ha
  rw [← he.eq_socle_of_isSemisimpleModule inferInstance]
  refine le_antisymm ?_ (Submodule.span_le_restrictScalars _ _ _)
  rw [← restrictScalars_longestIdeal]
  intro a ha
  rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton] at ha
  obtain ⟨b, rfl⟩ := ha
  rw [Submodule.restrictScalars_mem, MulOpposite.smul_eq_mul_unop]
  apply Ideal.mul_mem_right
  rw [longestIdeal_def]
  exact Ideal.mem_span_singleton_self _

end TauCeti.Dihedral.WordAlgebra
