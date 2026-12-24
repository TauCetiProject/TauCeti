/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Basic
public import Mathlib.LinearAlgebra.FreeAlgebra
import TauCeti.LinearAlgebra.FreeAlgebra
import TauCeti.RingTheory.WordSeries.Filtration

/-!
# Proper algebraic systems

An algebraic system in noncommuting letters `ι` and unknowns `κ` is a family of equations
`zₖ = pₖ(x, z)`, whose right sides are noncommutative polynomials in the letters `xᵢ` and the
unknowns `zⱼ`, that is, elements of `FreeAlgebra R (ι ⊕ κ)`. It is *proper* when no `pₖ` has a
constant term or a term `c zⱼ`. A solution is a family of word series without constant terms that
satisfies the equations.

Every proper system has exactly one solution. When series without constant terms are substituted for
the unknowns of `pₖ`, the coefficient at a word `w` only depends on the coefficients of these series
at words shorter than `w`, so the solution is the limit of the successive approximations that start
at `0`. The coefficients lie in an arbitrary commutative semiring, such as `ℕ`, and there may be
infinitely many letters and unknowns.

## Main definitions

* `TauCeti.WordSeries.IsProperSystem`: proper algebraic systems.
* `TauCeti.WordSeries.substSystem`: the substitution of word series for the unknowns.
* `TauCeti.WordSeries.IsSolution`: the solutions of an algebraic system.

## Main results

* `TauCeti.WordSeries.coeff_substSystem_congr`: the dependence of the coefficients of a
  substitution on those of the substituted series.
* `TauCeti.WordSeries.existsUnique_isSolution`: a proper system has exactly one solution.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Definition 6.6.1 and Proposition 6.6.3.
* A. Salomaa, M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*, Springer, 1978,
  Chapter IV.
* The definitions and the proof by successive approximation are adapted from the Axiom
  formalization of Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0):
  `IsProperAlgebraicSystem`, `substNC` and `IsAlgSystemSolution` in
  `EnumerativeCombinatorics/Definitions.lean`, and `constantCoeff_substNC_eq_zero`,
  `coeff_substNC_eq_of_forall_length_lt`, `eq_of_isAlgSystemSolution` and
  `existsUnique_isAlgSystemSolution` in
  `EnumerativeCombinatorics/NoncommutativeSeries/ProperSystem.lean`.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

open FreeAlgebra (basisFreeMonoid)

variable {ι κ R : Type*} [CommSemiring R]

/-- The algebraic system `zₖ = pₖ(x, z)`, with letters `xᵢ = Sum.inl i` and unknowns
`zⱼ = Sum.inr j`, is proper when no `pₖ` has a constant term or a term `c zⱼ`. -/
@[mk_iff]
structure IsProperSystem (p : κ → FreeAlgebra R (ι ⊕ κ)) : Prop where
  /-- The right sides have no constant terms. -/
  repr_one (k : κ) : (basisFreeMonoid R (ι ⊕ κ)).repr (p k) 1 = 0
  /-- No right side has a term that is a multiple of one unknown. -/
  repr_of_inr (k j : κ) : (basisFreeMonoid R (ι ⊕ κ)).repr (p k) (.of (.inr j)) = 0

/-- The substitution of the series `r j` for the unknowns `zⱼ = Sum.inr j` in noncommutative
polynomials: the `R`-algebra homomorphism that sends each letter to itself and `zⱼ` to `r j`. -/
def substSystem (r : κ → WordSeries ι R) : FreeAlgebra R (ι ⊕ κ) →ₐ[R] WordSeries ι R :=
  FreeAlgebra.lift R (Sum.elim X r)

theorem substSystem_def (r : κ → WordSeries ι R) :
    substSystem r = FreeAlgebra.lift R (Sum.elim X r) := (rfl)

@[simp] theorem substSystem_ι_inl (r : κ → WordSeries ι R) (i : ι) :
    substSystem r (FreeAlgebra.ι R (.inl i)) = X i := by simp [substSystem]

@[simp] theorem substSystem_ι_inr (r : κ → WordSeries ι R) (j : κ) :
    substSystem r (FreeAlgebra.ι R (.inr j)) = r j := by simp [substSystem]

/-- The substitution in a word multiplies the series substituted for its letters. -/
theorem substSystem_basisFreeMonoid (r : κ → WordSeries ι R) (u : FreeMonoid (ι ⊕ κ)) :
    substSystem r (basisFreeMonoid R (ι ⊕ κ) u) = (u.toList.map (Sum.elim X r)).prod := by
  simp [substSystem, map_list_prod, Function.comp_def]

/-- The coefficients of a substitution, as a sum over the words of the polynomial. -/
theorem coeff_substSystem (r : κ → WordSeries ι R) (p : FreeAlgebra R (ι ⊕ κ))
    (w : FreeMonoid ι) : coeff w (substSystem r p) =
      ((basisFreeMonoid R (ι ⊕ κ)).repr p).sum fun u c =>
        c * coeff w (u.toList.map (Sum.elim X r)).prod := by
  conv_lhs => rw [← (basisFreeMonoid R (ι ⊕ κ)).linearCombination_repr p]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, coeff_sum, coeff_smul,
    substSystem_basisFreeMonoid, smul_eq_mul]

/-- The series substituted for the letters and unknowns have no constant terms if those substituted
for the unknowns have none. -/
private theorem constantCoeff_sumElim_X {r : κ → WordSeries ι R}
    (hr : ∀ j, constantCoeff (r j) = 0) (a : ι ⊕ κ) : constantCoeff (Sum.elim X r a) = 0 := by
  cases a <;> simp [hr]

/-- Substituting series without constant terms preserves the constant term. -/
theorem constantCoeff_substSystem {r : κ → WordSeries ι R} (hr : ∀ j, constantCoeff (r j) = 0)
    (p : FreeAlgebra R (ι ⊕ κ)) :
    constantCoeff (substSystem r p) = (basisFreeMonoid R (ι ⊕ κ)).repr p 1 := by
  rw [constantCoeff_apply, coeff_substSystem, Finsupp.sum_eq_single 1 _ (by simp)]
  · simp
  · intro u _ hu
    have h := list_prod_map_mem_filtration_length (l := u.toList)
      fun a _ => constantCoeff_sumElim_X hr a
    rw [(mem_filtration _ _).mp h 1 (by simpa [List.length_pos_iff, FreeMonoid.ext_iff] using hu),
      mul_zero]

/-- Let `p` be a polynomial without terms `c zⱼ`, and let `r` and `r'` be families of series without
constant terms that agree at all words of length less than `m`. Then the substitutions of `r` and
`r'` in `p` agree at all words of length at most `m`. -/
theorem coeff_substSystem_congr {p : FreeAlgebra R (ι ⊕ κ)}
    (hp : ∀ j, (basisFreeMonoid R (ι ⊕ κ)).repr p (.of (.inr j)) = 0) {r r' : κ → WordSeries ι R}
    (hr : ∀ j, constantCoeff (r j) = 0) (hr' : ∀ j, constantCoeff (r' j) = 0) {m : ℕ}
    (h : ∀ j w, w.toList.length < m → coeff w (r j) = coeff w (r' j)) {w : FreeMonoid ι}
    (hw : w.toList.length ≤ m) : coeff w (substSystem r p) = coeff w (substSystem r' p) := by
  rw [coeff_substSystem, coeff_substSystem]
  refine Finsupp.sum_congr fun u hu => ?_
  rw [Finsupp.mem_support_iff] at hu
  congr 1
  rcases hl : u.toList with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp
  · obtain rfl : u = .of a := FreeMonoid.ext hl
    obtain i | j := a
    · simp
    · exact absurd (hp j) hu
  · exact coeff_list_prod_map_congr (fun a _ => constantCoeff_sumElim_X hr a)
      (fun a _ => constantCoeff_sumElim_X hr' a) (fun a _ => Sum.rec (by simp) h a)
      (by simp only [List.length_cons]; omega)

/-- A solution of the algebraic system `zₖ = pₖ(x, z)` is a family of series without constant terms
that satisfies the equations. -/
@[mk_iff]
structure IsSolution (p : κ → FreeAlgebra R (ι ⊕ κ)) (r : κ → WordSeries ι R) : Prop where
  /-- The components of a solution have no constant terms. -/
  constantCoeff_eq_zero (k : κ) : constantCoeff (r k) = 0
  /-- The components of a solution satisfy the equations of the system. -/
  eq_substSystem (k : κ) : r k = substSystem r (p k)

variable {p : κ → FreeAlgebra R (ι ⊕ κ)}

/-- A proper system has at most one solution. -/
theorem IsSolution.unique {r r' : κ → WordSeries ι R} (hr : IsSolution p r)
    (hp : IsProperSystem p) (hr' : IsSolution p r') : r = r' := by
  have key (n : ℕ) : ∀ k w, w.toList.length < n → coeff w (r k) = coeff w (r' k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro k w hw
      rw [hr.eq_substSystem, hr'.eq_substSystem]
      exact coeff_substSystem_congr (hp.repr_of_inr k) hr.constantCoeff_eq_zero
        hr'.constantCoeff_eq_zero ih (Nat.lt_succ_iff.mp hw)
  ext k w
  exact key _ k w (Nat.lt_succ_self _)

/-- **Existence and uniqueness of solutions**: every proper algebraic system has exactly one
solution. -/
theorem existsUnique_isSolution (hp : IsProperSystem p) : ∃! r, IsSolution p r := by
  -- The successive approximations `A 0 = 0` and `A (n + 1) = p(x, A n)`.
  let A (n : ℕ) : κ → WordSeries ι R := (fun r k => substSystem r (p k))^[n] 0
  have hA (n : ℕ) : A (n + 1) = fun k => substSystem (A n) (p k) :=
    Function.iterate_succ_apply' ..
  have hA₀ (n : ℕ) : ∀ k, constantCoeff (A n k) = 0 := by
    induction n with
    | zero => simp [A]
    | succ n ih => simp [hA, constantCoeff_substSystem ih, hp.repr_one]
  -- The approximations from the `n`-th on agree at the words of length less than `n`.
  have hstab (n : ℕ) : ∀ m, n ≤ m → ∀ k w, w.toList.length < n →
      coeff w (A m k) = coeff w (A n k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro (_ | m) hm k w hw
      · omega
      · simp only [hA]
        exact coeff_substSystem_congr (hp.repr_of_inr k) (hA₀ m) (hA₀ n) (ih m (by omega))
          (Nat.lt_succ_iff.mp hw)
  -- The limit of the approximations.
  let r (k : κ) : WordSeries ι R := mk fun w => coeff w (A (w.toList.length + 1) k)
  have hr (n : ℕ) (k : κ) (w : FreeMonoid ι) (hw : w.toList.length < n) :
      coeff w (r k) = coeff w (A n k) := by
    rw [coeff_mk, hstab _ n hw k w (Nat.lt_succ_self _)]
  have hr₀ (k : κ) : constantCoeff (r k) = 0 := by
    rw [constantCoeff_apply, hr 1 k 1 (by simp), ← constantCoeff_apply, hA₀]
  refine existsUnique_of_exists_of_unique ⟨r, hr₀, fun k => ?_⟩
    fun _ _ hs hs' => hs.unique hp hs'
  ext w
  rw [hr _ k w (Nat.lt_succ_self _), hA]
  exact coeff_substSystem_congr (hp.repr_of_inr k) (hA₀ _) hr₀ (fun j v hv => (hr _ j v hv).symm)
    le_rfl

end TauCeti.WordSeries
