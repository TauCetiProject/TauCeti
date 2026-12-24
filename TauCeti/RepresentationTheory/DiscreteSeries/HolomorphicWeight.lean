/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.Analysis.HeisenbergModel.Fock.NegBlock
import TauCeti.Order.Preorder.Finite

/-!
# Holomorphic functions of a weight for `U(ε)`

Let `n` be a finite index type, `ε : n → ℤˣ` a sign vector with unitary group
`U(ε) = TauCeti.Fock.unitaryGroup ε`, `o : n → ℤ` an ordering of the indices, and
`u : Φ → n → ℤ` a family of weights indexed by a finite type `Φ`. This file sets up the
holomorphic-weight layer of the holomorphic discrete series of `U(ε)`:

* the sign and gap conditions `TauCeti.DiscreteSeries.IsPosFirstOrder ε o` (the indices of
  sign `+1` come first in the order `o`) and `TauCeti.DiscreteSeries.HasHolGap ε w γ` (a weight
  jumps by at least `γ` from the positive block to the negative block);
* holomorphic functions of weight `u`,
  `TauCeti.DiscreteSeries.IsHolOfWeight ε o u F`: a function `F` on `U(ε)^Φ` that extends to a
  function `F'` on tuples of matrices, analytic at every product `h * b` with `h ∈ U(ε)^Φ` and
  `b` a tuple of elements of the block triangular group `TauCeti.blockTriangularGroup ℂ o`,
  transforming by
  `F'(h * b) = (∏ τ, Matrix.diagChar (u τ) (b τ)) * F h`; an optional second sign vector `ε'`
  (default `1`, for which the restriction is vacuous) restricts the conditions to pairs
  `(h, b)` whose components are block diagonal for `ε'`;
* the minor quotients `TauCeti.DiscreteSeries.holMinors ε w b` and
  `TauCeti.DiscreteSeries.holMinorsPi ε u h` built from `Matrix.principalMinorProd`.

The layer's basic constructions live with their canonical topics: the diagonal character
`Matrix.diagChar` beside `Matrix.principalMinorProd`, the block triangular group
`TauCeti.blockTriangularGroup` with the general linear group, and the block diagonal algebra
`TauCeti.Fock.blockDiagonalSubalgebra` and the diagonal torus `TauCeti.Fock.diagTorus` beside
`TauCeti.Fock.unitaryGroup` in the Fock model.

The companion dominance notion, `TauCeti.IsKDominant ε o w` (a weight does not increase along
`o` within a sign block), already lives in
`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant` and is reused unchanged: it is
the same condition as `New.IsKDominant` of the source.

## Main definitions

* `TauCeti.DiscreteSeries.IsPosFirstOrder`, `TauCeti.DiscreteSeries.HasHolGap`: the sign
  order and holomorphic gap conditions, together with
  `TauCeti.DiscreteSeries.exists_isPosFirstOrder_of_injective` (existence of a positive-first
  ordering reversing an injective map within each sign block).
* `TauCeti.DiscreteSeries.IsHolOfWeight`: holomorphic functions of a weight, with
  `isHolOfWeight_iff` and `isHolOfWeight_one_iff`.
* `TauCeti.DiscreteSeries.holMinors`, `TauCeti.DiscreteSeries.holMinorsPi`: quotients of
  products of principal minors, with `holMinors_one`, `holMinorsPi_one`, `holMinorsPi_eq_div`,
  `holMinors_diagonal_mul`, and `holMinorsPi_diagTorus_mul`.
* `TauCeti.DiscreteSeries.IsHolOfWeight.add`, `TauCeti.DiscreteSeries.IsHolOfWeight.sum`,
  `TauCeti.DiscreteSeries.IsHolOfWeight.mul`: closure of holomorphic functions of a weight under
  sums, finite linear combinations and products.
* `TauCeti.DiscreteSeries.IsHolOfWeight.continuousOn_blockDiagonalSubalgebra`,
  `TauCeti.DiscreteSeries.IsHolOfWeight.continuous`,
  `TauCeti.DiscreteSeries.IsHolOfWeight.apply_mul_diagTorus`: continuity on the `ε'`-block-diagonal
  locus (and globally when `ε' = 1`) and right diagonal-torus equivariance.
* `TauCeti.DiscreteSeries.isHolOfWeight_principalMinorProd`: for invertible `y`,
  `h ↦ ∏ τ, (y * h τ).principalMinorProd (u τ)` is holomorphic of weight `u`; the analyticity
  input is `Matrix.analyticAt_principalMinorProd`.
* `TauCeti.DiscreteSeries.IsPosFirstOrder.isKDominant_shift`: shifting a `K`-dominant weight on
  the positive block makes both the shifted weight and the shift globally dominant for `o`.
* `TauCeti.DiscreteSeries.principalMinorProd_ite_ne_zero`,
  `TauCeti.DiscreteSeries.isHolOfWeight_holMinorsPi`: the denominator of `holMinorsPi` does not
  vanish on `U(ε)^Φ`, and `holMinorsPi ε u` is holomorphic of weight `u` for a positive-first
  ordering `o` and weights `u` that are `K`-dominant for `o`.
* `TauCeti.DiscreteSeries.holMinors_mul_mul_of_blockTriangular`,
  `TauCeti.DiscreteSeries.analyticAt_holMinors_of_ne_zero`,
  `TauCeti.DiscreteSeries.analyticAt_holMinors`: `holMinors ε w (b' * y * b)` is
  `diagChar w b' * diagChar w b * holMinors ε w y` for `b'` lower and `b` upper triangular for a
  positive-first ordering `o` and `w` `K`-dominant for `o`, and `holMinors ε w` is analytic in the
  entries at every invertible matrix where its denominator is nonzero, in particular at every point
  of `U(ε)`.
* `TauCeti.DiscreteSeries.holMinors_ite_sign`: for the weight `a` on the positive block and
  `b` off it, `holMinors` at `h ∈ U(ε)` is `det h ^ b / det h₊₊ ^ (b - a)`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111
  (1980), 253–311.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0): the definitions of this file follow `New.IsPosFirstOrder`, `New.HasHolGap`,
  `New.IsHolOfWeight`, `New.holMinors` and `New.holMinorsPi` in
  `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`, the closure lemmas `IsHolOfWeight.sum` and
  `IsHolOfWeight.mul` follow `src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean`,
  `isHolOfWeight_principalMinorProd`, `IsHolOfWeight.continuous`,
  `IsHolOfWeight.apply_mul_diagTorus`, and the generalization
  `IsHolOfWeight.continuousOn_blockDiagonalSubalgebra` follow `isHolOfWeight_weightMinors`,
  `New.IsHolOfWeight.continuous`, and `New.IsHolOfWeight.apply_mul_diagTorus` in
  `src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`, and
  the minor-quotient, shift and holomorphy lemmas follow `holMinorsPi_one`,
  `holMinorsPi_eq_div`, `holMinorsPi_diagTorus_mul`, `IsPosFirstOrder.isKDominant_shift` and
  `isHolOfWeight_holMinorsPi` in `src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean`, and
  `holMinors_mul_mul_of_blockTriangular` and `analyticAt_holMinors` follow
  `New.holMinors_oppBorel_mul_mul_borel` and `New.analyticAt_holMinors` in the same file of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (descended
  from grh-lean), with
  `New.weightMinors` replaced by `Matrix.principalMinorProd` and `New.USign ε` by
  `TauCeti.Fock.unitaryGroup ε`; the source's `New.IsBorelMatrix` corresponds to the existing
  `TauCeti.blockTriangularGroup` rather than a port here.
* `TauCeti.DiscreteSeries.holMinors_ite_sign` is adapted from `New.holMinors_ite_sign` in
  `src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean), with the
  principal minor on the positive block written as the determinant of `toSquareBlock ε 1`.
-/

public section

namespace TauCeti.DiscreteSeries

variable {n Φ : Type*} [Fintype n] [DecidableEq n] [Fintype Φ]

omit [Fintype n] [DecidableEq n] [Fintype Φ] in
/-- The ordering `o : n → ℤ` is **positive-first** for the sign vector `ε : n → ℤˣ` if it is
injective and puts every index of sign `+1` before every index of sign `-1`. -/
def IsPosFirstOrder (ε : n → ℤˣ) (o : n → ℤ) : Prop :=
  Function.Injective o ∧ ∀ i j : n, ε i = 1 → ε j = -1 → o i < o j

omit [Fintype n] [DecidableEq n] [Fintype Φ] in
/-- Characterization of `TauCeti.DiscreteSeries.IsPosFirstOrder` as injectivity of the order
plus the positive-before-negative condition. -/
theorem isPosFirstOrder_iff {ε : n → ℤˣ} {o : n → ℤ} :
    IsPosFirstOrder ε o ↔
      Function.Injective o ∧ ∀ i j : n, ε i = 1 → ε j = -1 → o i < o j := Iff.rfl

omit [Fintype n] [DecidableEq n] [Fintype Φ] in
/-- Every injective map `l : n → α` from a finite type into a linear order admits a positive-first
ordering `o : n → ℤ` for `ε` that strictly reverses `l` within each sign block. -/
theorem exists_isPosFirstOrder_of_injective {α : Type*} [Finite n] [LinearOrder α]
    {ε : n → ℤˣ} {l : n → α} (hl : Function.Injective l) :
    ∃ o : n → ℤ, IsPosFirstOrder ε o ∧ ∀ a b : n, ε a = ε b → (o a < o b ↔ l b < l a) := by
  let f : n → ℕ ×ₗ αᵒᵈ := fun i ↦ toLex (if ε i = 1 then 0 else 1, OrderDual.toDual (l i))
  obtain ⟨g, hg_inj, hg_lt⟩ := TauCeti.exists_injective_nat_lt_of_apply_lt f
  refine ⟨fun i ↦ (g i : ℤ), isPosFirstOrder_iff.mpr ⟨Nat.cast_injective.comp hg_inj, ?_⟩, ?_⟩
  · intro a b ha hb
    have hlt : f a < f b := Prod.Lex.toLex_lt_toLex.mpr <| Or.inl (by simp [ha, hb])
    exact Int.ofNat_lt.mpr (hg_lt a b hlt)
  · intro a b hε
    have hback : ∀ x y : n, ε x = ε y → l y < l x → (g x : ℤ) < (g y : ℤ) := fun x y hxy hlt ↦
      Int.ofNat_lt.mpr <| hg_lt x y <|
        Prod.Lex.toLex_lt_toLex.mpr <| Or.inr ⟨by simp [hxy], hlt⟩
    refine ⟨fun hlt ↦ ?_, hback a b hε⟩
    rcases lt_trichotomy (l b) (l a) with h | heq | h
    · exact h
    · exact absurd (congrArg g (hl heq)) (Int.ofNat_lt.mp hlt).ne'
    · exact absurd hlt (hback b a hε.symm h).asymm

/-- A mixed-sign witness: on `Fin 2` with signs `![1, -1]`, the order `![0, 1]` is
positive-first. -/
example : IsPosFirstOrder (n := Fin 2) ![1, -1] ![0, 1] := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all

omit [Fintype n] [DecidableEq n] [Fintype Φ] in
/-- The **holomorphic gap condition** on a sign vector `ε : n → ℤˣ`, a weight `w : n → ℤ` and
a natural number `γ`: `w i + γ ≤ w j` whenever `ε i = +1` and `ε j = -1`. -/
def HasHolGap (ε : n → ℤˣ) (w : n → ℤ) (γ : ℕ) : Prop :=
  ∀ i j : n, ε i = 1 → ε j = -1 → w i + (γ : ℤ) ≤ w j

omit [Fintype n] [DecidableEq n] [Fintype Φ] in
/-- Characterization of `TauCeti.DiscreteSeries.HasHolGap` as the jump condition across the
sign blocks. -/
theorem hasHolGap_iff {ε : n → ℤˣ} {w : n → ℤ} {γ : ℕ} :
    HasHolGap ε w γ ↔ ∀ i j : n, ε i = 1 → ε j = -1 → w i + (γ : ℤ) ≤ w j := Iff.rfl

/-- A mixed-sign witness: on `Fin 2` with signs `![1, -1]`, the weight `![0, 2]` has
holomorphic gap `2`. -/
example : HasHolGap (n := Fin 2) ![1, -1] ![0, 2] 2 := by
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp_all

/-- A function `F` on `U(ε)^Φ` is **holomorphic of weight `u`** (for the ordering `o`) if
some function `F'` of tuples of matrices is analytic at every product `h * b`, with
`F' (h * b) = (∏ τ, Matrix.diagChar (u τ) (b τ)) * F h`. Here `h` ranges over all of `U(ε)^Φ` and
`b` over all tuples of elements of the block triangular group
`TauCeti.blockTriangularGroup ℂ o`, and the identity and analyticity are required for
every such pair `(h, b)` satisfying the side condition that both `h τ` and `b τ` lie in
the block diagonal algebra of the second sign vector `ε'`. The analyticity is stated on
the function space `Φ → n → n → ℂ` with its global Pi norm: `F'` composed with the
entrywise identification `Matrix.of` is analytic at the point `h * b` read as a tuple of
entries, so the notion does not depend on a scoped norm on matrices. For the default
`ε' = 1` the side condition is vacuous, since `TauCeti.Fock.blockDiagonalSubalgebra 1 = ⊤`
(`TauCeti.Fock.blockDiagonalSubalgebra_one`). -/
def IsHolOfWeight (ε : n → ℤˣ) (o : n → ℤ) (u : Φ → n → ℤ)
    (F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ) (ε' : n → ℤˣ := 1) : Prop :=
  ∃ F' : (Φ → Matrix n n ℂ) → ℂ,
    ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → TauCeti.blockTriangularGroup ℂ o),
      (∀ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
        ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') →
      let z : Φ → Matrix n n ℂ := fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) *
        ((b τ : GL n ℂ) : Matrix n n ℂ)
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (fun τ i j ↦ z τ i j) ∧
        F' z = (∏ τ : Φ, Matrix.diagChar (u τ) (((b τ : GL n ℂ) : Matrix n n ℂ))) * F h

/-- Characterization of `TauCeti.DiscreteSeries.IsHolOfWeight` by its existential witness
and the analyticity and transformation conditions on that witness. -/
theorem isHolOfWeight_iff {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} {ε' : n → ℤˣ} :
    IsHolOfWeight ε o u F ε' ↔
      ∃ F' : (Φ → Matrix n n ℂ) → ℂ,
        ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → TauCeti.blockTriangularGroup ℂ o),
          (∀ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
            ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') →
          let z : Φ → Matrix n n ℂ := fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) *
            ((b τ : GL n ℂ) : Matrix n n ℂ)
          AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (fun τ i j ↦ z τ i j) ∧
            F' z = (∏ τ : Φ, Matrix.diagChar (u τ) (((b τ : GL n ℂ) : Matrix n n ℂ))) * F h :=
  Iff.rfl

/-- Characterization of `TauCeti.DiscreteSeries.IsHolOfWeight` at the default `ε' = 1`, dropping
the vacuous `blockDiagonalSubalgebra 1` side condition. -/
theorem isHolOfWeight_one_iff {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} :
    IsHolOfWeight ε o u F ↔
      ∃ F' : (Φ → Matrix n n ℂ) → ℂ,
        ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → TauCeti.blockTriangularGroup ℂ o),
          let z : Φ → Matrix n n ℂ := fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) *
            ((b τ : GL n ℂ) : Matrix n n ℂ)
          AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (fun τ i j ↦ z τ i j) ∧
            F' z = (∏ τ : Φ, Matrix.diagChar (u τ) (((b τ : GL n ℂ) : Matrix n n ℂ))) * F h := by
  simp [isHolOfWeight_iff]

/-- The zero function is holomorphic of every weight, with extension `F' = 0`, for every
second sign vector `ε'`. -/
@[simp]
theorem isHolOfWeight_zero (ε : n → ℤˣ) (o : n → ℤ) (u : Φ → n → ℤ) {ε' : n → ℤˣ} :
    IsHolOfWeight ε o u (0 : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ) ε' := by
  refine ⟨0, fun h b _ ↦ ⟨?_, ?_⟩⟩
  · exact analyticAt_const
  · simp

/-- The constant function `1` is holomorphic of weight `0`, with constant extension
`F' = 1`: the transformation factor is `Matrix.diagChar 0 b = 1`. This holds for every
second sign vector `ε'`. -/
@[simp]
theorem isHolOfWeight_const_one (ε : n → ℤˣ) (o : n → ℤ) {ε' : n → ℤˣ} :
    IsHolOfWeight ε o (0 : Φ → n → ℤ) (fun _ ↦ (1 : ℂ)) ε' := by
  refine ⟨fun _ ↦ 1, fun h b _ ↦ ⟨?_, ?_⟩⟩
  · exact analyticAt_const
  · simp

/- A non-degenerate witness: on the one-element index type, with `ε = 1`, the single
diagonal entry of `h`, raised to the power `k`, is holomorphic of the constant weight
`fun _ _ ↦ (k : ℤ)`. The extension is the same entry power on tuples of matrices, and the
transformation factor is genuinely exercised: `Matrix.diagChar (fun _ ↦ (k : ℤ)) b =
(b 0 0) ^ k`, which is not `1` for general `b` in the block triangular group. -/
example (k : ℕ) :
    IsHolOfWeight (n := Fin 1) (Φ := Fin 1) (1 : Fin 1 → ℤˣ) (0 : Fin 1 → ℤ)
      (fun _ _ ↦ (k : ℤ))
      (fun h ↦ (((h 0 : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ k) := by
  refine ⟨fun z ↦ (z 0 0 0) ^ k, fun h b _ ↦ ⟨?_, ?_⟩⟩
  · let e : (Fin 1 → Fin 1 → Fin 1 → ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).comp
        ((ContinuousLinearMap.proj (0 : Fin 1) :
            (Fin 1 → Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)).comp
          (ContinuousLinearMap.proj (0 : Fin 1) :
            (Fin 1 → Fin 1 → Fin 1 → ℂ) →L[ℂ] (Fin 1 → Fin 1 → ℂ)))
    -- The composed projection `e` unfolds definitionally through the `ContinuousLinearMap`
    -- composition and projection evaluations to the entry map `w ↦ w 0 0 0`: `he` states
    -- that unfolding (it is proved by `rfl`), and `hfun` rewrites the goal's composed
    -- entry power into the `e`-power with it (through the entrywise identification
    -- `Matrix.of`, which is definitional), so the closing `exact` does not rely on the
    -- unfolding silently.
    have he : ∀ w, e w = w 0 0 0 := fun _ ↦ rfl
    have hfun : ((fun z ↦ (z 0 0 0) ^ k) ∘ fun w τ ↦ Matrix.of (w τ)) =
        (fun w ↦ (e w) ^ k) :=
      funext fun w ↦ congrArg (· ^ k) (he w).symm
    rw [hfun]
    exact (e.analyticAt _).pow k
  · simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagChar_def, Fin.prod_univ_one,
      zpow_natCast, mul_pow]
    exact mul_comm _ _

/-- For a sign vector `ε`, a weight `w` and a matrix `b`, the quotient
`m_{w + c}(b) / m_c(b)` of products of principal minors `m = Matrix.principalMinorProd`,
where `c i = 2 * ∑ j, |w j|` if `ε i = 1` and `c i = 0` otherwise. -/
noncomputable def holMinors (ε : n → ℤˣ) (w : n → ℤ) (b : Matrix n n ℂ) : ℂ :=
  let c : n → ℤ := fun i ↦ if ε i = 1 then 2 * ∑ j : n, |w j| else 0
  b.principalMinorProd (fun i ↦ w i + c i) / b.principalMinorProd c

/-- Definitional unfolding of `TauCeti.DiscreteSeries.holMinors`: the quotient of the
products of principal minors of weights `w + c` and `c`, where
`c i = 2 * ∑ j, |w j|` on the positive sign block and `c i = 0` off it. -/
theorem holMinors_def (ε : n → ℤˣ) (w : n → ℤ) (b : Matrix n n ℂ) :
    holMinors ε w b =
      b.principalMinorProd
          (fun i ↦ w i + (if ε i = 1 then 2 * ∑ j : n, |w j| else 0)) /
        b.principalMinorProd (fun i ↦ if ε i = 1 then 2 * ∑ j : n, |w j| else 0) :=
  (rfl)

/-- For weights `u τ` and a tuple `h` in `U(ε)^Φ`, the product over `τ` of the minor
quotients `TauCeti.DiscreteSeries.holMinors ε (u τ)` evaluated at the matrices `h τ`. -/
noncomputable def holMinorsPi (ε : n → ℤˣ) (u : Φ → n → ℤ)
    (h : Φ → TauCeti.Fock.unitaryGroup ε) : ℂ :=
  ∏ τ : Φ, holMinors ε (u τ) ((h τ : GL n ℂ) : Matrix n n ℂ)

/-- Definitional unfolding of `TauCeti.DiscreteSeries.holMinorsPi`. -/
theorem holMinorsPi_def (ε : n → ℤˣ) (u : Φ → n → ℤ)
    (h : Φ → TauCeti.Fock.unitaryGroup ε) :
    holMinorsPi ε u h = ∏ τ : Φ, holMinors ε (u τ) ((h τ : GL n ℂ) : Matrix n n ℂ) :=
  (rfl)

/-- The sum of two functions holomorphic of weight `u` is holomorphic of weight `u`, for any
block-diagonal restriction `ε'`. -/
theorem IsHolOfWeight.add {ε ε' : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F G : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ}
    (hF : IsHolOfWeight ε o u F ε') (hG : IsHolOfWeight ε o u G ε') :
    IsHolOfWeight ε o u (F + G) ε' := by
  obtain ⟨F', hF'⟩ := hF
  obtain ⟨G', hG'⟩ := hG
  refine ⟨F' + G', fun h b hmem ↦ ⟨(hF' h b hmem).1.add (hG' h b hmem).1, ?_⟩⟩
  simp only [Pi.add_apply, (hF' h b hmem).2, (hG' h b hmem).2, mul_add]

/-- A finite complex linear combination of functions holomorphic of weight `u` is holomorphic of
weight `u`, for any block-diagonal restriction `ε'`. -/
theorem IsHolOfWeight.sum {ι : Type*} {T : Finset ι} {ε ε' : n → ℤˣ} {o : n → ℤ}
    {u : Φ → n → ℤ} {f : ι → (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (c : ι → ℂ)
    (hf : ∀ i ∈ T, IsHolOfWeight ε o u (f i) ε') :
    IsHolOfWeight ε o u (fun g ↦ ∑ i ∈ T, c i * f i g) ε' := by
  choose f' hf' using fun i : T ↦ hf i.val i.property
  refine ⟨fun z ↦ ∑ i ∈ T.attach, c i.val * f' i z, fun g b hmem ↦ ⟨?_, ?_⟩⟩
  · exact Finset.analyticAt_fun_sum T.attach fun i _ ↦ analyticAt_const.mul (hf' i g b hmem).1
  · rw [Finset.mul_sum, ← Finset.sum_attach T]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hf' i g b hmem).2]
    ring

/-- For an injective order `o`, the product of functions holomorphic of weights `u` and `v` is
holomorphic of weight `u + v`, for any block-diagonal restriction `ε'`. -/
theorem IsHolOfWeight.mul {ε ε' : n → ℤˣ} {o : n → ℤ} {u v : Φ → n → ℤ}
    {F G : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (ho : Function.Injective o)
    (hF : IsHolOfWeight ε o u F ε') (hG : IsHolOfWeight ε o v G ε') :
    IsHolOfWeight ε o (u + v) (F * G) ε' := by
  obtain ⟨F', hF'⟩ := hF
  obtain ⟨G', hG'⟩ := hG
  refine ⟨F' * G', fun h b hmem ↦ ?_⟩
  obtain ⟨hF_an, hF_eq⟩ := hF' h b hmem
  obtain ⟨hG_an, hG_eq⟩ := hG' h b hmem
  refine ⟨hF_an.mul hG_an, ?_⟩
  have h_char (τ : Φ) :
      Matrix.diagChar ((u + v) τ) ((b τ : GL n ℂ) : Matrix n n ℂ) =
        Matrix.diagChar (u τ) ((b τ : GL n ℂ) : Matrix n n ℂ) *
          Matrix.diagChar (v τ) ((b τ : GL n ℂ) : Matrix n n ℂ) :=
    Matrix.diagChar_add
      (TauCeti.apply_self_ne_zero_of_mem_blockTriangularGroup (R := ℂ) (b τ).property ho)
  simp only [Pi.mul_apply, hF_eq, hG_eq, h_char, Finset.prod_mul_distrib]
  ring

/-- **Products of minors are holomorphic.** For an injective order `o`, weights `u τ` that are
`K`-dominant for `ε'` and an invertible matrix `y`, the function
`h ↦ ∏ τ, (y * h τ).principalMinorProd (u τ)` is holomorphic of weight `u`, in the variant
with `ε'`. -/
theorem isHolOfWeight_principalMinorProd {ε ε' : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    (ho : Function.Injective o) (hu : ∀ τ, TauCeti.IsKDominant ε' o (u τ))
    {y : Matrix n n ℂ} (hy : IsUnit y) :
    IsHolOfWeight ε o u
      (fun h ↦ ∏ τ, (y * ((h τ : GL n ℂ) : Matrix n n ℂ)).principalMinorProd (u τ)) ε' := by
  -- The extension is the same formula on tuples of matrices; it transforms by
  -- `TauCeti.IsKDominant.principalMinorProd_mul_right`.
  refine ⟨fun z ↦ ∏ τ, (y * z τ).principalMinorProd (u τ), fun h b hmem ↦ ⟨?_, ?_⟩⟩
  · refine Finset.analyticAt_fun_prod _ fun τ _ ↦
      Matrix.analyticAt_principalMinorProd (fun a c ↦ ?_) ?_ (u τ)
    · simp only [Matrix.mul_apply, Matrix.of_apply]
      refine Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul ?_
      exact ContinuousLinearMap.analyticAt (((ContinuousLinearMap.proj c).comp
        (ContinuousLinearMap.proj k)).comp
          (ContinuousLinearMap.proj τ : (Φ → n → n → ℂ) →L[ℂ] (n → n → ℂ))) _
    · exact ((Matrix.isUnit_iff_isUnit_det _).1
        (hy.mul ((h τ : GL n ℂ).isUnit.mul (b τ : GL n ℂ).isUnit))).ne_zero
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have hb := (b τ).property
    rw [← Matrix.mul_assoc, (hu τ).principalMinorProd_mul_right ho
      (TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 (hmem τ).2)
      (TauCeti.mem_blockTriangularGroup_iff.1 hb)
      (TauCeti.apply_self_ne_zero_of_mem_blockTriangularGroup (R := ℂ) hb ho), mul_comm]

/-- The minor quotient `holMinors ε w` evaluates to `1` at the identity matrix. -/
@[simp]
theorem holMinors_one (ε : n → ℤˣ) (w : n → ℤ) : holMinors ε w 1 = 1 := by
  simp [holMinors_def]

/-- The product of minor quotients `holMinorsPi ε u` evaluates to `1` at `1`. -/
@[simp]
theorem holMinorsPi_one (ε : n → ℤˣ) (u : Φ → n → ℤ) : holMinorsPi ε u 1 = 1 := by
  simp [holMinorsPi_def]

/-- `holMinorsPi ε u h` is the quotient of the products of `principalMinorProd` at weights
`u τ + c τ` and `c τ`, where `c τ` is `2 * ∑ j, |u τ j|` on the positive sign block. -/
theorem holMinorsPi_eq_div (ε : n → ℤˣ) (u : Φ → n → ℤ) (h : Φ → TauCeti.Fock.unitaryGroup ε) :
    let c (τ : Φ) (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
    holMinorsPi ε u h =
      (∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (u τ + c τ)) /
        ∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (c τ) := by
  simp [holMinorsPi_def, holMinors_def, Pi.add_def, Finset.prod_div_distrib]

/-- For the weight equal to `a` on the indices of sign `1` and to `b` elsewhere, the quotient of
minors `holMinors` at `h ∈ U(ε)` is `det h ^ b` divided by the `(b - a)`-th power of the
determinant of the block of `h` of sign `1`. -/
theorem holMinors_ite_sign (ε : n → ℤˣ) (a b : ℤ) (h : Fock.unitaryGroup ε) :
    holMinors ε (fun i ↦ if ε i = 1 then a else b) ((h : GL n ℂ) : Matrix n n ℂ) =
      ((h : GL n ℂ) : Matrix n n ℂ).det ^ b /
        (((h : GL n ℂ) : Matrix n n ℂ).toSquareBlock ε 1).det ^ (b - a) := by
  rw [holMinors_def]
  set c : ℤ := 2 * ∑ j : n, |if ε j = 1 then a else b|
  have hg := Matrix.GeneralLinearGroup.det_ne_zero (h : GL n ℂ)
  have hP := Fock.det_toSquareBlock_ne_zero h 1
  have hc : 0 ≤ c := by positivity
  have h_top (i j : n) (hi : ε i = 1) (hj : ¬ε j = 1) : b ≤ a + c := by
    have h := (le_abs_self _).trans <| Finset.abs_sub_le_sum_abs
      (fun k ↦ if ε k = 1 then a else b) (Finset.mem_univ j) (Finset.mem_univ i)
    simp only [hi, hj, ↓reduceIte] at h
    lia
  have h_num : (fun i ↦ (if ε i = 1 then a else b) + if ε i = 1 then c else 0) =
      fun i ↦ if ε i = 1 then a + c else b := by
    funext i
    split_ifs <;> ring
  rw [h_num, Matrix.principalMinorProd_ite hg _ h_top,
    Matrix.principalMinorProd_ite hg (fun i : n ↦ ε i = 1) fun _ _ _ _ ↦ hc,
    ← Matrix.det_toSquareBlock_eq_principalMinor, zpow_zero, one_mul, sub_zero,
    show a + c - b = c - (b - a) by ring, zpow_sub₀ hP]
  field_simp

/-- Left multiplication by an invertible diagonal matrix `Matrix.diagonal d` multiplies
`holMinors ε w` by the diagonal character `∏ i, d i ^ w i`. -/
theorem holMinors_diagonal_mul (ε : n → ℤˣ) (w : n → ℤ) {d : n → ℂ} (hd : ∀ i, d i ≠ 0)
    (x : Matrix n n ℂ) :
    holMinors ε w (Matrix.diagonal d * x) = (∏ i : n, d i ^ w i) * holMinors ε w x := by
  have hmul (v : n → ℤ) :
      (Matrix.diagonal d * x).principalMinorProd v =
        (∏ i : n, d i ^ v i) * x.principalMinorProd v := by
    rw [(Matrix.blockTriangular_diagonal d).principalMinorProd_mul_left,
      Matrix.principalMinorProd_diagonal hd]
  have hne : ∏ i : n, d i ^ (if ε i = 1 then 2 * ∑ j : n, |w j| else 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (hd i)
  rw [holMinors_def, holMinors_def, hmul, hmul]
  -- Split the character of the shifted weight `w + c` as the characters of `w` and of `c`,
  -- then cancel the common nonzero factor `∏ i, d i ^ c i`.
  simp only [zpow_add₀ (hd _), Finset.prod_mul_distrib]
  rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hne]

/-- Left translation by an element `fun τ ↦ TauCeti.Fock.diagTorus ε (t τ)` of the torus of
`U(ε)^Φ` multiplies `holMinorsPi ε u` by the character `∏ τ, ∏ i, (t τ i : ℂ) ^ u τ i`. -/
theorem holMinorsPi_diagTorus_mul (ε : n → ℤˣ) (u : Φ → n → ℤ) (t : Φ → n → Circle)
    (h : Φ → TauCeti.Fock.unitaryGroup ε) :
    holMinorsPi ε u ((fun τ ↦ TauCeti.Fock.diagTorus ε (t τ)) * h) =
      (∏ τ : Φ, ∏ i : n, (t τ i : ℂ) ^ u τ i) * holMinorsPi ε u h := by
  simp only [holMinorsPi_def, Pi.mul_apply, Subgroup.coe_mul, Units.val_mul,
    TauCeti.Fock.val_diagTorus, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun τ _ ↦
    holMinors_diagonal_mul ε (u τ) (fun i ↦ Circle.coe_ne_zero (t τ i)) _

omit [DecidableEq n] [Fintype Φ] in
/-- For a positive-first ordering `o` and a `K`-dominant weight `w`, shifting `w` by
`2 * ∑ j, |w j|` on the positive sign block makes both the shifted weight and the shift itself
globally dominant (`IsKDominant 1 o`). -/
theorem IsPosFirstOrder.isKDominant_shift {ε : n → ℤˣ} {o : n → ℤ} (ho : IsPosFirstOrder ε o)
    {w : n → ℤ} (hw : TauCeti.IsKDominant ε o w) :
    (TauCeti.IsKDominant (1 : n → ℤˣ) o fun i : n ↦
        w i + if ε i = 1 then 2 * ∑ j : n, |w j| else 0) ∧
      TauCeti.IsKDominant (1 : n → ℤˣ) o fun i : n ↦
        if ε i = 1 then 2 * ∑ j : n, |w j| else 0 := by
  have h_signs {i j : n} (hij : o i < o j) : ε i = ε j ∨ ε i = 1 ∧ ε j = -1 := by
    rcases Int.units_eq_one_or (ε i) with hi | hi <;> rcases Int.units_eq_one_or (ε j) with hj | hj
    · exact Or.inl (hi.trans hj.symm)
    · exact Or.inr ⟨hi, hj⟩
    · exact absurd (ho.2 j i hj hi) hij.not_gt
    · exact Or.inl (hi.trans hj.symm)
  rw [TauCeti.isKDominant_iff, TauCeti.isKDominant_iff]
  refine ⟨fun i j _ hij ↦ ?_, fun i j _ hij ↦ ?_⟩ <;> rcases h_signs hij with h_same | ⟨hi, hj⟩
  · simpa [h_same] using (TauCeti.isKDominant_iff.1 hw) i j h_same hij
  · have h := (le_abs_self _).trans <|
      Finset.abs_sub_le_sum_abs w (Finset.mem_univ j) (Finset.mem_univ i)
    have h_nonneg : 0 ≤ ∑ k : n, |w k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg (w k)
    have h_le : w j ≤ w i + 2 * ∑ k : n, |w k| := by linarith
    simpa [hi, hj] using h_le
  · simp [h_same]
  · simpa [hi, hj] using Finset.sum_nonneg fun k _ ↦ abs_nonneg (w k)

omit [Fintype Φ] in
/-- For `h ∈ U(ε)` and `k ≥ 0`, the product of principal minors of `h` of weight `k` on the
positive sign block and `0` off it is nonzero. This is the denominator of `holMinorsPi`. -/
theorem principalMinorProd_ite_ne_zero (ε : n → ℤˣ) (h : TauCeti.Fock.unitaryGroup ε) {k : ℤ}
    (hk : 0 ≤ k) :
    ((h : GL n ℂ) : Matrix n n ℂ).principalMinorProd (fun i ↦ if ε i = 1 then k else 0) ≠ 0 := by
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero (h : GL n ℂ)
  rw [Matrix.principalMinorProd_ite hdet (fun i ↦ ε i = 1) fun _ _ _ _ ↦ hk,
    ← Matrix.det_toSquareBlock_eq_principalMinor]
  exact mul_ne_zero (zpow_ne_zero _ hdet) (zpow_ne_zero _ (Fock.det_toSquareBlock_ne_zero h 1))

omit [Fintype Φ] in
open _root_.Matrix in
/-- Let the order `o` put the signs `1` first and let `w` decrease weakly along `o` within each
block. For `b'` lower and `b` upper triangular for `o`, with nonzero diagonals, the model function
`holMinors ε w` at `b' * y * b` is its value at `y` times `∏ i, b' i i ^ w i` and
`∏ i, b i i ^ w i`. -/
theorem holMinors_mul_mul_of_blockTriangular {ε : n → ℤˣ} {o : n → ℤ} (ho : IsPosFirstOrder ε o)
    {w : n → ℤ} (hw : IsKDominant ε o w) {b' b : Matrix n n ℂ} (hb' : b'.BlockTriangular (-o))
    (hb'_diag : ∀ i, b' i i ≠ 0) (hb : b.BlockTriangular o) (hb_diag : ∀ i, b i i ≠ 0)
    (y : Matrix n n ℂ) :
    holMinors ε w (b' * y * b) = diagChar w b' * diagChar w b * holMinors ε w y := by
  obtain ⟨h_num, h_den⟩ := ho.isKDominant_shift hw
  have ho_inj := (isPosFirstOrder_iff.1 ho).1
  have hb'_dual : b'.BlockTriangular (OrderDual.toDual ∘ o) := fun _ _ h ↦
    hb' (neg_lt_neg (OrderDual.toDual_lt_toDual.1 h))
  -- For a weight `v` decreasing along `o`, `m_v (b' * y * b) = χ_v(b') m_v(y) χ_v(b)`.
  have key {v : n → ℤ} (hv : IsKDominant (1 : n → ℤˣ) o v) :
      (b' * y * b).principalMinorProd v =
        diagChar v b' * y.principalMinorProd v * diagChar v b := by
    rw [hv.principalMinorProd_mul_right ho_inj (fun _ _ h ↦ absurd rfl h) hb hb_diag,
      hv.principalMinorProd_mul_left ho_inj (fun _ _ h ↦ absurd rfl h) hb'_dual hb'_diag]
  set c : n → ℤ := fun i ↦ if ε i = 1 then 2 * ∑ j : n, |w j| else 0
  have h_add {d : Matrix n n ℂ} (hd : ∀ i, d i i ≠ 0) :
      diagChar (fun i ↦ w i + c i) d = diagChar w d * diagChar c d :=
    diagChar_add (w := w) (w' := c) hd
  have h_ne {d : Matrix n n ℂ} (hd : ∀ i, d i i ≠ 0) : diagChar c d ≠ 0 := by
    rw [diagChar_def]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (hd i)
  simp only [holMinors_def]
  rw [key h_num, key h_den, h_add hb'_diag, h_add hb_diag, mul_div_mul_comm,
    mul_div_mul_comm (diagChar w b' * diagChar c b'), mul_div_cancel_right₀ _ (h_ne hb'_diag),
    mul_div_cancel_right₀ _ (h_ne hb_diag)]
  ring

omit [Fintype Φ] in
/-- The model function `holMinors ε w`, as a function of the entries, is analytic at each
invertible matrix `M` at which its denominator does not vanish. -/
theorem analyticAt_holMinors_of_ne_zero {ε : n → ℤˣ} {w : n → ℤ} {M : Matrix n n ℂ}
    (hM : M.det ≠ 0)
    (h_den : M.principalMinorProd (fun i ↦ if ε i = 1 then 2 * ∑ j : n, |w j| else 0) ≠ 0) :
    AnalyticAt ℂ (fun N : n → n → ℂ ↦ holMinors ε w (Matrix.of N)) (fun i j ↦ M i j) := by
  have h_entry (a c : n) : AnalyticAt ℂ (fun N : n → n → ℂ ↦ Matrix.of N a c)
      (fun i j ↦ M i j) :=
    ContinuousLinearMap.analyticAt ((ContinuousLinearMap.proj c).comp
      (ContinuousLinearMap.proj a : (n → n → ℂ) →L[ℂ] (n → ℂ))) _
  simp only [holMinors_def]
  exact (Matrix.analyticAt_principalMinorProd h_entry hM _).div
    (Matrix.analyticAt_principalMinorProd h_entry hM _) h_den

omit [Fintype Φ] in
/-- The model function `holMinors ε w`, as a function of the entries, is analytic at each point of
`U(ε)`, for every weight `w`: its denominator is a power of the principal minor on the signs `1`,
nonzero on the group. -/
theorem analyticAt_holMinors {ε : n → ℤˣ} (w : n → ℤ) (g : TauCeti.Fock.unitaryGroup ε) :
    AnalyticAt ℂ (fun M : n → n → ℂ ↦ holMinors ε w (Matrix.of M))
      (fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j) :=
  analyticAt_holMinors_of_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero (g : GL n ℂ))
    (principalMinorProd_ite_ne_zero ε g (by positivity))

/-- **The model function is holomorphic.** For a positive-first ordering `o` and weights `u τ`
that are `K`-dominant for `o`, the product of minor quotients `holMinorsPi ε u` is holomorphic
of weight `u`. -/
theorem isHolOfWeight_holMinorsPi {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    (ho : IsPosFirstOrder ε o) (hu : ∀ τ, TauCeti.IsKDominant ε o (u τ)) :
    IsHolOfWeight ε o u (holMinorsPi ε u) := by
  -- The extension is the product of the quotients `holMinors ε (u τ)` on matrices.
  refine ⟨fun z ↦ ∏ τ, holMinors ε (u τ) (z τ), fun h b _ ↦ ?_⟩
  have hb_tri (τ : Φ) := TauCeti.mem_blockTriangularGroup_iff.1 (b τ).property
  have hb_diag (τ : Φ) : ∀ i, ((b τ : GL n ℂ) : Matrix n n ℂ) i i ≠ 0 :=
    TauCeti.apply_self_ne_zero_of_mem_blockTriangularGroup (R := ℂ) (b τ).property ho.1
  refine ⟨Finset.analyticAt_fun_prod _ fun τ _ ↦ ?_, ?_⟩
  · refine (analyticAt_holMinors_of_ne_zero (ε := ε) (w := u τ) (M := ((h τ : GL n ℂ) :
      Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) ?_ ?_).comp_of_eq
      ((ContinuousLinearMap.proj τ : (Φ → n → n → ℂ) →L[ℂ] (n → n → ℂ)).analyticAt _) rfl
    · rw [Matrix.det_mul]
      exact mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero _)
        (Matrix.GeneralLinearGroup.det_ne_zero _)
    · rw [(ho.isKDominant_shift (hu τ)).2.principalMinorProd_mul_right ho.1
        (fun _ _ h ↦ absurd rfl h) (hb_tri τ) (hb_diag τ), Matrix.diagChar_def]
      exact mul_ne_zero (principalMinorProd_ite_ne_zero ε (h τ) (by positivity))
        (Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (hb_diag τ i))
  · rw [holMinorsPi_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    simpa [Matrix.diagChar_one] using holMinors_mul_mul_of_blockTriangular ho (hu τ)
      (b' := 1) Matrix.blockTriangular_one (by simp) (hb_tri τ) (hb_diag τ)
      ((h τ : GL n ℂ) : Matrix n n ℂ)

/-- Evaluating an extension witness `F'` of `IsHolOfWeight ε o u F ε'` at the identity triangular
factor `b = 1` gives analyticity at `h` and `F' h = F h`. -/
private theorem IsHolOfWeight.analyticAt_and_eq_of_mem_blockDiagonalSubalgebra {ε ε' : n → ℤˣ}
    {o : n → ℤ} {u : Φ → n → ℤ} {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ}
    {F' : (Φ → Matrix n n ℂ) → ℂ}
    (hF' : ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → TauCeti.blockTriangularGroup ℂ o),
      (∀ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
        ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') →
      let z : Φ → Matrix n n ℂ := fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) *
        ((b τ : GL n ℂ) : Matrix n n ℂ)
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (fun τ i j ↦ z τ i j) ∧
        F' z = (∏ τ : Φ, Matrix.diagChar (u τ) (((b τ : GL n ℂ) : Matrix n n ℂ))) * F h)
    {h : Φ → TauCeti.Fock.unitaryGroup ε}
    (hh : ∀ τ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') :
    AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ))
        (fun τ i j ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) i j) ∧
      F' (fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ)) = F h := by
  simpa [Matrix.diagChar_one] using hF' h 1 fun τ ↦ ⟨hh τ, one_mem _⟩

/-- A function holomorphic of weight `u` (with block-diagonal restriction `ε'`) is continuous on the
subset of `U(ε)^Φ` whose components lie in `TauCeti.Fock.blockDiagonalSubalgebra ε'`. -/
theorem IsHolOfWeight.continuousOn_blockDiagonalSubalgebra {ε ε' : n → ℤˣ} {o : n → ℤ}
    {u : Φ → n → ℤ} {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (hF : IsHolOfWeight ε o u F ε') :
    ContinuousOn F {h | ∀ τ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈
      TauCeti.Fock.blockDiagonalSubalgebra ε'} := by
  obtain ⟨F', hF'⟩ := isHolOfWeight_iff.1 hF
  let φ : (Φ → TauCeti.Fock.unitaryGroup ε) → (Φ → n → n → ℂ) :=
    fun h τ i j ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) i j
  have hφ : Continuous φ :=
    continuous_pi fun τ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply_apply i j).comp
        ((Units.continuous_val : Continuous (Units.val : GL n ℂ → Matrix n n ℂ)).comp
          continuous_subtypeVal)).comp (continuous_apply τ)
  have h_eq (x : Φ → TauCeti.Fock.unitaryGroup ε)
      (hx : ∀ τ, ((x τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') :
      (F' ∘ fun w τ ↦ Matrix.of (w τ)) (φ x) = F x := by
    have hof : (fun τ ↦ Matrix.of (φ x τ)) = fun τ ↦ ((x τ : GL n ℂ) : Matrix n n ℂ) :=
      funext fun τ ↦ Matrix.of.apply_symm_apply _
    rw [Function.comp_apply, hof]
    exact (IsHolOfWeight.analyticAt_and_eq_of_mem_blockDiagonalSubalgebra hF' hx).2
  intro h hh
  have hcomp : ContinuousAt (fun x ↦ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (φ x)) h :=
    (IsHolOfWeight.analyticAt_and_eq_of_mem_blockDiagonalSubalgebra hF' hh).1.continuousAt.comp
      hφ.continuousAt
  exact hcomp.continuousWithinAt.congr (fun x hx ↦ (h_eq x hx).symm) (h_eq h hh).symm

/-- A function on `U(ε)^Φ` that is holomorphic of weight `u` (with `ε' = 1`) is continuous. -/
theorem IsHolOfWeight.continuous {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (hF : IsHolOfWeight ε o u F) : Continuous F := by
  have huniv : ({h : Φ → TauCeti.Fock.unitaryGroup ε |
      ∀ τ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra 1}) =
      Set.univ := by
    ext h
    simp
  rw [← continuousOn_univ, ← huniv]
  exact hF.continuousOn_blockDiagonalSubalgebra

/-- A function `F` holomorphic of weight `u` (with restriction `ε'`) transforms by the character
`∏ τ, ∏ i, (t τ i : ℂ) ^ u τ i` under right translation by `diagTorus ε (t τ)` at every
`ε'`-block-diagonal point `h`. -/
theorem IsHolOfWeight.apply_mul_diagTorus {ε ε' : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (hF : IsHolOfWeight ε o u F ε')
    {h : Φ → TauCeti.Fock.unitaryGroup ε}
    (hh : ∀ τ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε')
    (t : Φ → n → Circle) :
    F (h * fun τ ↦ TauCeti.Fock.diagTorus ε (t τ)) =
      (∏ τ : Φ, ∏ i : n, (t τ i : ℂ) ^ u τ i) * F h := by
  obtain ⟨F', hF'⟩ := isHolOfWeight_iff.1 hF
  let b (τ : Φ) : TauCeti.blockTriangularGroup ℂ o :=
    ⟨(TauCeti.Fock.diagTorus ε (t τ) : GL n ℂ),
      TauCeti.mem_blockTriangularGroup_iff.2 (by
        rw [TauCeti.Fock.val_diagTorus]
        exact Matrix.blockTriangular_diagonal _)⟩
  have hb_mem (τ : Φ) :
      ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    simp only [b, TauCeti.Fock.val_diagTorus]
    exact TauCeti.Fock.diagonal_mem_blockDiagonalSubalgebra ε' _
  have h1 := (hF' h b fun τ ↦ ⟨hh τ, hb_mem τ⟩).2
  have h2 := (IsHolOfWeight.analyticAt_and_eq_of_mem_blockDiagonalSubalgebra hF'
    (h := h * fun τ ↦ TauCeti.Fock.diagTorus ε (t τ)) fun τ ↦ by
      simpa [b] using mul_mem (hh τ) (hb_mem τ)).2
  have hz : (fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) =
      fun τ ↦ (((h * fun τ ↦ TauCeti.Fock.diagTorus ε (t τ)) τ : GL n ℂ) : Matrix n n ℂ) := by
    ext τ i j
    simp [b]
  have hchar (τ : Φ) :
      Matrix.diagChar (u τ) ((b τ : GL n ℂ) : Matrix n n ℂ) = ∏ i : n, (t τ i : ℂ) ^ u τ i := by
    simp [b, Matrix.diagChar_def]
  rw [hz] at h1
  simpa only [hchar] using h2.symm.trans h1

end TauCeti.DiscreteSeries
