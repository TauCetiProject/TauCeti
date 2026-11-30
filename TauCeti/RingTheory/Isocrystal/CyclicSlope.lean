/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.RingTheory.Isocrystal.StandardBlock

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Cyclic slope decompositions and simplicity of coprime blocks

This file develops cyclic slope decompositions `TauCeti.CyclicSlopeDecomposition` of an
isocrystal into coprime standard Frobenius blocks `D(s, r)`, proves that coprime standard
blocks have no proper nonzero Frobenius-stable subspaces over a discretely valued field with
`σ`-invariant valuation, and establishes uniqueness of the multiset of slopes.

## Main definitions

* `TauCeti.CyclicSlopeDecomposition Φ π`: a basis partitioned into coprime cyclic Frobenius
  blocks `D(s, r)`, where the last vector of each block maps to `π ^ s` times its first vector.
* `TauCeti.CyclicSlopeDecomposition.slopes`: the multiset of block slopes `s / r`, counting each
  block once.
* `TauCeti.CyclicSlopeDecomposition.isoclinicSubmodule`: the `L`-span of the blocks of slope `λ`.

## Main results

* `TauCeti.standardBlockFrobenius_eq_bot_or_eq_top`: if `σ` fixes `π` and preserves a discrete
  valuation `v` with `v π = exp (±1)`, and `s` and `r > 0` are coprime, then `D(s, r)` has no
  proper nonzero Frobenius-stable `L`-subspace.
* `TauCeti.linearIndependent_iterate_of_iterate_eq_smul`: a nonzero vector satisfying
  `Φ^[r] u = π ^ s • u` with `s` and `r > 0` coprime has `L`-linearly independent orbit
  `u, Φ u, ..., Φ^[r - 1] u`.
* `TauCeti.CyclicSlopeDecomposition.slopes_eq`: if `σ` fixes `π ≠ 0` and preserves a valuation
  `v` with `v π ≠ 1`, any two `CyclicSlopeDecomposition`s of the same `(V, Φ)` have the same
  multiset of slopes.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, Proposition 8.2.6.
* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004), Lemma 4.1.2.
-/

public section

open Finset Function

namespace TauCeti

section Simplicity

private theorem coe_sub_iterate_eq {L V : Type*} [Ring L] [AddCommGroup V] [Module L V]
    {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {W : Submodule L V}
    (T : W →ₛₗ[σ] W) (hT : ∀ w : W, (T w : V) = Φ w.val) (t : ℕ) (w : W) :
    ((T^[t] w : W) : V) = Φ^[t] w.val := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih => simp only [iterate_succ_apply, hT, ih]

/-- **Simplicity of coprime standard blocks.** Suppose `σ` fixes `π ≠ 0` and preserves a
discrete valuation `v : Valuation L (WithZero (Multiplicative ℤ))` with `v π = exp (±1)`.
If `r > 0` and `s` is coprime to `r`, then the standard block `D(s, r)` has no proper nonzero
Frobenius-stable `L`-subspace. -/
theorem standardBlockFrobenius_eq_bot_or_eq_top {L : Type*} [Field L] {σ : L ≃+* L} {π : L}
    {s : ℤ} {r : ℕ} (hr : 0 < r) (hcop : s.natAbs.Coprime r) (hπ : π ≠ 0)
    (hσπ : σ π = π) {v : Valuation L (WithZero (Multiplicative ℤ))} (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1) ∨ v π = WithZero.exp 1)
    {W : Submodule L (Fin r → L)}
    (hW : ∀ x ∈ W, standardBlockFrobenius σ π s r x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  set Φ := standardBlockFrobenius σ π s r
  set m := Module.finrank L W
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 => hbot (Submodule.finrank_eq_zero.mp hm0)
  have hm_le : m ≤ r := by
    simpa [m] using Submodule.finrank_le W
  let b : Module.Basis (Fin m) L W := Module.finBasis L W
  let A : Matrix (Fin m) (Fin r) L := Matrix.of fun i j => (b i).val j
  have hA_row : LinearIndependent L A.row := by
    have hrow : A.row = W.subtype ∘ b := rfl
    rw [hrow]
    exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hA_rank : A.rank = m := by
    simpa using hA_row.rank_matrix
  -- Extract `m` linearly independent columns of `A` to form an invertible `m × m` minor `M`.
  obtain ⟨κ, col₀, hcol₀_inj, hcol₀_span, hcol₀_li⟩ :=
    exists_linearIndependent' L A.col
  have : Finite κ := Finite.of_injective col₀ hcol₀_inj
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hcol₀_li, hcol₀_span, Matrix.finrank_span_range_col, hA_rank]
  let eκ : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let col : Fin m → Fin r := col₀ ∘ eκ
  let M : Matrix (Fin m) (Fin m) L := A.submatrix id col
  have hM_li : LinearIndependent L M.col := by
    have hcol : M.col = (A.col ∘ col₀) ∘ eκ := rfl
    rw [hcol]
    exact hcol₀_li.comp eκ eκ.injective
  have hM_det : M.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hM_li)
  -- Express `Φ^[t]` on the basis `b` via semilinear change-of-basis matrices.
  let T : W →ₛₗ[(σ : L →+* L)] W :=
    { toFun := fun w => ⟨Φ w.val, hW w.val w.property⟩
      map_add' := fun x y => Subtype.ext (map_add Φ x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smulₛₗ Φ c x.val) }
  let B : Matrix (Fin m) (Fin m) L := Matrix.of fun i k => b.repr (T (b i)) k
  have hT_iter : ∀ t : ℕ, ∃ C : Matrix (Fin m) (Fin m) L,
      C.det = (∏ u ∈ range t, σ^[u] B.det) ∧
        ∀ i : Fin m, T^[t] (b i) = ∑ k : Fin m, C i k • b k := by
    intro t
    induction t with
    | zero =>
      refine ⟨1, by simp, fun i => ?_⟩
      simp [Matrix.one_apply]
    | succ t ih =>
      obtain ⟨C, hC_det, hC_vec⟩ := ih
      refine ⟨C.map (σ : L →+* L) * B, ?_, fun i => ?_⟩
      · have hdet_map : (C.map (σ : L →+* L)).det = σ C.det :=
          (RingHom.map_det (σ : L →+* L) C).symm
        rw [Matrix.det_mul, hdet_map, hC_det, map_prod, Finset.prod_range_succ']
        simp [iterate_succ_apply']
      · rw [iterate_succ_apply', hC_vec i, map_sum]
        have hT (k : Fin m) : T (b k) = ∑ l : Fin m, B k l • b l :=
          (b.sum_repr (T (b k))).symm
        simp_rw [map_smulₛₗ, hT, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]
        rfl
  obtain ⟨C, hC_det, hC_vec⟩ := hT_iter r
  have hpow : ∀ (n : ℕ) (x : L), (σ ^ n) x = σ^[n] x := fun n x => by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ]
      exact (ih (σ x)).trans (iterate_succ_apply σ n x).symm
  -- Equate `C * M` and `π ^ s • M.map (σ ^ r)` via `Φ^[r] = π ^ s • σ^[r]`.
  have hCM : C * M = π ^ s • M.map ((σ ^ r : L ≃+* L) : L →+* L) := by
    ext i j
    have hLHS : (C * M) i j = ((T^[r] (b i) : W) : Fin r → L) (col j) := by
      rw [hC_vec i]
      simp [Matrix.mul_apply, M, A]
    have hRHS : (π ^ s • M.map ((σ ^ r : L ≃+* L) : L →+* L)) i j =
        (Φ^[r] ((b i).val)) (col j) := by
      rw [standardBlockFrobenius_iterate_rank_apply hσπ]
      simp [M, A]
    rw [hLHS, hRHS, coe_sub_iterate_eq T (fun _ => rfl)]
  have hdet_eq : (∏ u ∈ range r, σ^[u] B.det) * M.det =
      (π ^ s) ^ m * σ^[r] M.det := by
    have := congrArg Matrix.det hCM
    have hdet_map : (M.map ((σ ^ r : L ≃+* L) : L →+* L)).det = (σ ^ r) M.det :=
      (RingHom.map_det ((σ ^ r : L ≃+* L) : L →+* L) M).symm
    rw [Matrix.det_mul, hC_det, Matrix.det_smul, Fintype.card_fin, hdet_map] at this
    simpa [hpow] using this
  -- Valuations give `v(B.det)^r = v(π)^(s * m)`, forcing `r ∣ s * m`, hence `r ∣ m` and `m = r`.
  have hv_eq : v B.det ^ r = v π ^ (s * (m : ℤ)) := by
    have hv_iter : ∀ n (x : L), v (σ^[n] x) = v x := fun n x =>
      congrFun (iterate_invariant (funext hv) n) x
    have hv_det := congrArg v hdet_eq
    rw [map_mul, map_mul, map_prod, Finset.prod_congr rfl (fun u _ => hv_iter u B.det),
      Finset.prod_const, Finset.card_range, map_pow, map_zpow₀, hv_iter r M.det,
      ← zpow_natCast (v π ^ s) m, ← zpow_mul] at hv_det
    exact mul_right_cancel₀ ((map_ne_zero v).2 hM_det) hv_det
  have hvB_ne : v B.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow hr.ne'] at hv_eq
    exact zpow_ne_zero (s * m) ((map_ne_zero v).2 hπ) hv_eq.symm
  obtain ⟨k0, hk⟩ := WithZero.ne_zero_iff_exists.mp hvB_ne
  set k : ℤ := Multiplicative.toAdd k0
  have hvk : v B.det = WithZero.exp k := by
    rw [← hk]
    rfl
  have hr_dvd : (r : ℤ) ∣ s * (m : ℤ) := by
    rcases hvπ with hπ1 | hπ1
    · rw [hvk, hπ1, ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, WithZero.exp_inj] at hv_eq
      simp only [nsmul_eq_mul, smul_eq_mul, mul_neg, mul_one] at hv_eq
      exact ⟨-k, by linarith⟩
    · rw [hvk, hπ1, ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, WithZero.exp_inj] at hv_eq
      simp only [nsmul_eq_mul, smul_eq_mul, mul_one] at hv_eq
      exact ⟨k, by linarith⟩
  have hrm : r ∣ m := by
    have hrm_nat : r ∣ s.natAbs * m := by
      obtain ⟨t, ht⟩ := hr_dvd
      refine ⟨t.natAbs, ?_⟩
      have := congrArg Int.natAbs ht
      simpa [Int.natAbs_mul] using this
    exact hcop.symm.dvd_of_dvd_mul_left hrm_nat
  have hm_eq : m = r := le_antisymm hm_le (Nat.le_of_dvd hm_pos hrm)
  exact Submodule.eq_top_of_finrank_eq (by simpa [m] using hm_eq)

/-- The `L`-linear map `D(s, r) → V` sending `e_j ↦ Φ^[j] u`. -/
noncomputable def standardBlockHomOfIterate {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    {σ : L ≃+* L} {r : ℕ} (Φ : V →ₛₗ[(σ : L →+* L)] V)
    (u : V) : (Fin r → L) →ₗ[L] V :=
  (Pi.basisFun L (Fin r)).constr L (fun j : Fin r => Φ^[j.val] u)

@[simp]
theorem standardBlockHomOfIterate_single {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    {σ : L ≃+* L} {r : ℕ} (Φ : V →ₛₗ[(σ : L →+* L)] V)
    (u : V) (j : Fin r) :
    standardBlockHomOfIterate Φ u (Pi.single j 1) = Φ^[j.val] u := by
  simp [standardBlockHomOfIterate]

/-- If `Φ^[r] u = π ^ s • u`, then `standardBlockHomOfIterate Φ u` intertwines the Frobenii. -/
theorem standardBlockHomOfIterate_intertwines {L V : Type*} [Field L] [AddCommGroup V]
    [Module L V] {σ : L ≃+* L} {π : L} {s : ℤ} {r : ℕ} (hr : 0 < r)
    (Φ : V →ₛₗ[(σ : L →+* L)] V) {u : V} (hiter : Φ^[r] u = π ^ s • u)
    (x : Fin r → L) :
    standardBlockHomOfIterate Φ u (standardBlockFrobenius σ π s r x) =
      Φ (standardBlockHomOfIterate Φ u x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [← (Pi.basisFun L (Fin (n + 1))).sum_repr x]
  simp only [map_sum, map_smul, map_smulₛₗ]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Pi.basisFun_apply]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [standardBlockFrobenius_single_last, map_one, ← smul_eq_mul, Pi.single_smul,
      map_smul, standardBlockHomOfIterate_single, standardBlockHomOfIterate_single]
    simpa [Nat.succ_eq_add_one, iterate_succ_apply'] using hiter.symm
  · rw [standardBlockFrobenius_single_castSucc, map_one, standardBlockHomOfIterate_single,
      standardBlockHomOfIterate_single]
    simp [iterate_succ_apply']

/-- If `u ≠ 0` satisfies `Φ^[r] u = π ^ s • u` with `s` and `r > 0` coprime, then
`standardBlockHomOfIterate Φ u : D(s, r) → V` is injective. -/
theorem standardBlockHomOfIterate_injective {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    {σ : L ≃+* L} {π : L} {s : ℤ} {r : ℕ} (hr : 0 < r) (hcop : s.natAbs.Coprime r)
    (hπ : π ≠ 0) (hσπ : σ π = π) {v : Valuation L (WithZero (Multiplicative ℤ))}
    (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1) ∨ v π = WithZero.exp 1)
    {Φ : V →ₛₗ[(σ : L →+* L)] V} {u : V} (hu : u ≠ 0)
    (hiter : Φ^[r] u = π ^ s • u) :
    Injective (standardBlockHomOfIterate (r := r) Φ u) := by
  let f : (Fin r → L) →ₗ[L] V := standardBlockHomOfIterate Φ u
  have hf_apply (y : Fin r → L) : f y = standardBlockHomOfIterate Φ u y := rfl
  have hker_stable : ∀ x ∈ LinearMap.ker f,
      standardBlockFrobenius σ π s r x ∈ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker, hf_apply, standardBlockHomOfIterate_intertwines hr Φ hiter,
      ← hf_apply, LinearMap.mem_ker.mp hx, map_zero]
  rcases standardBlockFrobenius_eq_bot_or_eq_top hr hcop hπ hσπ hv hvπ hker_stable with
      hbot | htop
  · exact LinearMap.ker_eq_bot.mp hbot
  · exfalso
    have hmem : Pi.single ⟨0, hr⟩ (1 : L) ∈ LinearMap.ker f := by
      rw [htop]
      trivial
    rw [LinearMap.mem_ker, hf_apply, standardBlockHomOfIterate_single] at hmem
    exact hu hmem

/-- **Linear independence of a coprime cyclic orbit.** Under the hypotheses of
`standardBlockFrobenius_eq_bot_or_eq_top`, if `u ≠ 0` satisfies `Φ^[r] u = π ^ s • u`, then
the vectors `u, Φ u, ..., Φ^[r - 1] u` are linearly independent over `L`. -/
theorem linearIndependent_iterate_of_iterate_eq_smul {L V : Type*} [Field L] [AddCommGroup V]
    [Module L V] {σ : L ≃+* L} {π : L} {s : ℤ} {r : ℕ} (hr : 0 < r)
    (hcop : s.natAbs.Coprime r) (hπ : π ≠ 0) (hσπ : σ π = π)
    {v : Valuation L (WithZero (Multiplicative ℤ))} (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1) ∨ v π = WithZero.exp 1)
    {Φ : V →ₛₗ[(σ : L →+* L)] V} {u : V} (hu : u ≠ 0)
    (hiter : Φ^[r] u = π ^ s • u) :
    LinearIndependent L (fun j : Fin r => Φ^[j.val] u) := by
  have hinj := standardBlockHomOfIterate_injective hr hcop hπ hσπ hv hvπ hu hiter
  have hli := (Pi.basisFun L (Fin r)).linearIndependent.map'
    (standardBlockHomOfIterate (r := r) Φ u) (LinearMap.ker_eq_bot.mpr hinj)
  convert hli using 1
  ext j
  simp [Pi.basisFun_apply]

end Simplicity

/-! ### Cyclic slope decompositions -/

/-- A basis partitioned into coprime cyclic Frobenius blocks `D(s, r)`.
The last vector of each block maps to `π ^ s` times its first vector. -/
structure CyclicSlopeDecomposition {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    {σ : L →+* L} (Φ : V →ₛₗ[σ] V) (π : L) where
  /-- Number of cyclic blocks. -/
  blocks : ℕ
  /-- Rank `r_i > 0` of each block. -/
  rank : Fin blocks → ℕ+
  /-- Frobenius wraparound exponent `s_i` of each block. -/
  exponent : Fin blocks → ℤ
  /-- Each block `(s_i, r_i)` is coprime. -/
  coprime : ∀ i, (exponent i).natAbs.Coprime (rank i)
  /-- The combined `L`-basis of `V`. -/
  basis : Module.Basis (Σ i, Fin (rank i)) L V
  /-- Action of Frobenius on each basis vector. -/
  frobenius_basis : ∀ i j, Φ (basis ⟨i, j⟩) =
    (if j.val + 1 = rank i then π ^ exponent i else 1) •
      basis ⟨i, finRotate (rank i) j⟩

namespace CyclicSlopeDecomposition

section Slopes

variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]

/-- The multiset of simple-block slopes, counting each block once. -/
def slopes {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}
    (D : CyclicSlopeDecomposition Φ π) : Multiset ℚ :=
  (List.ofFn fun i => (D.exponent i : ℚ) / (D.rank i : ℕ) : List ℚ)

theorem slopes_def {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}
    (D : CyclicSlopeDecomposition Φ π) :
    D.slopes = (List.ofFn fun i => (D.exponent i : ℚ) / (D.rank i : ℕ) : List ℚ) := (rfl)

/-- The embedding of the `i`-th cyclic block `D(s_i, r_i)` into `V`. -/
noncomputable def blockIncl {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}
    (D : CyclicSlopeDecomposition Φ π) (i : Fin D.blocks) :
    (Fin (D.rank i) → L) →ₗ[L] V :=
  (Pi.basisFun L (Fin (D.rank i))).constr L (fun j => D.basis ⟨i, j⟩)

@[simp]
theorem blockIncl_single {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}
    (D : CyclicSlopeDecomposition Φ π) (i : Fin D.blocks) (j : Fin (D.rank i)) :
    D.blockIncl i (Pi.single j 1) = D.basis ⟨i, j⟩ := by
  simp [blockIncl]

/-- The projection from `V` onto the `i`-th cyclic block `D(s_i, r_i)`. -/
noncomputable def blockProj {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}
    (D : CyclicSlopeDecomposition Φ π) (i : Fin D.blocks) :
    V →ₗ[L] (Fin (D.rank i) → L) where
  toFun x j := D.basis.repr x ⟨i, j⟩
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

@[simp]
theorem blockProj_apply {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}
    (D : CyclicSlopeDecomposition Φ π) (i : Fin D.blocks) (x : V) (j : Fin (D.rank i)) :
    D.blockProj i x j = D.basis.repr x ⟨i, j⟩ := (rfl)

private theorem finRotate_val_eq_zero_iff {r : ℕ} [NeZero r] (j : Fin r) :
    (finRotate r j).val = 0 ↔ j.val + 1 = r := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ‹NeZero r›.out
  subst hn
  by_cases hj : j.val < n
  · have hj_eq : j = ⟨j.val, j.isLt⟩ := rfl
    rw [hj_eq, finRotate_of_lt hj]
    constructor <;> intro h <;> (dsimp at h ⊢; omega)
  · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq, finRotate_last']
    simp

/-- The inclusion `D.blockIncl i` intertwines `standardBlockFrobenius` and `Φ`. -/
theorem blockIncl_intertwines {σ : L ≃+* L} {Φ : V →ₛₗ[σ.toRingHom] V} {π : L}
    (D : CyclicSlopeDecomposition Φ π) (i : Fin D.blocks) (x : Fin (D.rank i) → L) :
    D.blockIncl i (standardBlockFrobenius σ π (D.exponent i) (D.rank i) x) =
      Φ (D.blockIncl i x) := by
  have : NeZero (D.rank i : ℕ) := ⟨(D.rank i).ne_zero⟩
  rw [← (Pi.basisFun L (Fin (D.rank i))).sum_repr x]
  simp only [map_sum, map_smul, map_smulₛₗ]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hbas : ∀ k : Fin (D.rank i),
      D.blockIncl i (Pi.single k 1) = D.basis ⟨i, k⟩ := fun k => by
    simp [blockIncl]
  have hsb : standardBlockFrobenius σ π (D.exponent i) (D.rank i) (Pi.single j 1) =
      (if j.val + 1 = (D.rank i : ℕ) then π ^ D.exponent i else 1) •
        Pi.single (finRotate (D.rank i) j) 1 := by
    ext l
    rw [standardBlockFrobenius_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
    simp_rw [(finRotate (D.rank i)).symm_apply_eq]
    by_cases hlj : l = finRotate (D.rank i) j
    · subst hlj
      simp only [↓reduceIte, mul_one, map_one, finRotate_val_eq_zero_iff]
    · simp only [ite_eq_right hlj, map_zero, mul_zero]
  rw [Pi.basisFun_apply, hsb, map_smul, hbas, hbas, D.frobenius_basis]

/-- The projection `D.blockProj i` intertwines `Φ` and `standardBlockFrobenius`. -/
theorem blockProj_intertwines {σ : L ≃+* L} {Φ : V →ₛₗ[σ.toRingHom] V} {π : L}
    (D : CyclicSlopeDecomposition Φ π) (i : Fin D.blocks) (y : V) :
    D.blockProj i (Φ y) =
      standardBlockFrobenius σ π (D.exponent i) (D.rank i) (D.blockProj i y) := by
  have : Fintype (Σ k, Fin (D.rank k)) := inferInstance
  have : NeZero (D.rank i : ℕ) := ⟨(D.rank i).ne_zero⟩
  conv_lhs => rw [← D.basis.sum_repr y]
  simp only [map_sum, map_smulₛₗ, D.frobenius_basis, smul_smul]
  ext j
  simp only [blockProj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single ⟨i, (finRotate (D.rank i)).symm j⟩]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, standardBlockFrobenius_apply]
    have hiff : ((finRotate (D.rank i)).symm j).val + 1 = (D.rank i : ℕ) ↔ j.val = 0 := by
      simpa using (finRotate_val_eq_zero_iff ((finRotate (D.rank i)).symm j)).symm
    split_ifs with h1 h2 h2
    · simp [mul_comm]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp
  · rintro ⟨k, l⟩ _ hne
    have hneq : (⟨k, finRotate (D.rank k) l⟩ : Σ p, Fin (D.rank p)) ≠ ⟨i, j⟩ := by
      intro h
      cases h
      exact hne (Sigma.ext rfl (heq_of_eq ((finRotate (D.rank i)).symm_apply_apply l).symm))
    rw [ite_eq_right hneq, mul_zero]
  · simp

/-- The `λ`-isoclinic submodule spanned by all cyclic blocks of slope `λ`. -/
noncomputable def isoclinicSubmodule {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}
    (D : CyclicSlopeDecomposition Φ π) (q : ℚ) :
    Submodule L V :=
  Submodule.span L (Set.range fun p : { p : Σ i, Fin (D.rank i) //
      (D.exponent p.fst : ℚ) / (D.rank p.fst : ℕ) = q } => D.basis p.val)

private theorem rank_eq_rat_den_of_coprime {s : ℤ} {r : ℕ+} (hcop : s.natAbs.Coprime r)
    {q : ℚ} (hq : (s : ℚ) / (r : ℕ) = q) : (r : ℕ) = q.den := by
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast r.ne_zero
  have hmul : (s : ℤ) * (q.den : ℤ) = q.num * (r : ℤ) := by
    have := congrArg (fun x : ℚ => x * (r : ℚ) * (q.den : ℚ)) hq
    rw [div_mul_cancel₀ _ hr0, mul_right_comm, Rat.mul_den_eq_num] at this
    exact_mod_cast this
  have habs : s.natAbs * q.den = q.num.natAbs * (r : ℕ) := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using this
  have h1 : (r : ℕ) ∣ q.den := hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
  have h2 : q.den ∣ (r : ℕ) := by
    have hdvd : q.den ∣ q.num.natAbs * (r : ℕ) := ⟨s.natAbs, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvd
  exact Nat.dvd_antisymm h1 h2

/-- The dimension of the `q`-isoclinic submodule equals `q.den` times the multiplicity of `q`
in `D.slopes`. -/
theorem finrank_isoclinicSubmodule {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}
    (D : CyclicSlopeDecomposition Φ π) (q : ℚ) :
    Module.finrank L (D.isoclinicSubmodule q) = D.slopes.count q * q.den := by
  classical
  let P (i : Fin D.blocks) : Prop := (D.exponent i : ℚ) / (D.rank i : ℕ) = q
  have hli : LinearIndependent L
      (fun p : { p : Σ i, Fin (D.rank i) // P p.fst } => D.basis p.val) :=
    D.basis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [isoclinicSubmodule, finrank_span_eq_card hli]
  let e : { p : Σ i, Fin (D.rank i) // P p.fst } ≃
      Σ i : { i : Fin D.blocks // P i }, Fin (D.rank i.val) :=
    { toFun := fun ⟨⟨i, j⟩, hi⟩ => ⟨⟨i, hi⟩, j⟩
      invFun := fun ⟨⟨i, hi⟩, j⟩ => ⟨⟨i, j⟩, hi⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hr_eq : ∀ i : { i : Fin D.blocks // P i }, (D.rank i.val : ℕ) = q.den := fun i =>
    rank_eq_rat_den_of_coprime (D.coprime i.val) i.property
  simp_rw [Fintype.card_fin, hr_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  rw [slopes, Multiset.coe_count, List.count_ofFn, Fintype.card_subtype]

/-- **Uniqueness of cyclic block slopes.** Suppose `σ` fixes `π ≠ 0` and preserves a valuation
`v` with `v π ≠ 1`. Then any two cyclic slope decompositions of `(V, Φ)` have the same
multiset of slopes. -/
theorem slopes_eq {σ : L ≃+* L} {Φ : V →ₛₗ[σ.toRingHom] V} {π : L}
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
    (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    (D₁ D₂ : CyclicSlopeDecomposition Φ π) :
    D₁.slopes = D₂.slopes := by
  classical
  have hiso : ∀ q : ℚ, D₁.isoclinicSubmodule q = D₂.isoclinicSubmodule q := by
    have hle : ∀ (A B : CyclicSlopeDecomposition Φ π) (q : ℚ),
        A.isoclinicSubmodule q ≤ B.isoclinicSubmodule q := by
      intro A B q
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨⟨i₁, j₁⟩, hi₁⟩, rfl⟩
      have hcoord : ∀ (i₂ : Fin B.blocks) (j₂ : Fin (B.rank i₂)),
          (B.exponent i₂ : ℚ) / (B.rank i₂ : ℕ) ≠ q →
            B.basis.repr (A.basis ⟨i₁, j₁⟩) ⟨i₂, j₂⟩ = 0 := by
        intro i₂ j₂ hi₂
        let g : (Fin (A.rank i₁) → L) →ₗ[L] (Fin (B.rank i₂) → L) :=
          (B.blockProj i₂).comp (A.blockIncl i₁)
        have hg_apply (x : Fin (A.rank i₁) → L) :
            g x = B.blockProj i₂ (A.blockIncl i₁ x) := rfl
        have hg : ∀ x, g (standardBlockFrobenius σ π (A.exponent i₁) (A.rank i₁) x) =
            standardBlockFrobenius σ π (B.exponent i₂) (B.rank i₂) (g x) := fun x => by
          simp only [hg_apply, A.blockIncl_intertwines, B.blockProj_intertwines]
        have hslope : (A.exponent i₁ : ℚ) / (A.rank i₁ : ℕ) ≠
            (B.exponent i₂ : ℚ) / (B.rank i₂ : ℕ) :=
          hi₁.symm ▸ hi₂.symm
        have hg0 := eq_zero_of_intertwines_standardBlock hv hπ hvπ hσπ hslope hg
        have h1 := congrFun (congrArg (fun f => f (Pi.single j₁ 1)) hg0) j₂
        simpa [g, blockIncl, blockProj, Pi.basisFun_apply] using h1
      dsimp only
      rw [← B.basis.sum_repr (A.basis ⟨i₁, j₁⟩)]
      refine Submodule.sum_mem _ fun p _ => ?_
      by_cases hp : (B.exponent p.fst : ℚ) / (B.rank p.fst : ℕ) = q
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩)
      · rw [hcoord p.fst p.snd hp, zero_smul]
        exact Submodule.zero_mem _
    exact fun q => le_antisymm (hle D₁ D₂ q) (hle D₂ D₁ q)
  refine Multiset.ext.mpr fun q => ?_
  have hfin := congrArg (fun S : Submodule L V => Module.finrank L S) (hiso q)
  rw [D₁.finrank_isoclinicSubmodule q, D₂.finrank_isoclinicSubmodule q] at hfin
  exact Nat.eq_of_mul_eq_mul_right q.pos hfin

end Slopes

section Constructors

variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
  {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}

/-- The empty cyclic slope decomposition on a zero vector space. -/
noncomputable def empty [Subsingleton V] : CyclicSlopeDecomposition Φ π where
  blocks := 0
  rank := finZeroElim
  exponent := finZeroElim
  coprime i := Fin.elim0 i
  basis := Module.Basis.empty V
  frobenius_basis i := Fin.elim0 i

@[simp]
theorem slopes_empty [Subsingleton V] :
    (empty (Φ := Φ) (π := π)).slopes = 0 := by
  simp [slopes, empty]

/-- A cyclic slope decomposition consisting of a single coprime block `D(s, r)`. -/
noncomputable def single {s : ℤ} {r : ℕ+} (hcop : s.natAbs.Coprime r)
    (b : Module.Basis (Fin r) L V)
    (hb : ∀ j : Fin r, Φ (b j) = (if j.val + 1 = r then π ^ s else 1) • b (finRotate r j)) :
    CyclicSlopeDecomposition Φ π where
  blocks := 1
  rank _ := r
  exponent _ := s
  coprime _ := hcop
  basis := b.reindex
    { toFun := fun j => ⟨0, j⟩
      invFun := fun p => p.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, j⟩ => by rw [Fin.eq_zero i] }
  frobenius_basis _ j := by simpa using hb j

@[simp]
theorem slopes_single {s : ℤ} {r : ℕ+} (hcop : s.natAbs.Coprime r)
    (b : Module.Basis (Fin r) L V)
    (hb : ∀ j : Fin r, Φ (b j) = (if j.val + 1 = r then π ^ s else 1) • b (finRotate r j)) :
    (single hcop b hb).slopes = {(s : ℚ) / (r : ℕ)} := by
  simp [slopes, single]

/-- Transport a cyclic slope decomposition along an equivariant linear equivalence. -/
noncomputable def map {V' : Type*} [AddCommGroup V'] [Module L V']
    {Φ' : V' →ₛₗ[σ] V'} (D : CyclicSlopeDecomposition Φ π)
    (e : V ≃ₗ[L] V') (he : ∀ x, e (Φ x) = Φ' (e x)) :
    CyclicSlopeDecomposition Φ' π where
  blocks := D.blocks
  rank := D.rank
  exponent := D.exponent
  coprime := D.coprime
  basis := D.basis.map e
  frobenius_basis i j := by
    simp only [Module.Basis.map_apply, ← he, D.frobenius_basis, map_smul]

@[simp]
theorem slopes_map {V' : Type*} [AddCommGroup V'] [Module L V']
    {Φ' : V' →ₛₗ[σ] V'} (D : CyclicSlopeDecomposition Φ π)
    (e : V ≃ₗ[L] V') (he : ∀ x, e (Φ x) = Φ' (e x)) :
    (D.map e he).slopes = D.slopes := (rfl)

private theorem finRotate_cast_val {m n : ℕ} (h : m = n) (j : Fin m) :
    (finRotate n (Fin.cast h j)).val = (finRotate m j).val := by
  subst h
  rfl

/-- Combine cyclic slope decompositions of two summands `W` and `Q` into a cyclic slope
decomposition of `V` along an equivariant splitting `W × Q ≃ₗ[L] V`. -/
noncomputable def prodEquiv {W Q : Type*} [AddCommGroup W] [Module L W]
    [AddCommGroup Q] [Module L Q] {ΦW : W →ₛₗ[σ] W}
    {ΦQ : Q →ₛₗ[σ] Q}
    (DW : CyclicSlopeDecomposition ΦW π) (DQ : CyclicSlopeDecomposition ΦQ π)
    (e : (W × Q) ≃ₗ[L] V) (he : ∀ (w : W) (q : Q), e (ΦW w, ΦQ q) = Φ (e (w, q))) :
    CyclicSlopeDecomposition Φ π :=
  let rank' : Fin (DW.blocks + DQ.blocks) → ℕ+ :=
    fun i => Sum.elim DW.rank DQ.rank (finSumFinEquiv.symm i)
  let exp' : Fin (DW.blocks + DQ.blocks) → ℤ :=
    fun i => Sum.elim DW.exponent DQ.exponent (finSumFinEquiv.symm i)
  let rankSum : Fin DW.blocks ⊕ Fin DQ.blocks → ℕ :=
    Sum.elim (fun i => (DW.rank i : ℕ)) (fun i => (DQ.rank i : ℕ))
  let e1 : (Σ i, Fin (DW.rank i)) ⊕ (Σ i, Fin (DQ.rank i)) ≃
      Σ s : Fin DW.blocks ⊕ Fin DQ.blocks, Fin (rankSum s) :=
    { toFun := Sum.elim (fun ⟨i, j⟩ => ⟨.inl i, j⟩) (fun ⟨i, j⟩ => ⟨.inr i, j⟩)
      invFun := fun ⟨s, j⟩ => match s with
        | .inl i₁ => .inl ⟨i₁, j⟩
        | .inr i₂ => .inr ⟨i₂, j⟩
      left_inv := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> rfl
      right_inv := by rintro ⟨i | i, j⟩ <;> rfl }
  let e2 : (Σ s : Fin DW.blocks ⊕ Fin DQ.blocks, Fin (rankSum s)) ≃
      Σ i : Fin (DW.blocks + DQ.blocks), Fin (rank' i) :=
    { toFun := fun ⟨s, j⟩ =>
        ⟨finSumFinEquiv s, Fin.cast (by cases s <;> simp [rank', rankSum]) j⟩
      invFun := fun ⟨i, j⟩ =>
        ⟨finSumFinEquiv.symm i, Fin.cast (by cases h : finSumFinEquiv.symm i <;>
          simp [rank', rankSum, h]) j⟩
      left_inv := fun ⟨s, j⟩ =>
        Sigma.ext (finSumFinEquiv.symm_apply_apply s)
          ((Fin.heq_ext_iff (by simp [rankSum])).mpr (by simp))
      right_inv := fun ⟨i, j⟩ =>
        Sigma.ext (finSumFinEquiv.apply_symm_apply i)
          ((Fin.heq_ext_iff (by simp [rank'])).mpr (by simp)) }
  let idxEquiv := e1.trans e2
  { blocks := DW.blocks + DQ.blocks
    rank := rank'
    exponent := exp'
    coprime := fun i => by
      rcases h : finSumFinEquiv.symm i with i₁ | i₂
      · simpa [rank', exp', h] using DW.coprime i₁
      · simpa [rank', exp', h] using DQ.coprime i₂
    basis := ((DW.basis.prod DQ.basis).map e).reindex idxEquiv
    frobenius_basis := fun i j => by
      rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
      rcases h : finSumFinEquiv.symm i with i₁ | i₂
      · have hi : i = finSumFinEquiv (.inl i₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
        subst hi
        have hinl : idxEquiv.symm ⟨finSumFinEquiv (.inl i₁), j⟩ =
            Sum.inl ⟨i₁, Fin.cast (by simp [rank']) j⟩ := by
          refine (Equiv.symm_apply_eq idxEquiv).mpr ?_
          have heq : (idxEquiv (Sum.inl ⟨i₁, Fin.cast (by simp [rank']) j⟩)).fst =
              finSumFinEquiv (.inl i₁) := rfl
          exact Sigma.ext heq.symm ((Fin.heq_ext_iff (by rw [heq])).mpr rfl)
        have hrot : idxEquiv.symm ⟨finSumFinEquiv (.inl i₁), finRotate (rank' _) j⟩ =
            Sum.inl ⟨i₁, finRotate (DW.rank i₁) (Fin.cast (by simp [rank']) j)⟩ := by
          refine (Equiv.symm_apply_eq idxEquiv).mpr ?_
          have hj_val : (finRotate (rank' (finSumFinEquiv (.inl i₁))) j).val =
              (finRotate (DW.rank i₁) (Fin.cast (by simp [rank']) j)).val :=
            (finRotate_cast_val (by simp [rank']) j).symm
          have heq : (idxEquiv (Sum.inl ⟨i₁, finRotate (DW.rank i₁)
              (Fin.cast (by simp [rank']) j)⟩)).fst = finSumFinEquiv (.inl i₁) := rfl
          exact Sigma.ext heq.symm ((Fin.heq_ext_iff (by rw [heq])).mpr hj_val)
        have hprod1 : ∀ v : Fin (DW.rank i₁),
            DW.basis.prod DQ.basis (Sum.inl ⟨i₁, v⟩) = (DW.basis ⟨i₁, v⟩, (0 : Q)) :=
          fun v => Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _)
            (Module.Basis.prod_apply_inl_snd _ _ _)
        have hsmul1 : ∀ (c : L) (x : W), (c • x, (0 : Q)) = c • (x, (0 : Q)) := fun c x => by
          ext <;> simp
        rw [hinl, hprod1, ← he, DW.frobenius_basis, Fin.val_cast, map_zero, hsmul1, map_smul,
          Module.Basis.reindex_apply, Module.Basis.map_apply, hrot, hprod1]
        simp [rank', exp']
      · have hi : i = finSumFinEquiv (.inr i₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
        subst hi
        have hinr : idxEquiv.symm ⟨finSumFinEquiv (.inr i₂), j⟩ =
            Sum.inr ⟨i₂, Fin.cast (by simp [rank']) j⟩ := by
          refine (Equiv.symm_apply_eq idxEquiv).mpr ?_
          have heq : (idxEquiv (Sum.inr ⟨i₂, Fin.cast (by simp [rank']) j⟩)).fst =
              finSumFinEquiv (.inr i₂) := rfl
          exact Sigma.ext heq.symm ((Fin.heq_ext_iff (by rw [heq])).mpr rfl)
        have hrot : idxEquiv.symm ⟨finSumFinEquiv (.inr i₂), finRotate (rank' _) j⟩ =
            Sum.inr ⟨i₂, finRotate (DQ.rank i₂) (Fin.cast (by simp [rank']) j)⟩ := by
          refine (Equiv.symm_apply_eq idxEquiv).mpr ?_
          have hj_val : (finRotate (rank' (finSumFinEquiv (.inr i₂))) j).val =
              (finRotate (DQ.rank i₂) (Fin.cast (by simp [rank']) j)).val :=
            (finRotate_cast_val (by simp [rank']) j).symm
          have heq : (idxEquiv (Sum.inr ⟨i₂, finRotate (DQ.rank i₂)
              (Fin.cast (by simp [rank']) j)⟩)).fst = finSumFinEquiv (.inr i₂) := rfl
          exact Sigma.ext heq.symm ((Fin.heq_ext_iff (by rw [heq])).mpr hj_val)
        have hprod2 : ∀ v : Fin (DQ.rank i₂),
            DW.basis.prod DQ.basis (Sum.inr ⟨i₂, v⟩) = ((0 : W), DQ.basis ⟨i₂, v⟩) :=
          fun v => Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _)
            (Module.Basis.prod_apply_inr_snd _ _ _)
        have hsmul2 : ∀ (c : L) (x : Q), ((0 : W), c • x) = c • ((0 : W), x) := fun c x => by
          ext <;> simp
        rw [hinr, hprod2, ← he, map_zero, DQ.frobenius_basis, Fin.val_cast, hsmul2, map_smul,
          Module.Basis.reindex_apply, Module.Basis.map_apply, hrot, hprod2]
        simp [rank', exp'] }

end Constructors

end CyclicSlopeDecomposition

end TauCeti
