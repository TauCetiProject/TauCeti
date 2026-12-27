/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.Module.Filtration.Basis
public import TauCeti.RingTheory.Isocrystal.StandardBlock
public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.DegreeSum
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.InformationTheory.Coding.InformationSet
import TauCeti.LinearAlgebra.FiniteDimensional.Semilinear
import TauCeti.RingTheory.Isocrystal.DecentBasis.Subquotient

/-!
# Weakly admissible filtrations on standard Frobenius blocks

Let `L` be a field with an automorphism `σ` fixing `π ≠ 0`, let `D(s, r)` be the standard block, on
which the Frobenius sends `e_i` to `e_(i+1)` for `i < r - 1` and `e_(r-1)` to `π ^ s • e_0`, and let
`K` be a field extension of `L`. For integers `d_0, …, d_(r-1)`, this file studies the filtration of
`K ⊗ D(s, r)` whose member at `j` is spanned by the vectors `1 ⊗ e_i` with `j ≤ d_i`. The jump of
`1 ⊗ e_i` is `d_i`.

For `s = ∑ i, d_i` the result is the filtered isocrystal `X(d_0, …, d_(r-1))` of Chen. The elements
`a` of `L` fixed by `σ ^ r`, which for the completed maximal unramified extension of `ℚ_p` form the
unramified extension `ℚ_{p^r}` of degree `r`, act on it by `e_i ↦ σ ^ i a • e_i`
(`TauCeti.FiniteIsocrystal.standardBlockDiagonal`). This action is diagonal, so it preserves the
filtration, and `X(d)` is an object of rank one with coefficients in `ℚ_{p^r}`.

The main result is that the filtration is weakly admissible exactly when `s = ∑ i, d_i`. The
individual jumps are arbitrary: only their sum over a period of the Frobenius matters. For a stable
subspace `W` of dimension `m`, choose `m` coordinates which are jointly injective on `W`. Since `W`
is stable, all cyclic shifts of these coordinates are jointly injective on `W` too, so the Hodge
number of `W` is at most the sum of the `d_i` over each shift. Averaging over the `r` shifts bounds
it by `m / r * ∑ i, d_i`, whereas the Newton number of `W` is `m s / r`.

## Main definitions

* `TauCeti.standardBlockFiltration K d`: the filtration of `K ⊗ D(s, r)` whose member at `j` is
  spanned by the `1 ⊗ e_i` with `j ≤ d i`.

## Main results

* `TauCeti.newtonNumber_standardBlockFrobenius`: the Newton number of `D(s, r)` is `s`.
* `TauCeti.mul_hodgeNumber_comap_standardBlockFiltration_le`: the bound for the Hodge number of a
  stable subspace.
* `TauCeti.isWeaklyAdmissible_standardBlockFiltration_iff`: weak admissibility means
  `∑ i, d i = s`.
* `TauCeti.single_zero_mem_newtonHodgeVectors_standardBlockFrobenius`: if `∑ i, d i = s`, then
  `e_0` satisfies the Newton and Hodge equations.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.3, Lemme 3.3.5.
-/

public section

open Finset Function Module
open scoped TensorProduct WithZero

namespace TauCeti

variable {L : Type*} [Field L] (K : Type*) [Field K] [Algebra L K] {σ : L ≃+* L} {π : L} {s : ℤ}
  {r : ℕ}

/-- The filtration of `K ⊗ D(s, r)` with the jumps `d` on the standard basis: its member at `j` is
spanned by the vectors `1 ⊗ e_i` with `j ≤ d i`. -/
noncomputable abbrev standardBlockFiltration (d : Fin r → ℤ) :
    ℤ → Submodule K (K ⊗[L] (Fin r → L)) :=
  ((Pi.basisFun L (Fin r)).baseChange K).jumpFiltration d

/-- The vector `1 ⊗ e_i` has the jump `d i` for the filtration of `K ⊗ D(s, r)` with jumps `d`. -/
@[simp]
theorem filtrationJump_standardBlockFiltration_one_tmul_single (d : Fin r → ℤ) (i : Fin r) :
    filtrationJump (standardBlockFiltration K d) ((1 : K) ⊗ₜ[L] Pi.single i 1) = d i := by
  simpa using ((Pi.basisFun L (Fin r)).baseChange K).filtrationJump_jumpFiltration (w := d) i

/-- The basis vector `e_i` has the jump `d i` for the trace on `D(s, r)` of the filtration with
jumps `d`. -/
theorem filtrationJump_tensorTraceFiltration_standardBlockFiltration_single (d : Fin r → ℤ)
    (i : Fin r) :
    filtrationJump (tensorTraceFiltration L (standardBlockFiltration K d)) (Pi.single i 1) =
      d i := by
  simp

/-- Let `σ` preserve the valuation `v` and let `π` be fixed by `σ` and have additive valuation `1`.
The Newton number of the standard block `D(s, r)`, for `r ≠ 0`, is `s`. -/
theorem newtonNumber_standardBlockFrobenius [NeZero r] {v : Valuation L ℤᵐ⁰}
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π) :
    (standardBlockFrobenius σ π s r).newtonNumber v = s := by
  have h := (hasNewtonSlopes_standardBlockFrobenius hσπ s r).mul_newtonNumber_eq (v := v) hv hvπ
    (NeZero.ne r)
  rw [finrank_fin_fun] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne r)) h

/-- If the coordinates of a stable subspace `W` of `D(s, r)` at the indices in `S` are jointly
injective, then so are those at the indices `t + n` for `t ∈ S`. -/
private theorem eq_zero_of_forall_apply_add_eq_zero [NeZero r] (hπ : π ≠ 0)
    {W : Submodule L (Fin r → L)} (hW : ∀ x ∈ W, standardBlockFrobenius σ π s r x ∈ W)
    {S : Set (Fin r)} (hS : ∀ x ∈ W, (∀ t ∈ S, x t = 0) → x = 0) (n : Fin r) :
    ∀ x ∈ W, (∀ t ∈ S, x (t + n) = 0) → x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne r)
  induction n using Fin.induction with
  | zero => simpa using hS
  | succ n ih =>
    intro x hx hx0
    -- Write `x = Φ y` with `y ∈ W`; its coordinate at `i + 1` is a unit times `σ (y i)`.
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injectiveₛₗ
      (f := (standardBlockFrobenius σ π s (r + 1)).restrict hW)
      (fun a b h ↦ Subtype.ext
        ((standardBlockFrobenius_bijective hπ).injective (congrArg Subtype.val h))) ⟨x, hx⟩
    replace hy : standardBlockFrobenius σ π s (r + 1) y = x := congrArg Subtype.val hy
    have hy0 : (y : Fin (r + 1) → L) = 0 := ih y y.property fun t ht ↦ by
      have h := hx0 t ht
      rw [← Fin.coeSucc_eq_succ, ← add_assoc, ← finRotate_apply, ← hy,
        standardBlockFrobenius_apply_finRotate] at h
      refine (map_eq_zero σ).1 ((mul_eq_zero.1 h).resolve_left ?_)
      split_ifs
      exacts [zpow_ne_zero s hπ, one_ne_zero]
    rw [← hy, hy0, map_zero]

/-- **The Hodge number of a stable subspace.** For the filtration of `K ⊗ D(s, r)` with jumps `d`,
the Hodge number of a subspace `W` stable under the Frobenius is at most `dim W / r` times the sum
of the jumps. -/
theorem mul_hodgeNumber_comap_standardBlockFiltration_le (hπ : π ≠ 0) (d : Fin r → ℤ)
    {W : Submodule L (Fin r → L)} (hW : ∀ x ∈ W, standardBlockFrobenius σ π s r x ∈ W) :
    r * hodgeNumber (fun i ↦ (standardBlockFiltration K d i).comap (W.subtype.baseChange K)) ≤
      finrank L W * ∑ i, d i := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨S, b, hb⟩ := (Pi.basisFun L (Fin r)).exists_basis_submodule_repr_eq W
  have hS (x : Fin r → L) (hx : x ∈ W) (h : ∀ t ∈ S, x t = 0) : x = 0 := by
    refine congrArg Subtype.val (a₁ := ⟨x, hx⟩) (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun t ↦ ?_))
    simpa [hb] using h t t.property
  have hFil := ((Pi.basisFun L (Fin r)).baseChange K).hasFiltrationType_jumpFiltration d
  -- The bound given by the coordinates `t + n` for `t ∈ S`.
  have hle (n : Fin r) :
      hodgeNumber (fun i ↦ (standardBlockFiltration K d i).comap (W.subtype.baseChange K)) ≤
        ∑ t : S, d (t + n) := by
    let g : W →ₗ[L] (S → L) := LinearMap.funLeft L L (fun t : S ↦ (t : Fin r) + n) ∘ₗ W.subtype
    have hg : Injective (g.baseChange K) := by
      refine (LinearMap.baseChange_injective_iff L _).2 ((injective_iff_map_eq_zero g).2
        fun x hx ↦ Subtype.ext ?_)
      exact eq_zero_of_forall_apply_add_eq_zero hπ hW hS n x x.property fun t ht ↦
        congrFun hx ⟨t, ht⟩
    let e := ((Pi.basisFun L S).baseChange K).equivFun
    have hcoord (t : S) : LinearMap.proj t ∘ₗ e.toLinearMap ∘ₗ g.baseChange K =
        ((Pi.basisFun L (Fin r)).baseChange K).coord (t + n) ∘ₗ W.subtype.baseChange K := by
      ext x
      simp [e, g, LinearMap.funLeft_apply]
    refine hodgeNumber_le_sum_of_injective (f := e.toLinearMap ∘ₗ g.baseChange K)
      (fun _ _ hij ↦ Submodule.comap_mono (hFil.antitone hij)) ?_ ?_ (e.injective.comp hg)
      fun i x hx t ht ↦ ?_
    · obtain ⟨a, ha⟩ := (Set.finite_range d).bddBelow
      refine top_le_iff.1 (le_trans ?_ (le_iSup _ a))
      rw [standardBlockFiltration, hFil.eq_top fun j ↦ ha ⟨j, rfl⟩, Submodule.comap_top]
    · rw [finrank_baseChange, finrank_eq_card_basis b]
    · exact (LinearMap.congr_fun (hcoord t) x).trans
        (Basis.mem_jumpFiltration_iff.1 hx (t + n) ht)
  -- Average over all cyclic shifts.
  calc (r : ℤ) * hodgeNumber _ = ∑ _n : Fin r, hodgeNumber _ := by simp
    _ ≤ ∑ n : Fin r, ∑ t : S, d (t + n) := sum_le_sum fun n _ ↦ hle n
    _ = ∑ _t : S, ∑ i, d i := by
      rw [sum_comm]
      exact sum_congr rfl fun t _ ↦ Equiv.sum_comp (Equiv.addLeft (t : Fin r)) d
    _ = finrank L W * ∑ i, d i := by simp [finrank_eq_card_basis b]

/-- **Weak admissibility of the rank-one objects.** Let `σ` preserve the valuation `v` and let `π`
be a fixed element of additive valuation `1`. The filtration of `K ⊗ D(s, r)` with the jumps `d`,
for `r ≠ 0`, is weakly admissible if and only if the sum of the `d i` is `s`. -/
theorem isWeaklyAdmissible_standardBlockFiltration_iff [NeZero r] {v : Valuation L ℤᵐ⁰}
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π) (d : Fin r → ℤ) :
    (standardBlockFrobenius σ π s r).IsWeaklyAdmissible v (standardBlockFiltration K d) ↔
      ∑ i, d i = s := by
  have hN := newtonNumber_standardBlockFrobenius (s := s) (r := r) hv hvπ hσπ
  refine ⟨fun h ↦ by rw [← hN, ← h.hodgeNumber_eq, Basis.hodgeNumber_jumpFiltration],
    fun h ↦ ⟨by rw [hN, Basis.hodgeNumber_jumpFiltration, h], fun W hW ↦ ?_⟩⟩
  -- All slopes of `W` are `s / r`.
  obtain ⟨S, hS⟩ := (hasNewtonSlopes_standardBlockFrobenius hσπ s r).exists_set_restrict hW
  have hNW := hS.mul_newtonNumber_eq (v := v) hv hvπ (NeZero.ne r)
  have hle := mul_hodgeNumber_comap_standardBlockFiltration_le K
    (v.ne_zero_iff.1 (hvπ ▸ WithZero.exp_ne_zero)) d hW
  rw [h, ← hNW] at hle
  exact le_of_mul_le_mul_left hle (Nat.cast_pos.2 (NeZero.pos r))

/-- The basis vector `e_0` of `D(s, r)`, with the filtration of jumps `d` summing to `s`, satisfies
the Newton and Hodge equations for the period `r` and the integer `s`. -/
theorem single_zero_mem_newtonHodgeVectors_standardBlockFrobenius [NeZero r]
    {d : Fin r → ℤ} (hd : ∑ i, d i = s) :
    Pi.single 0 1 ∈ (standardBlockFrobenius σ π s r).newtonHodgeVectors
      (tensorTraceFiltration L (standardBlockFiltration K d)) π r s := by
  refine LinearMap.mem_newtonHodgeVectors.2 ⟨by simp, ?_, ?_⟩
  · rw [standardBlockFrobenius_iterate_rank_single_zero, Pi.smul_single_one]
  · rw [birkhoffSum, ← Fin.sum_univ_eq_sum_range, ← hd]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [standardBlockFrobenius_iterate_single_zero,
      filtrationJump_tensorTraceFiltration_standardBlockFiltration_single]

/-! ### Examples -/

/-- For `r = 2` and the jumps `1, -1`, the filtration of `D(0, 2)` is weakly admissible although its
two jumps differ, and the filtration of `D(1, 2)` with the same jumps is not. -/
example {v : Valuation L ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
    (hσπ : σ π = π) :
    (standardBlockFrobenius σ π 0 2).IsWeaklyAdmissible v (standardBlockFiltration K ![1, -1]) ∧
      ¬(standardBlockFrobenius σ π 1 2).IsWeaklyAdmissible v
        (standardBlockFiltration K ![1, -1]) := by
  simp [isWeaklyAdmissible_standardBlockFiltration_iff K hv hvπ hσπ]

/-- Weak admissibility of the target is needed in
`LinearMap.IsWeaklyAdmissible.apply_mem_newtonHodgeVectors`. On `L²`, with the coordinatewise
Frobenius `σ` and the filtration of jumps `0, 1` on the standard basis, the vector `e_0 + e_1`
satisfies the equations for the period `1` and the integer `0`. The projection to the second
coordinate is a morphism of filtered isocrystals to `D(0, 1)` with the filtration of jump `1`, which
is not weakly admissible. The image of `e_0 + e_1` is nonzero but has the jump `1`, so it does not
satisfy the equations. -/
example {v : Valuation L ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
    (hσπ : σ π = π) :
    let Φ : (Fin 2 → L) →ₛₗ[(σ : L →+* L)] (Fin 2 → L) :=
      { toFun x i := σ (x i), map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp }
    let Fil := ((Pi.basisFun L (Fin 2)).baseChange K).jumpFiltration ![0, 1]
    let Fil' := standardBlockFiltration K (L := L) ![1]
    let f : (Fin 2 → L) →ₗ[L] (Fin 1 → L) := LinearMap.funLeft L L fun _ ↦ 1
    Semiconj f Φ (standardBlockFrobenius σ π 0 1) ∧
      (∀ i, Fil i ≤ (Fil' i).comap (f.baseChange K)) ∧
      ¬(standardBlockFrobenius σ π 0 1).IsWeaklyAdmissible v Fil' ∧
      1 ∈ Φ.newtonHodgeVectors (tensorTraceFiltration L Fil) π 1 0 ∧ f 1 ≠ 0 ∧
      f 1 ∉ (standardBlockFrobenius σ π 0 1).newtonHodgeVectors
        (tensorTraceFiltration L Fil') π 1 0 := by
  intro Φ Fil Fil' f
  have hf1 : f 1 = Pi.single 0 1 := by
    ext i
    simp [f, LinearMap.funLeft_apply, Subsingleton.elim i 0]
  have hjump : HasFiltrationJump (tensorTraceFiltration L Fil) (1 : Fin 2 → L) 0 := by
    constructor <;> simp [Fil, Fin.forall_fin_two]
  refine ⟨fun x ↦ ?_, (Basis.jumpFiltration_le_comap_iff
    (Basis.jumpFiltration_antitone _ _) _).2 fun j ↦ ?_, ?_, ?_, by simp [hf1], fun h ↦ ?_⟩
  · ext i
    simp [f, Φ, LinearMap.funLeft_apply, Subsingleton.elim i 0]
  · fin_cases j <;> simp [f, LinearMap.funLeft_apply]
  · simp [Fil', isWeaklyAdmissible_standardBlockFiltration_iff K hv hvπ hσπ]
  · refine LinearMap.mem_newtonHodgeVectors.2 ⟨one_ne_zero, ?_, ?_⟩
    · ext i
      simp [Φ]
    · rw [birkhoffSum_one_apply,
        hjump.filtrationJump_eq
          (tensorTraceFiltration_antitone (Basis.jumpFiltration_antitone _ _))]
  · have hsum := (LinearMap.mem_newtonHodgeVectors.1 h).2.2
    rw [birkhoffSum_one_apply, hf1,
      filtrationJump_tensorTraceFiltration_standardBlockFiltration_single] at hsum
    exact one_ne_zero hsum

end TauCeti
