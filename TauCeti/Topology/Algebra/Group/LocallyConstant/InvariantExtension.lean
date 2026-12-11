/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Topology.Algebra.Ring.Subring.ResidueClass
public import TauCeti.Topology.LocallyConstant.CompactSupport

/-!
# Invariant locally constant extensions

Let `E` be a topological additive group in which every neighbourhood of `0` contains a compact open
subgroup stable under a group `H` acting additively on `E`; for instance `E = Aⁿ` for a commutative
topological ring `A` with a compact open subring `O` and a topologically nilpotent unit, with `H` a
group of matrices with entries in `O`. Let `C, Q ⊆ E` with `C` compact, and let `φ` be a function
on `E` that vanishes off `C ∩ Q`, is locally constant along `Q` at the points of `C` (for `e ∈ C`,
`φ x = φ e` for all `x ∈ Q` near `e`), and satisfies `φ (k • x) = φ x` for `k ∈ H` wherever
`φ x ≠ 0`. Then `φ` agrees on `Q` with a compactly supported function `Φ` that is invariant under
translation by all `v` near `0` and under `H`: a Schwartz–Bruhat function on `E` invariant under
`H`.

The proof makes the local constancy uniform on the compact set `C`
(`IsCompact.eventually_forall_add_eq`), takes a compact open `H`-stable subgroup `U` small enough
that `φ` is constant on the intersection of `Q` with each coset of `U`, and lets `Φ` take on each
coset of `U` the value of `φ` on its points in `Q`.

## Main results

* `IsCompact.eventually_forall_add_eq`: a function that is locally constant along `Q` at the
  points of a compact set `C` is uniformly so: `φ (x + v) = φ x` for all `v` near `0` and all
  `x ∈ C ∩ Q` with `x + v ∈ Q`.
* `TauCeti.exists_hasCompactSupport_smul_eq_eqOn`: the invariant extension, on a topological
  additive group with small compact open `H`-stable subgroups.
* `TauCeti.exists_hasCompactSupport_mulVec_eq_eqOn`: the invariant extension on `Aⁿ`, for a group
  `H` of invertible matrices with entries in a compact open subring `O` of `A`.

## References

* The statement is that of `New.Floors.exists_step_function_extension` in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Filter Function Set
open scoped Topology Pointwise

/-- **Uniform local constancy along a set on a compact set.** If `φ` is locally constant along `Q`
at each point `e` of a compact set `C` (`φ x = φ e` for all `x ∈ Q` near `e`), then for all `v`
near `0`, `φ (x + v) = φ x` whenever `x ∈ C ∩ Q` and `x + v ∈ Q`. -/
theorem IsCompact.eventually_forall_add_eq {E M : Type*} [AddZeroClass E] [TopologicalSpace E]
    [ContinuousAdd E] {C Q : Set E} {φ : E → M} (hC : IsCompact C)
    (hφ : ∀ e ∈ C, ∀ᶠ x in 𝓝 e, x ∈ Q → φ x = φ e) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ x ∈ C, x ∈ Q → x + v ∈ Q → φ (x + v) = φ x := by
  refine hC.eventually_forall_of_forall_eventually
    (P := fun v x => x ∈ Q → x + v ∈ Q → φ (x + v) = φ x) fun e he => ?_
  have hadd : Tendsto (fun z : E × E => z.2 + z.1) (𝓝 (0, e)) (𝓝 e) :=
    (by fun_prop : Continuous fun z : E × E => z.2 + z.1).tendsto' _ _ (add_zero e)
  -- near `(0, e)`, both `x` and `x + v` lie in the neighbourhood of `e` given by `hφ`
  filter_upwards [(continuous_snd.tendsto ((0 : E), e)).eventually (hφ e he),
    hadd.eventually (hφ e he)] with z h₁ h₂ hz hzv
  rw [h₂ hzv, h₁ hz]

namespace TauCeti

section Group

variable {E H M : Type*} [AddGroup E] [Group H] [DistribMulAction H E] [Zero M]

/-- The extension on the cosets of a subgroup `U`: if `φ` vanishes off `C ∩ Q`, is constant on the
intersection of `Q` with each coset of an `H`-stable subgroup `U`, and is `H`-invariant where it
does not vanish, then `φ` agrees on `Q` with a function that is invariant under translation by `U`
and under `H`, and is supported in `C + U`. -/
private theorem exists_eq_add_smul_eq_eqOn (U : AddSubgroup E)
    (hUH : ∀ (k : H), ∀ u ∈ U, k • u ∈ U) {C Q : Set E} {φ : E → M} (hφ : support φ ⊆ C ∩ Q)
    (hU : ∀ x y, x ∈ Q → y ∈ Q → -x + y ∈ U → φ y = φ x)
    (hφH : ∀ (k : H) x, φ x ≠ 0 → φ (k • x) = φ x) :
    ∃ Φ : E → M, (∀ u ∈ U, ∀ x, Φ (x + u) = Φ x) ∧ (∀ (k : H) x, Φ (k • x) = Φ x) ∧
      EqOn Φ φ Q ∧ support Φ ⊆ C + U := by
  classical
  -- the value on a coset is the value of `φ` at any of its points in `Q`
  let F : E ⧸ U → M := fun c => if h : ∃ y ∈ Q, (y : E ⧸ U) = c then φ h.choose else 0
  have hF (y : E) (hy : y ∈ Q) : F y = φ y := by
    have h : ∃ y' ∈ Q, (y' : E ⧸ U) = y := ⟨y, hy, rfl⟩
    simp only [F, dite_eq_left h]
    exact (hU _ _ h.choose_spec.1 hy (QuotientAddGroup.eq.1 h.choose_spec.2)).symm
  have hF0 (c : E ⧸ U) (hc : F c ≠ 0) : ∃ y, φ y ≠ 0 ∧ (y : E ⧸ U) = c := by
    by_cases h : ∃ y ∈ Q, (y : E ⧸ U) = c
    · simp only [F, dite_eq_left h] at hc
      exact ⟨_, hc, h.choose_spec.2⟩
    · simp [F, dite_eq_right h] at hc
  -- `F` is `H`-invariant at the cosets where it does not vanish
  have hFH (k : H) (x : E) (hx : F x ≠ 0) : F (k • x : E) = F x := by
    obtain ⟨y, hy, hyx⟩ := hF0 _ hx
    have hky : φ (k • y) = φ y := hφH k y hy
    have hkyx : ((k • x : E) : E ⧸ U) = (k • y : E) := by
      rw [QuotientAddGroup.eq, ← smul_neg, ← smul_add]
      exact hUH k _ (QuotientAddGroup.eq.1 hyx.symm)
    have hkyQ : k • y ∈ Q := (hφ (by rwa [mem_support, hky])).2
    rw [hkyx, ← hyx, hF _ hkyQ, hF _ (hφ hy).2, hky]
  refine ⟨fun x => F x, fun u hu x => ?_, fun k x => ?_, fun y hy => hF y hy, fun x hx => ?_⟩
  · simp only [QuotientAddGroup.mk_add_of_mem x hu]
  · dsimp only
    by_cases hx : F x = 0
    · by_cases hkx : F (k • x : E) = 0
      · rw [hx, hkx]
      · simpa using (hFH k⁻¹ (k • x) hkx).symm
    · exact hFH k x hx
  · obtain ⟨y, hy, hyx⟩ := hF0 _ hx
    exact ⟨y, (hφ hy).1, -y + x, QuotientAddGroup.eq.1 hyx, add_neg_cancel_left y x⟩

variable [TopologicalSpace E] [ContinuousAdd E]

/-- **Invariant locally constant extension.** Let `E` be a topological additive group in which
every neighbourhood of `0` contains a compact open subgroup stable under the group `H`. Let
`C, Q ⊆ E` with `C` compact, and let `φ` vanish off `C ∩ Q`, be locally constant along `Q` at the
points of `C` (for `e ∈ C`, `φ x = φ e` for all `x ∈ Q` near `e`), and satisfy `φ (k • x) = φ x`
for `k ∈ H` wherever `φ x ≠ 0`. Then `φ` agrees on `Q` with a compactly supported function `Φ`
such that `Φ (x + v) = Φ x` for all `x` and all `v` near `0`, and `Φ (k • x) = Φ x` for `k ∈ H`. -/
theorem exists_hasCompactSupport_smul_eq_eqOn
    (hE : ∀ W ∈ 𝓝 (0 : E), ∃ U : AddSubgroup E, IsOpen (U : Set E) ∧ IsCompact (U : Set E) ∧
      (∀ (k : H), ∀ u ∈ U, k • u ∈ U) ∧ (U : Set E) ⊆ W)
    {C Q : Set E} (hC : IsCompact C) {φ : E → M} (hφ : support φ ⊆ C ∩ Q)
    (hφc : ∀ e ∈ C, ∀ᶠ x in 𝓝 e, x ∈ Q → φ x = φ e)
    (hφH : ∀ (k : H) x, φ x ≠ 0 → φ (k • x) = φ x) :
    ∃ Φ : E → M, HasCompactSupport Φ ∧ (∀ᶠ v in 𝓝 0, ∀ x, Φ (x + v) = Φ x) ∧
      (∀ (k : H) x, Φ (k • x) = Φ x) ∧ EqOn Φ φ Q := by
  obtain ⟨U, hUo, hUc, hUH, hUW⟩ := hE _ (hC.eventually_forall_add_eq hφc)
  -- `φ` is constant on the intersection of `Q` with each coset of `U`
  have hU (x y : E) (hx : x ∈ Q) (hy : y ∈ Q) (hxy : -x + y ∈ U) : φ y = φ x := by
    by_cases h : φ x = 0
    · by_cases h' : φ y = 0
      · rw [h, h']
      · simpa using (hUW (U.neg_mem hxy) y (hφ h').1 hy (by simpa using hx)).symm
    · simpa using hUW hxy x (hφ h).1 hx (by simpa using hy)
  obtain ⟨Φ, hΦU, hΦH, hΦφ, hΦs⟩ := exists_eq_add_smul_eq_eqOn U hUH hφ hU hφH
  have hU0 : (U : Set E) ∈ 𝓝 0 := hUo.mem_nhds U.zero_mem
  -- `Φ` is constant on the open cosets of `U`, so locally constant
  have hΦl : IsLocallyConstant Φ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have hx : Tendsto (fun y => -x + y) (𝓝 x) (𝓝 0) :=
      (by fun_prop : Continuous fun y => -x + y).tendsto' _ _ (neg_add_cancel x)
    filter_upwards [hx hU0] with y hy
    simpa using hΦU _ hy x
  exact ⟨Φ, hΦl.hasCompactSupport_of_support_subset (hC.add hUc) hΦs,
    mem_of_superset hU0 fun v hv x => hΦU v hv x, hΦH, hΦφ⟩

end Group

open Matrix in
/-- **Invariant locally constant extension on `Aⁿ`.** Let `A` be a commutative topological ring
with a compact open subring `O` and a topologically nilpotent unit `ϖ`, and let `H` be a group of
invertible matrices with entries in `O`. Let `C, Q ⊆ Aⁿ` with `C` compact, and let `φ` vanish off
`C ∩ Q`, be locally constant along `Q` at the points of `C` (for `e ∈ C`, `φ x = φ e` for all
`x ∈ Q` near `e`), and satisfy `φ (k x) = φ x` for `k ∈ H` wherever `φ x ≠ 0`. Then `φ` agrees on
`Q` with a compactly supported function `Φ` such that `Φ (x + v) = Φ x` for all `x` and all `v`
near `0`, and `Φ (k x) = Φ x` for `k ∈ H`. -/
theorem exists_hasCompactSupport_mulVec_eq_eqOn {A ι M : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [Fintype ι] [DecidableEq ι] [Zero M] {O : Subring A}
    (hOo : IsOpen (O : Set A))
    (hOc : IsCompact (O : Set A)) {ϖ : Aˣ} (hϖ : IsTopologicallyNilpotent (ϖ : A))
    {H : Subgroup (GL ι A)} (hH : ∀ k ∈ H, ∀ i j, (k : Matrix ι ι A) i j ∈ O)
    {C Q : Set (ι → A)} (hC : IsCompact C) {φ : (ι → A) → M} (hφ : support φ ⊆ C ∩ Q)
    (hφc : ∀ e ∈ C, ∀ᶠ x in 𝓝 e, x ∈ Q → φ x = φ e)
    (hφH : ∀ k ∈ H, ∀ x, φ x ≠ 0 → φ ((k : Matrix ι ι A) *ᵥ x) = φ x) :
    ∃ Φ : (ι → A) → M, HasCompactSupport Φ ∧ (∀ᶠ v in 𝓝 0, ∀ x, Φ (x + v) = Φ x) ∧
      (∀ k ∈ H, ∀ x, Φ ((k : Matrix ι ι A) *ᵥ x) = Φ x) ∧ EqOn Φ φ Q := by
  -- an element of `H` acts on `Aⁿ` through its matrix
  have hsmul (k : H) (x : ι → A) : k • x = ((k : GL ι A) : Matrix ι ι A) *ᵥ x := by
    rw [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
  -- the lattices `ϖ^n Oⁿ` are compact open, `H`-stable and arbitrarily small
  have hE (W : Set (ι → A)) (hW : W ∈ 𝓝 0) : ∃ U : AddSubgroup (ι → A),
      IsOpen (U : Set (ι → A)) ∧ IsCompact (U : Set (ι → A)) ∧
        (∀ (k : H), ∀ u ∈ U, k • u ∈ U) ∧ (U : Set (ι → A)) ⊆ W := by
    obtain ⟨n, hn⟩ := O.exists_latticeMultiple_pow_subset hOc hϖ hW
    refine ⟨O.latticeMultiple (ϖ ^ n), O.isOpen_latticeMultiple hOo _,
      O.isCompact_latticeMultiple hOc _, fun k u hu => ?_, hn⟩
    rw [hsmul]
    refine O.mulVec_mem_latticeMultiple (fun i j => ?_) hu
    rw [mul_right_comm, Units.inv_mul, one_mul]
    exact hH k k.property i j
  obtain ⟨Φ, hΦc, hΦt, hΦH, hΦφ⟩ := exists_hasCompactSupport_smul_eq_eqOn hE hC hφ hφc
    fun k x hx => by simpa [hsmul] using hφH k k.property x hx
  exact ⟨Φ, hΦc, hΦt, fun k hk x => by simpa [hsmul] using hΦH ⟨k, hk⟩ x, hΦφ⟩

end TauCeti
