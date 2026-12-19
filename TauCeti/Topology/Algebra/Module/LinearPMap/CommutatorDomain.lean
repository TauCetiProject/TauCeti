/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Topology.Algebra.Module.LinearPMap.Sylvester
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The commutator derivation of a partial linear map

Let `A` be a partial linear map on a topological module `E`, typically an unbounded operator such
as the modulus `|D|` of the Dirac operator of a spectral triple. A bounded operator `T` lies in the
**domain of the commutator derivation** `δ_A = [A, ·]` when it maps the domain of `A` into itself
and `A T - T A`, defined there, extends to a bounded operator `δ_A(T)`; that is, when the
domain-aware Sylvester equation `A T - T A = C` (`LinearPMap.SylvesterEquation`) has a bounded
solution `C`. These operators form a unital subalgebra `LinearPMap.commutatorDomain A` of the
bounded operators, by the Leibniz rule for Sylvester equations.

Iterating, `LinearPMap.iterCommutatorDomain A k` is the subalgebra of operators `T` whose
commutator with `A` extends to a bounded operator in `LinearPMap.iterCommutatorDomain A (k - 1)`;
for densely defined `A` these are the `T` such that `T, δ_A(T), …, δ_A^(k-1)(T)` all lie in the
domain of `δ_A` (`LinearPMap.mem_iterCommutatorDomain_iff`). The **smooth domain**
`LinearPMap.smoothCommutatorDomain A` is their intersection. These are the domains of the
regularity conditions on spectral triples, which ask `π(a)` and `[D, π(a)]` to lie in the smooth
domain of `δ_{|D|}`.

When the domain of `A` is dense in a Hausdorff space the extension is unique, and
`LinearPMap.commutator A T` is that extension, set to `0` outside the domain. It is additive, kills
the scalars, and satisfies the Leibniz rule `δ(S T) = δ(S) T + S δ(T)`
(`LinearPMap.commutator_mul`); for an invertible `T` in its domain whose inverse is too,
`δ(T⁻¹) = -T⁻¹ δ(T) T⁻¹` (`LinearPMap.commutator_units_inv`). For a closed, densely defined
operator `A` on a Hausdorff space the derivation is closed: the graph of `δ_A` is closed in the
product of the operator topologies (`LinearPMap.isClosed_setOf_commutator`). For a closed, densely
defined operator `A` on a Banach space, closedness gives the Neumann series step of
inverse-closedness: if `T` lies in the domain and `‖T‖ < 1`, then so does `(1 - T)⁻¹ = ∑ Tⁿ`
(`LinearPMap.tsum_pow_mem_commutatorDomain`), since `‖δ_A(Tⁿ⁺¹)‖ ≤ (n + 1) ‖T‖ⁿ ‖δ_A T‖`
(`LinearPMap.norm_commutator_pow_succ_le`). For self-adjoint operators on Hilbert spaces the
adjoint and inverse rules are in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.CommutatorDomain`.

## Main definitions

* `LinearPMap.commutatorSubalgebra A S`: the operators `T ∈ S` with a bounded commutator
  `[A, T]` lying in `S`.
* `LinearPMap.commutatorDomain A`: the domain of the commutator derivation `δ_A`.
* `LinearPMap.commutator A T`: the bounded extension `δ_A(T)` of `[A, T]`.
* `LinearPMap.iterCommutatorDomain A k`, `LinearPMap.smoothCommutatorDomain A`: the domains of
  the iterates of `δ_A` and their intersection.

## References

* O. Bratteli, D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*,
  Springer (1987), §3.2.4 (closed derivations and the Neumann series argument of
  Proposition 3.2.29).
* A. Connes, H. Moscovici, *The local index formula in noncommutative geometry*, Geom. Funct.
  Anal. 5 (1995), 174–243, §1 (the derivation `δ = [|D|, ·]` and regular spectral triples).
-/

public section

open Filter Topology

namespace LinearPMap

section Algebraic

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
variable (A : E →ₗ.[𝕜] E)

/-! ### The commutator domain relative to a subalgebra -/

/-- The operators `T` of a subalgebra `S` of bounded operators such that `A T - T A` extends from
the domain of `A` to a bounded operator lying in `S`. -/
def commutatorSubalgebra (S : Subalgebra 𝕜 (E →L[𝕜] E)) : Subalgebra 𝕜 (E →L[𝕜] E) where
  carrier := {T | T ∈ S ∧ ∃ C ∈ S, SylvesterEquation A A T C}
  mul_mem' := fun ⟨hX, C, hC, h⟩ ⟨hY, D, hD, h'⟩ ↦
    ⟨mul_mem hX hY, _, add_mem (mul_mem hC hY) (mul_mem hX hD), h.mul h'⟩
  add_mem' := fun ⟨hX, C, hC, h⟩ ⟨hY, D, hD, h'⟩ ↦ ⟨add_mem hX hY, _, add_mem hC hD, h.add h'⟩
  algebraMap_mem' c := ⟨S.algebraMap_mem c, 0, zero_mem S, by
    simpa [Algebra.algebraMap_eq_smul_one] using (SylvesterEquation.one A).smul c⟩

variable {A}

@[simp]
theorem mem_commutatorSubalgebra_iff {S : Subalgebra 𝕜 (E →L[𝕜] E)} {T : E →L[𝕜] E} :
    T ∈ A.commutatorSubalgebra S ↔ T ∈ S ∧ ∃ C ∈ S, SylvesterEquation A A T C :=
  Iff.rfl

variable (A)

theorem commutatorSubalgebra_le (S : Subalgebra 𝕜 (E →L[𝕜] E)) : A.commutatorSubalgebra S ≤ S :=
  fun _ hT ↦ hT.1

theorem commutatorSubalgebra_mono : Monotone A.commutatorSubalgebra :=
  fun _ _ hST _ ⟨hT, C, hC, h⟩ ↦ ⟨hST hT, C, hST hC, h⟩

/-! ### The commutator domain and the commutator derivation -/

/-- The **domain of the commutator derivation** `δ_A = [A, ·]`: the bounded operators `T` that map
the domain of `A` into itself and for which `A T - T A` extends to a bounded operator. -/
def commutatorDomain : Subalgebra 𝕜 (E →L[𝕜] E) :=
  A.commutatorSubalgebra ⊤

variable {A}

@[simp]
theorem mem_commutatorDomain_iff {T : E →L[𝕜] E} :
    T ∈ A.commutatorDomain ↔ ∃ C, SylvesterEquation A A T C := by
  simp [commutatorDomain, mem_commutatorSubalgebra_iff]

theorem SylvesterEquation.mem_commutatorDomain {T C : E →L[𝕜] E}
    (h : SylvesterEquation A A T C) : T ∈ A.commutatorDomain :=
  mem_commutatorDomain_iff.2 ⟨C, h⟩

variable (A) in
open Classical in
/-- The **commutator derivation** `δ_A(T)`: a bounded extension of `A T - T A` from the domain
of `A`, when `T` lies in `A.commutatorDomain`, and `0` otherwise. When the domain of `A` is dense
the extension is unique (`LinearPMap.SylvesterEquation.commutator_eq`). -/
noncomputable def commutator (T : E →L[𝕜] E) : E →L[𝕜] E :=
  if h : ∃ C, SylvesterEquation A A T C then h.choose else 0

theorem sylvesterEquation_commutator {T : E →L[𝕜] E} (hT : T ∈ A.commutatorDomain) :
    SylvesterEquation A A T (A.commutator T) := by
  rw [commutator]
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (mem_commutatorDomain_iff.1 hT) h

theorem commutator_of_notMem {T : E →L[𝕜] E} (hT : T ∉ A.commutatorDomain) :
    A.commutator T = 0 := by
  rw [commutator]
  split_ifs with h
  · exact absurd (mem_commutatorDomain_iff.2 h) hT
  · rfl

section Dense

variable [T2Space E]

/-- **Uniqueness of the commutator.** When the domain of `A` is dense, every bounded extension of
`A T - T A` is `δ_A(T)`. -/
theorem SylvesterEquation.commutator_eq (hA : Dense (A.domain : Set E)) {T C : E →L[𝕜] E}
    (h : SylvesterEquation A A T C) : A.commutator T = C :=
  (sylvesterEquation_commutator h.mem_commutatorDomain).eq_of_dense h hA

theorem sylvesterEquation_iff_commutator_eq (hA : Dense (A.domain : Set E)) {T C : E →L[𝕜] E} :
    SylvesterEquation A A T C ↔ T ∈ A.commutatorDomain ∧ A.commutator T = C :=
  ⟨fun h ↦ ⟨h.mem_commutatorDomain, h.commutator_eq hA⟩,
    fun ⟨hT, hC⟩ ↦ hC ▸ sylvesterEquation_commutator hT⟩

theorem mem_commutatorSubalgebra_iff_of_dense (hA : Dense (A.domain : Set E))
    {S : Subalgebra 𝕜 (E →L[𝕜] E)} {T : E →L[𝕜] E} :
    T ∈ A.commutatorSubalgebra S ↔ T ∈ S ∧ T ∈ A.commutatorDomain ∧ A.commutator T ∈ S := by
  refine ⟨fun ⟨hT, C, hC, h⟩ ↦ ⟨hT, h.mem_commutatorDomain, h.commutator_eq hA ▸ hC⟩,
    fun ⟨hT, hd, hc⟩ ↦ ⟨hT, _, hc, sylvesterEquation_commutator hd⟩⟩

@[simp]
theorem commutator_zero (hA : Dense (A.domain : Set E)) : A.commutator 0 = 0 :=
  (SylvesterEquation.zero A A).commutator_eq hA

@[simp]
theorem commutator_one (hA : Dense (A.domain : Set E)) : A.commutator 1 = 0 :=
  (SylvesterEquation.one A).commutator_eq hA

@[simp]
theorem commutator_algebraMap (hA : Dense (A.domain : Set E)) (c : 𝕜) :
    A.commutator (algebraMap 𝕜 (E →L[𝕜] E) c) = 0 := by
  have h := (SylvesterEquation.one A).smul c
  rw [smul_zero, ← Algebra.algebraMap_eq_smul_one] at h
  exact h.commutator_eq hA

theorem commutator_add (hA : Dense (A.domain : Set E)) {S T : E →L[𝕜] E}
    (hS : S ∈ A.commutatorDomain) (hT : T ∈ A.commutatorDomain) :
    A.commutator (S + T) = A.commutator S + A.commutator T :=
  ((sylvesterEquation_commutator hS).add (sylvesterEquation_commutator hT)).commutator_eq hA

theorem commutator_smul (hA : Dense (A.domain : Set E)) (c : 𝕜) {T : E →L[𝕜] E}
    (hT : T ∈ A.commutatorDomain) : A.commutator (c • T) = c • A.commutator T :=
  ((sylvesterEquation_commutator hT).smul c).commutator_eq hA

/-- `δ_A(-T) = -δ_A(T)`; both sides vanish when `T` is outside the domain. -/
@[simp]
theorem commutator_neg (hA : Dense (A.domain : Set E)) (T : E →L[𝕜] E) :
    A.commutator (-T) = -A.commutator T := by
  by_cases hT : T ∈ A.commutatorDomain
  · exact (sylvesterEquation_commutator hT).neg.commutator_eq hA
  · rw [commutator_of_notMem hT, commutator_of_notMem fun h ↦ hT (by simpa using neg_mem h),
      neg_zero]

theorem commutator_sub (hA : Dense (A.domain : Set E)) {S T : E →L[𝕜] E}
    (hS : S ∈ A.commutatorDomain) (hT : T ∈ A.commutatorDomain) :
    A.commutator (S - T) = A.commutator S - A.commutator T :=
  ((sylvesterEquation_commutator hS).sub (sylvesterEquation_commutator hT)).commutator_eq hA

/-- **Leibniz rule** `δ_A(S T) = δ_A(S) T + S δ_A(T)`. -/
theorem commutator_mul (hA : Dense (A.domain : Set E)) {S T : E →L[𝕜] E}
    (hS : S ∈ A.commutatorDomain) (hT : T ∈ A.commutatorDomain) :
    A.commutator (S * T) = A.commutator S * T + S * A.commutator T :=
  ((sylvesterEquation_commutator hS).mul (sylvesterEquation_commutator hT)).commutator_eq hA

/-- The derivative of an inverse: if an invertible `u` and its inverse lie in the domain of `δ_A`,
then `δ_A(u⁻¹) = -u⁻¹ δ_A(u) u⁻¹`. -/
theorem commutator_units_inv (hA : Dense (A.domain : Set E)) (u : (E →L[𝕜] E)ˣ)
    (hu : (u : E →L[𝕜] E) ∈ A.commutatorDomain)
    (hu' : ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) ∈ A.commutatorDomain) :
    A.commutator ↑u⁻¹ = -(↑u⁻¹ * A.commutator ↑u * ↑u⁻¹) := by
  have h := commutator_mul hA hu' hu
  rw [Units.inv_mul, commutator_one hA] at h
  calc A.commutator ↑u⁻¹ = (A.commutator ↑u⁻¹ * ↑u + ↑u⁻¹ * A.commutator ↑u) * ↑u⁻¹ -
        ↑u⁻¹ * A.commutator ↑u * ↑u⁻¹ := by
        rw [add_mul, mul_assoc (A.commutator _), Units.mul_inv, mul_one, add_sub_cancel_right]
    _ = -(↑u⁻¹ * A.commutator ↑u * ↑u⁻¹) := by rw [← h, zero_mul, zero_sub]

end Dense

/-! ### Iterated commutator domains -/

variable (A) in
/-- The domain of the `k`-th iterate of the commutator derivation, defined recursively: every
operator for `k = 0`, and for `k + 1` the operators of the `k`-th domain whose commutator with `A`
extends to a bounded operator in the `k`-th domain. For densely defined `A` these are the `T` such
that `T, δ_A(T), …, δ_A^(k-1)(T)` all lie in the domain of `δ_A`
(`LinearPMap.mem_iterCommutatorDomain_iff`). -/
def iterCommutatorDomain (k : ℕ) : Subalgebra 𝕜 (E →L[𝕜] E) :=
  A.commutatorSubalgebra^[k] ⊤

@[simp]
theorem iterCommutatorDomain_zero : A.iterCommutatorDomain 0 = ⊤ := by
  rw [iterCommutatorDomain, Function.iterate_zero_apply]

theorem iterCommutatorDomain_succ (k : ℕ) :
    A.iterCommutatorDomain (k + 1) = A.commutatorSubalgebra (A.iterCommutatorDomain k) := by
  rw [iterCommutatorDomain, iterCommutatorDomain, Function.iterate_succ_apply']

@[simp]
theorem iterCommutatorDomain_one : A.iterCommutatorDomain 1 = A.commutatorDomain := by
  rw [iterCommutatorDomain, Function.iterate_one, commutatorDomain]

theorem iterCommutatorDomain_antitone : Antitone A.iterCommutatorDomain :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [iterCommutatorDomain_succ]
    exact commutatorSubalgebra_le A _

theorem iterCommutatorDomain_le_commutatorDomain {k : ℕ} (hk : 1 ≤ k) :
    A.iterCommutatorDomain k ≤ A.commutatorDomain :=
  iterCommutatorDomain_one (A := A) ▸ iterCommutatorDomain_antitone hk

/-! ### The smooth domain -/

variable (A) in
/-- The **smooth domain** of the commutator derivation: the intersection of the domains of its
iterates. For densely defined `A` these are the operators `T` such that every iterate `δ_A^j(T)`
lies in the domain of `δ_A` (`LinearPMap.mem_smoothCommutatorDomain_iff_forall_iterate`). -/
def smoothCommutatorDomain : Subalgebra 𝕜 (E →L[𝕜] E) :=
  ⨅ k, A.iterCommutatorDomain k

@[simp]
theorem mem_smoothCommutatorDomain_iff {T : E →L[𝕜] E} :
    T ∈ A.smoothCommutatorDomain ↔ ∀ k, T ∈ A.iterCommutatorDomain k :=
  Algebra.mem_iInf

theorem smoothCommutatorDomain_le_iterCommutatorDomain (k : ℕ) :
    A.smoothCommutatorDomain ≤ A.iterCommutatorDomain k :=
  iInf_le _ k

variable [T2Space E]

theorem mem_iterCommutatorDomain_succ_iff (hA : Dense (A.domain : Set E)) {k : ℕ}
    {T : E →L[𝕜] E} :
    T ∈ A.iterCommutatorDomain (k + 1) ↔
      T ∈ A.iterCommutatorDomain k ∧ T ∈ A.commutatorDomain ∧
        A.commutator T ∈ A.iterCommutatorDomain k := by
  rw [iterCommutatorDomain_succ, mem_commutatorSubalgebra_iff_of_dense hA]

theorem commutator_mem_iterCommutatorDomain (hA : Dense (A.domain : Set E)) {k : ℕ}
    {T : E →L[𝕜] E} (hT : T ∈ A.iterCommutatorDomain (k + 1)) :
    A.commutator T ∈ A.iterCommutatorDomain k :=
  ((mem_iterCommutatorDomain_succ_iff hA).1 hT).2.2

/-- An operator lies in the domain of the `k`-th iterate of `δ_A` exactly when
`δ_A^j(T)` lies in the domain of `δ_A` for every `j < k`. -/
theorem mem_iterCommutatorDomain_iff (hA : Dense (A.domain : Set E)) {k : ℕ} {T : E →L[𝕜] E} :
    T ∈ A.iterCommutatorDomain k ↔ ∀ j < k, A.commutator^[j] T ∈ A.commutatorDomain := by
  induction k generalizing T with
  | zero => simp
  | succ k ih =>
    rw [mem_iterCommutatorDomain_succ_iff hA, ih, ih, Nat.forall_lt_succ_left]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    refine ⟨fun ⟨_, h₀, h⟩ ↦ ⟨h₀, h⟩, fun ⟨h₀, h⟩ ↦ ⟨fun j hj ↦ ?_, h₀, h⟩⟩
    rcases j with _ | j
    · exact h₀
    · simpa only [Function.iterate_succ_apply] using h j (by omega)

/-- For densely defined `A`, `T` lies in the smooth domain of `δ_A` exactly when every iterate
`δ_A^j(T)` lies in the domain of `δ_A`. -/
theorem mem_smoothCommutatorDomain_iff_forall_iterate (hA : Dense (A.domain : Set E))
    {T : E →L[𝕜] E} :
    T ∈ A.smoothCommutatorDomain ↔ ∀ j, A.commutator^[j] T ∈ A.commutatorDomain := by
  simp only [mem_smoothCommutatorDomain_iff, mem_iterCommutatorDomain_iff hA]
  exact ⟨fun h j ↦ h (j + 1) j j.lt_succ_self, fun h _ j _ ↦ h j⟩

/-- The commutator derivation maps the smooth domain into itself. -/
theorem commutator_mem_smoothCommutatorDomain (hA : Dense (A.domain : Set E)) {T : E →L[𝕜] E}
    (hT : T ∈ A.smoothCommutatorDomain) : A.commutator T ∈ A.smoothCommutatorDomain :=
  mem_smoothCommutatorDomain_iff.2 fun k ↦ commutator_mem_iterCommutatorDomain hA
    (mem_smoothCommutatorDomain_iff.1 hT (k + 1))

end Algebraic

/-! ### Closedness -/

section Closed

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] {A : E →ₗ.[𝕜] E}

/-- For a closed, densely defined operator `A`, the commutator derivation `δ_A` is closed: its
graph `{(T, δ_A T)}` over the domain of `δ_A` is closed. -/
theorem isClosed_setOf_commutator (hA : A.IsClosed) (hd : Dense (A.domain : Set E)) :
    _root_.IsClosed {p : (E →L[𝕜] E) × (E →L[𝕜] E) |
      p.1 ∈ A.commutatorDomain ∧ A.commutator p.1 = p.2} := by
  simpa only [sylvesterEquation_iff_commutator_eq hd] using
    isClosed_setOf_sylvesterEquation (B := A) hA

end Closed

/-! ### The Neumann series -/

section Normed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E}

/-- `‖δ_A(Tⁿ⁺¹)‖ ≤ (n + 1) ‖T‖ⁿ ‖δ_A T‖`. -/
theorem norm_commutator_pow_succ_le (hA : Dense (A.domain : Set E)) {T : E →L[𝕜] E}
    (hT : T ∈ A.commutatorDomain) (n : ℕ) :
    ‖A.commutator (T ^ (n + 1))‖ ≤ (n + 1) * ‖T‖ ^ n * ‖A.commutator T‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, commutator_mul hA (pow_mem hT _) hT]
    calc ‖A.commutator (T ^ (n + 1)) * T + T ^ (n + 1) * A.commutator T‖
        ≤ ‖A.commutator (T ^ (n + 1))‖ * ‖T‖ + ‖T‖ ^ (n + 1) * ‖A.commutator T‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _)
            ((norm_mul_le _ _).trans (by gcongr; exact norm_pow_le' _ n.succ_pos)))
      _ ≤ (n + 1) * ‖T‖ ^ n * ‖A.commutator T‖ * ‖T‖ + ‖T‖ ^ (n + 1) * ‖A.commutator T‖ := by
          gcongr
      _ = (↑(n + 1) + 1) * ‖T‖ ^ (n + 1) * ‖A.commutator T‖ := by push_cast; ring

variable [CompleteSpace E]

/-- **Neumann series in the commutator domain.** For a closed, densely defined `A`, if `T` lies in
the domain of `δ_A` and `‖T‖ < 1`, then so does `∑ Tⁿ`, the inverse of `1 - T`. -/
theorem tsum_pow_mem_commutatorDomain (hA : A.IsClosed) (hd : Dense (A.domain : Set E))
    {T : E →L[𝕜] E} (hT : T ∈ A.commutatorDomain) (h : ‖T‖ < 1) :
    ∑' n, T ^ n ∈ A.commutatorDomain := by
  have hδ : Summable fun n ↦ A.commutator (T ^ n) := by
    refine (summable_nat_add_iff 1).1 (Summable.of_norm_bounded
      ((((summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖T‖) (by rwa [norm_norm])).add
        (summable_geometric_of_lt_one (norm_nonneg _) h)).mul_right ‖A.commutator T‖))
      fun n ↦ (norm_commutator_pow_succ_le hd hT n).trans_eq ?_)
    simp only [pow_one]
    ring
  exact ((SylvesterEquation.of_hasSum hA (fun n ↦ sylvesterEquation_commutator (pow_mem hT n))
    (summable_geometric_of_norm_lt_one h).hasSum hδ.hasSum)).mem_commutatorDomain

end Normed

end LinearPMap
