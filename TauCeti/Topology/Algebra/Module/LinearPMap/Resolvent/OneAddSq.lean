/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.DomainPow

/-!
# The bounded inverse of `1 + A²`

For a partial linear map `A` on a complex topological vector space whose resolvent set contains
`i` and `-i`, the factorization `1 + A² = (-i - A)(i - A)` shows that the composite of
resolvents

`(1 + A²)⁻¹ = R(-i) R(i)`

is a continuous linear inverse of `1 + A²`, defined on the iterated domain `D(A²)`. This is the
operator `LinearPMap.invOneAddSq`. It inverts `1 + A²` on both sides and is injective.

For an arbitrary `A` the resolvents vanish off the resolvent set, so `invOneAddSq` is `0` unless
both `i` and `-i` are resolvent points. With this convention it always maps every vector into
`D(A²)` and commutes with `A`, and it is a compact operator whenever `A` has compact resolvent.

For a self-adjoint operator on a Hilbert space, `±i` always lie in the resolvent set and
`(1 + A²)⁻¹` is the positive operator `R(i)* R(i)`; the spectral consequences are developed in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent`. Here we also record the
algebraic facts behind them: an eigenvector of `(1 + A²)⁻¹` for a nonzero eigenvalue lies in
every iterated domain `D(Aⁿ)`, `A` preserves each eigenspace of `(1 + A²)⁻¹`, and an eigenvector
of `A` for the eigenvalue `c` is an eigenvector of `(1 + A²)⁻¹` for `(1 + c²)⁻¹`.

## Main definitions

* `LinearPMap.invOneAddSq`: the operator `(1 + A²)⁻¹ = R(-i) R(i)`.

## Main results

* `LinearPMap.invOneAddSq_add_apply_apply`, `LinearPMap.invOneAddSq_apply_add_apply`:
  `(1 + A²)⁻¹` is a two-sided inverse of `1 + A²`.
* `LinearPMap.HasCompactResolvent.isCompactOperator_invOneAddSq`: for an operator with compact
  resolvent, `(1 + A²)⁻¹` is compact.
* `LinearPMap.HasCompactResolvent.finiteDimensional_eigenspace_invOneAddSq`: for compact
  resolvent on a Hausdorff space, the eigenspaces of `(1 + A²)⁻¹` for nonzero eigenvalues are
  finite-dimensional.
* `LinearPMap.eigenspace_invOneAddSq_le_domainPow`: eigenvectors of `(1 + A²)⁻¹` for nonzero
  eigenvalues lie in every `D(Aⁿ)`.
* `LinearPMap.apply_mem_eigenspace_invOneAddSq`: `A` preserves the eigenspaces of `(1 + A²)⁻¹`.
* `LinearPMap.eigenspace_invOneAddSq_zero_eq_bot`: `(1 + A²)⁻¹` has trivial kernel.
* `LinearPMap.invOneAddSq_apply_of_apply_eq_smul`: `(1 + A²)⁻¹ x = (1 + c²)⁻¹ x` when `A x = c x`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.14.
* A. Connes, *Noncommutative Geometry*, Chapter IV, §2.
-/

public section

noncomputable section

open Complex Module End

namespace LinearPMap

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [Module ℂ X] {A : X →ₗ.[ℂ] X}

variable (A) in
/-- The bounded inverse `(1 + A²)⁻¹ = R(-i) R(i)` of `1 + A²`, for a partial linear map `A`
whose resolvent set contains `±i`; this holds for every self-adjoint operator on a Hilbert space.
If either `i` or `-i` lies outside the resolvent set, the corresponding resolvent vanishes and
`A.invOneAddSq` is `0` (`LinearPMap.invOneAddSq_of_I_notMem_continuousResolventSet`,
`LinearPMap.invOneAddSq_of_neg_I_notMem_continuousResolventSet`). -/
def invOneAddSq : X →L[ℂ] X :=
  A.resolvent (-I) ∘L A.resolvent I

theorem invOneAddSq_def : A.invOneAddSq = A.resolvent (-I) ∘L A.resolvent I := (rfl)

theorem invOneAddSq_apply (y : X) : A.invOneAddSq y = A.resolvent (-I) (A.resolvent I y) := (rfl)

/-- If `i` is not a resolvent point, `A.invOneAddSq` is `0`. -/
@[simp]
theorem invOneAddSq_of_I_notMem_continuousResolventSet (h : I ∉ A.continuousResolventSet) :
    A.invOneAddSq = 0 := by
  rw [invOneAddSq_def, resolvent_of_notMem_continuousResolventSet h, ContinuousLinearMap.comp_zero]

/-- If `-i` is not a resolvent point, `A.invOneAddSq` is `0`. -/
@[simp]
theorem invOneAddSq_of_neg_I_notMem_continuousResolventSet (h : -I ∉ A.continuousResolventSet) :
    A.invOneAddSq = 0 := by
  rw [invOneAddSq_def, resolvent_of_notMem_continuousResolventSet h, ContinuousLinearMap.zero_comp]

/-- The two resolvents defining `(1 + A²)⁻¹` commute: `(1 + A²)⁻¹ = R(i) R(-i)`. -/
theorem invOneAddSq_eq_resolvent_I_comp : A.invOneAddSq = A.resolvent I ∘L A.resolvent (-I) := by
  rw [invOneAddSq_def, A.resolvent_comm]

/-- `(1 + A²)⁻¹` maps every vector into the domain of `A`. -/
@[simp]
theorem invOneAddSq_mem_domain (y : X) : A.invOneAddSq y ∈ A.domain := by
  rw [invOneAddSq_apply]
  exact A.resolvent_mem_domain (-I) _

/-- `(1 + A²)⁻¹` maps the iterated domain `D(Aⁿ)` into `D(Aⁿ⁺²)`. -/
theorem invOneAddSq_mem_domainPow_add_two {n : ℕ} {x : X} (hx : x ∈ A.domainPow n) :
    A.invOneAddSq x ∈ A.domainPow (n + 2) := by
  rw [invOneAddSq_apply]
  exact A.resolvent_mem_domainPow_succ (-I) (A.resolvent_mem_domainPow_succ I hx)

/-- `(1 + A²)⁻¹` maps every vector into the iterated domain `D(A²)`. -/
theorem invOneAddSq_mem_domainPow_two (y : X) : A.invOneAddSq y ∈ A.domainPow 2 :=
  A.invOneAddSq_mem_domainPow_add_two (n := 0) (by simp)

/-- `A` maps every value of `(1 + A²)⁻¹` into the domain of `A`. -/
@[simp]
theorem apply_invOneAddSq_mem_domain (y : X) :
    A ⟨A.invOneAddSq y, A.invOneAddSq_mem_domain y⟩ ∈ A.domain := by
  simpa only [domainPow_one] using apply_mem_domainPow (A.invOneAddSq_mem_domainPow_two y)

/-- `(1 + A²)⁻¹` commutes with `A` on its domain. -/
theorem invOneAddSq_apply_comm (x : A.domain) :
    A.invOneAddSq (A x) = A ⟨A.invOneAddSq x, A.invOneAddSq_mem_domain x⟩ := by
  rw [invOneAddSq_apply, A.resolvent_apply_comm I x,
    A.resolvent_apply_comm (-I) ⟨A.resolvent I x, A.resolvent_mem_domain I x⟩]
  exact congrArg A (Subtype.ext (invOneAddSq_apply (A := A) (x : X)).symm)

/-- An eigenvector of `(1 + A²)⁻¹` for a nonzero eigenvalue lies in every iterated domain
`D(Aⁿ)`. -/
theorem eigenspace_invOneAddSq_le_domainPow {μ : ℂ} (hμ : μ ≠ 0) (n : ℕ) :
    eigenspace (A.invOneAddSq : End ℂ X) μ ≤ A.domainPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    -- `x` is a multiple of its image under `(1 + A²)⁻¹`, which raises the order by two.
    have hKx : A.invOneAddSq x = μ • x := by
      simpa only [ContinuousLinearMap.coe_coe] using mem_eigenspace_iff.mp hx
    have hx' : x = μ⁻¹ • A.invOneAddSq x := by rw [hKx, inv_smul_smul₀ hμ]
    rw [hx']
    exact Submodule.smul_mem _ _
      (domainPow_succ_le A _ (A.invOneAddSq_mem_domainPow_add_two (ih hx)))

/-- `A` preserves each eigenspace of `(1 + A²)⁻¹`. -/
theorem apply_mem_eigenspace_invOneAddSq {μ : ℂ} (x : A.domain)
    (hx : (x : X) ∈ eigenspace (A.invOneAddSq : End ℂ X) μ) :
    A x ∈ eigenspace (A.invOneAddSq : End ℂ X) μ := by
  have hKx : A.invOneAddSq x = μ • (x : X) := by
    simpa only [ContinuousLinearMap.coe_coe] using mem_eigenspace_iff.mp hx
  have hK : (⟨A.invOneAddSq x, A.invOneAddSq_mem_domain x⟩ : A.domain) = μ • x :=
    Subtype.ext hKx
  rw [mem_eigenspace_iff, ContinuousLinearMap.coe_coe, A.invOneAddSq_apply_comm, hK,
    map_smul]

/-- For an operator with compact resolvent, `(1 + A²)⁻¹ = R(-i) R(i)` is a compact operator. This
needs no hypothesis on `±i`: off the resolvent set the resolvents vanish. -/
theorem HasCompactResolvent.isCompactOperator_invOneAddSq [IsTopologicalAddGroup X]
    [ContinuousConstSMul ℂ X] (h : A.HasCompactResolvent) :
    IsCompactOperator A.invOneAddSq := by
  rw [invOneAddSq_def, ContinuousLinearMap.coe_comp]
  exact (h.isCompactOperator_resolvent I).clm_comp _

/-- For an operator with compact resolvent on a Hausdorff topological vector space, the eigenspaces
of the compact operator `(1 + A²)⁻¹` for nonzero eigenvalues are finite-dimensional. -/
theorem HasCompactResolvent.finiteDimensional_eigenspace_invOneAddSq [T2Space X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] (h : A.HasCompactResolvent) {μ : ℂ}
    (hμ : μ ≠ 0) : FiniteDimensional ℂ (eigenspace (A.invOneAddSq : End ℂ X) μ) :=
  h.isCompactOperator_invOneAddSq.finiteDimensional_eigenspace hμ

variable (hp : I ∈ A.continuousResolventSet) (hm : -I ∈ A.continuousResolventSet)
include hp hm

/-- `(1 + A²)⁻¹` is a right inverse of `1 + A²`: `(1 + A²)⁻¹ y + A (A ((1 + A²)⁻¹ y)) = y`. -/
theorem invOneAddSq_add_apply_apply (y : X) :
    A.invOneAddSq y + A ⟨A ⟨A.invOneAddSq y, A.invOneAddSq_mem_domain y⟩,
      A.apply_invOneAddSq_mem_domain y⟩ = y := by
  set u : A.domain := ⟨A.resolvent I y, A.resolvent_mem_domain I y⟩
  set v : A.domain := ⟨A.invOneAddSq y, A.invOneAddSq_mem_domain y⟩
  have hu : A u = I • (u : X) - y := apply_resolvent hp y
  have hv : A v = -I • (v : X) - u := by
    simpa only [v, u, invOneAddSq_apply] using apply_resolvent hm (A.resolvent I y)
  have hAv : (⟨A v, A.apply_invOneAddSq_mem_domain y⟩ : A.domain) = -I • v - u :=
    Subtype.ext (by simp [hv])
  rw [hAv, map_sub, map_smul, hu, hv]
  simp only [smul_sub, neg_smul, smul_neg, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  abel

/-- `(1 + A²)⁻¹` is a left inverse of `1 + A²` on `D(A²)`: `(1 + A²)⁻¹ (x + A (A x)) = x`. -/
theorem invOneAddSq_apply_add_apply (x : A.domain) (hx : A x ∈ A.domain) :
    A.invOneAddSq (x + A ⟨A x, hx⟩) = x := by
  set w : A.domain := I • x - ⟨A x, hx⟩
  have hw : (x : X) + A ⟨A x, hx⟩ = -I • (w : X) - A w := by
    simp only [w, map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul, smul_sub, smul_smul,
      neg_mul, I_mul_I, neg_neg, one_smul, neg_smul]
    abel
  rw [A.invOneAddSq_eq_resolvent_I_comp, ContinuousLinearMap.comp_apply, hw,
    resolvent_smul_sub_apply hm w]
  exact resolvent_smul_sub_apply hp x

/-- `(1 + A²)⁻¹` is injective. -/
theorem invOneAddSq_injective : Function.Injective A.invOneAddSq := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  have h0 : (⟨A.invOneAddSq y, A.invOneAddSq_mem_domain y⟩ : A.domain) = 0 := Subtype.ext hy
  have h0' : (⟨A ⟨A.invOneAddSq y, A.invOneAddSq_mem_domain y⟩,
      A.apply_invOneAddSq_mem_domain y⟩ : A.domain) = 0 :=
    Subtype.ext ((congrArg A h0).trans A.map_zero)
  rw [← invOneAddSq_add_apply_apply hp hm y, h0', A.map_zero, hy, add_zero]

/-- The eigenspace of `(1 + A²)⁻¹` for the eigenvalue `0`, its kernel, is trivial. -/
theorem eigenspace_invOneAddSq_zero_eq_bot : eigenspace (A.invOneAddSq : End ℂ X) 0 = ⊥ := by
  rw [eigenspace_zero, LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe]
  exact invOneAddSq_injective hp hm

/-- `(1 + A²)⁻¹` acts on an eigenvector of `A` for the eigenvalue `c` as multiplication by
`(1 + c²)⁻¹`. For `c = ±i` both sides vanish: `±i` lies in the resolvent set, so `A` has no
nonzero eigenvector for it. -/
theorem invOneAddSq_apply_of_apply_eq_smul {c : ℂ} (x : A.domain) (h : A x = c • (x : X)) :
    A.invOneAddSq x = (1 + c ^ 2)⁻¹ • (x : X) := by
  have hAx : A x ∈ A.domain := h ▸ A.domain.smul_mem c x.property
  have hAx' : (⟨A x, hAx⟩ : A.domain) = c • x := Subtype.ext h
  have hAAx : A ⟨A x, hAx⟩ = c ^ 2 • (x : X) := by
    rw [hAx', map_smul, h, smul_smul, sq]
  have hsum : (x : X) + c ^ 2 • (x : X) = (1 + c ^ 2) • (x : X) := by
    rw [add_smul, one_smul]
  have key := invOneAddSq_apply_add_apply hp hm x hAx
  rw [hAAx, hsum, ContinuousLinearMap.map_smul] at key
  rcases eq_or_ne (1 + c ^ 2) 0 with hc | hc
  · rw [hc, zero_smul] at key
    simp [← key]
  · exact (eq_inv_smul_iff₀ hc).2 key

end LinearPMap
