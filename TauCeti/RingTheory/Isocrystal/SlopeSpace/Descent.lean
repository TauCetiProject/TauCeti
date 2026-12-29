/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.RangeSpan
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.ZPow

/-!
# Descent of the slope decomposition to the periodic scalars

Let `L` be a field with an endomorphism `σ` that fixes `π` and preserves a valuation `v` with
`v π` neither `0` nor `1`, and let `Φ : V → V` be a `σ`-semilinear map of `L`-vector spaces, not
necessarily finite-dimensional. Let `K → L` be a ring homomorphism whose image contains the
elements of `L` that are periodic under `σ`. This file shows that if the slope spaces of `Φ` span
`V`, then the vectors `x` with `Φ ^ r x = π ^ c • x` for some `r > 0` and `c ∈ ℤ` span a
`K`-structure on `V`: the scalar extension to `L` of their `K`-span `V₀` is `V`.

In the motivating case `L` is the completed maximal unramified extension of a nonarchimedean local
field, `σ` is its Frobenius, `π` is a uniformizer, and `K` is the maximal unramified extension. Here
the period `r` is allowed to depend on the vector. For a fixed period, see
`LinearMap.decentFiber`.

## Main results

* `LinearMap.mem_span_range_of_iterate_eq`: for a basis `e` of `V` that consists of vectors with
  `Φ ^ r x = π ^ c • x`, for varying `r` and `c`, all such vectors are in the `K`-span of `e`.
* `LinearMap.isBaseChange_span_setOf_iterate_eq`: `L ⊗[K] V₀ ≃ V`.
* `LinearMap.mul_mem_span_setOf_iterate_eq`: if `V` is an algebra and `Φ` is multiplicative, then
  `V₀` is closed under multiplication.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §3.
-/

public section

open Module

namespace LinearMap

variable {L V : Type*} [Field L] [AddCommMonoid V] [Module L V] {σ : L →+* L} {Φ : V →ₛₗ[σ] V}
  {π : L} {K : Type*} [CommSemiring K] [Algebra K L] [Module K V] [IsScalarTower K L V]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- Let `σ` fix `π` and preserve a valuation `v`, with `v π` neither `0` nor `1`, and let every
element of `L` that is periodic under `σ` come from `K`. If each member `e i` of a basis satisfies
`Φ ^ r (e i) = π ^ c • e i` for some `r > 0` and `c`, which may depend on `i`, then every vector `x`
with `Φ ^ r x = π ^ c • x` for some `r > 0` and `c` is in the `K`-span of the basis. -/
theorem mem_span_range_of_iterate_eq (hσπ : σ π = π) (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hK : Function.periodicPts σ ⊆ Set.range (algebraMap K L)) {ι : Type*}
    (e : Basis ι L V) (he : ∀ i, ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] (e i) = π ^ c • e i)
    {r : ℕ} {c : ℤ} {x : V} (hr : 0 < r) (hx : Φ^[r] x = π ^ c • x) :
    x ∈ Submodule.span K (Set.range e) := by
  let := Module.addCommMonoidToAddCommGroup L (M := V)
  choose s a hs hea using he
  -- `N` is a common period of `x` and of the `e i` that occur in it.
  let N := r * ∏ i ∈ (e.repr x).support, s i
  have hN : 0 < N := Nat.mul_pos hr (Finset.prod_pos fun i _ ↦ hs i)
  have hxN : Φ^[N] x = π ^ (c * (∏ i ∈ (e.repr x).support, s i : ℕ)) • x :=
    iterate_mul_apply_eq_zpow_smul hσπ hx _
  have heN (i : ι) (hi : i ∈ (e.repr x).support) :
      Φ^[N] (e i) = π ^ (a i * (N / s i : ℕ)) • e i := by
    have h := iterate_mul_apply_eq_zpow_smul hσπ (hea i) (N / s i)
    rwa [Nat.mul_div_cancel' ((Finset.dvd_prod_of_mem s hi).mul_left r)] at h
  refine (e.mem_span_range_iff_forall_repr_mem x).2 fun i ↦ ?_
  by_cases hi : e.repr x i = 0
  · exact hi ▸ ⟨0, map_zero _⟩
  -- Comparing the coefficients of `e i` in `Φ ^ N x`, the valuation shows that the exponents of `x`
  -- and `e i` agree, so the coefficient is fixed by `σ ^ N`.
  have h := repr_iterate (d := fun j ↦ π ^ (a j * (N / s j : ℕ))) x heN i
  rw [hxN, map_smul, smul_apply, smul_eq_mul] at h
  have hvσ : v (σ^[N] (e.repr x i)) = v (e.repr x i) :=
    v.map_iterate_eq_of_forall_map_eq hv _ _
  have hac := v.eq_of_mul_eq_mul_of_map_eq_zpow ((map_ne_zero v).2 hπ) hvπ hi hvσ
    (map_zpow₀ v π _) (map_zpow₀ v π _) h.symm
  rw [hac, mul_comm] at h
  exact hK (Function.mk_mem_periodicPts hN (mul_right_cancel₀ (zpow_ne_zero _ hπ) h).symm)

/-- **Descent of the slope decomposition to the periodic scalars.** Let `σ` fix `π` and preserve a
valuation `v`, with `v π` neither `0` nor `1`, and let every element of `L` that is periodic under
`σ` come from `K`. If the slope spaces of `Φ` span `V`, then the inclusion into `V` of the `K`-span
`V₀` of the vectors `x` with `Φ ^ r x = π ^ c • x` for some `r > 0` and `c ∈ ℤ` is a base change
from `K` to `L`: the natural map `L ⊗[K] V₀ → V` is an isomorphism. -/
theorem isBaseChange_span_setOf_iterate_eq (hσπ : σ π = π) (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hK : Function.periodicPts σ ⊆ Set.range (algebraMap K L))
    (h : ⨆ q, Φ.slopeSpace π q = ⊤) :
    IsBaseChange L (Submodule.span K
      {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = π ^ c • x}).subtype := by
  let := Module.addCommMonoidToAddCommGroup L (M := V)
  rw [iSup_slopeSpace] at h
  let S : Set V := {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = π ^ c • x}
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent L S
  let e : Basis t L V := .mk hli (by rw [Subtype.range_coe, hspan, h])
  have he (i : t) : e i ∈ S := by simpa [e] using hts i.property
  have hS : Submodule.span K S = Submodule.span K (Set.range e) :=
    le_antisymm (Submodule.span_le.2 fun x ⟨r, c, hr, hx⟩ ↦
      mem_span_range_of_iterate_eq hσπ hv hπ hvπ hK e he hr hx)
      (Submodule.span_mono (Set.range_subset_iff.2 he))
  rw [hS]
  exact e.isBaseChange_span

/-- Let `σ` fix `π ≠ 0`, and let `Φ` be a multiplicative `σ`-semilinear endomorphism of an
`L`-algebra. Then the `K`-span of the vectors `x` with `Φ ^ r x = π ^ c • x` for some `r > 0` and
`c ∈ ℤ` is closed under multiplication. -/
theorem mul_mem_span_setOf_iterate_eq {A K : Type*} [Semiring A] [Algebra L A] [CommSemiring K]
    [Algebra K A] {Φ : A →ₛₗ[σ] A} (hσπ : σ π = π) (hπ : π ≠ 0)
    (hmul : ∀ x y, Φ (x * y) = Φ x * Φ y) {x y : A}
    (hx : x ∈ Submodule.span K {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = π ^ c • x})
    (hy : y ∈ Submodule.span K {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = π ^ c • x}) :
    x * y ∈ Submodule.span K {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = π ^ c • x} := by
  have hxy := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hxy
  refine Submodule.span_mono ?_ hxy
  rintro _ ⟨x, ⟨r, c, hr, hx⟩, y, ⟨s, d, hs, hy⟩, rfl⟩
  -- Pass to the common period `r * s`.
  refine ⟨r * s, c * s + d * r, Nat.mul_pos hr hs, ?_⟩
  have hy' := iterate_mul_apply_eq_zpow_smul hσπ hy r
  rw [mul_comm s] at hy'
  have hiter := iterate_map_mul (⟨Φ, hmul⟩ : A →ₙ* A) (r * s) x y
  exact hiter.trans <| (congrArg₂ (· * ·) (iterate_mul_apply_eq_zpow_smul hσπ hx s) hy').trans <| by
    rw [smul_mul_smul_comm, zpow_add₀ hπ]

end LinearMap
