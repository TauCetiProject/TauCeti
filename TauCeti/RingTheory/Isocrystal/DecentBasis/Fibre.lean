/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import TauCeti.RingTheory.Isocrystal.DecentBasis
public import TauCeti.RingTheory.Isocrystal.StandardBlock

/-!
# The decent fibre of a semilinear map

Let `L` be a field with a ring endomorphism `σ`, let `π ∈ L`, and let `Φ : N →ₛₗ[σ] N` be a
`σ`-semilinear map of `L`-vector spaces. Let `K` be a commutative ring with an algebra map to `L`
and a compatible action on `N`. For `r : ℕ`, the *decent fibre* `Φ.decentFibre K π r` is the
`K`-span of the vectors `x` with `Φ ^ r x = π ^ c • x` for some integer `c`.

In the motivating case `L` is the completion of the maximal unramified extension of `ℚ_p`,
`σ` is its arithmetic Frobenius, `π = p`, and `K = ℚ_{p^r}` is the unramified extension of degree
`r`, the subfield of `L` fixed by `σ ^ r`. For an isocrystal `N` whose slopes have denominators
dividing `r`, a vector with `Φ ^ r x = p ^ c • x` lies in the part of `N` of slope `c / r`, and
the decent fibre is the `ℚ_{p^r}`-vector space `ω_r(N) = ⊕_λ {x ∈ N_λ | Φ ^ r x = p ^ (r λ) • x}`
of Chen. Chen's invariant-line criterion describes the crystalline monodromy group of an
admissible pair `(b, μ)` with `b` decent as the common stabilizer of certain lines in the decent
fibres of the representations of the group.

The normalization by `π ^ c` matters: for the rank-one isocrystal `Φ = p σ` no nonzero vector
satisfies `Φ ^ r x = x`, while the decent fibre is the line `ℚ_{p^r}`.

The main result is the scalar extension isomorphism for a *decent basis*, an `L`-basis `e` of `N`
with `Φ ^ r (e i) = π ^ (a i) • e i`. If `σ` preserves a valuation `v` with `v π ≠ 1` and every
element of `L` fixed by `σ ^ r` comes from `K`, then `e` is a `K`-basis of the decent fibre, so
`L ⊗[K] Φ.decentFibre K π r → N` is an isomorphism. For `N = V ⊗ L` with Frobenius `ρ(b) σ`
and `b` decent of period `r`, a basis of `V ⊗ ℚ_{p^r}` of eigenvectors of the Newton cocharacter
is such a basis, and the result identifies the decent fibre with `V ⊗ ℚ_{p^r}`.

## Main definitions

* `LinearMap.decentFibre K Φ π r`: the `K`-span of the vectors `x` with `Φ ^ r x = π ^ c • x`.
* `LinearMap.decentFibreBasis`: for a decent basis `e` of `N`, the `K`-basis of the decent fibre
  with the same vectors.

## Main results

* `LinearMap.mem_decentFibre_of_iterate_eq`, `LinearMap.decentFibre_le_iff`: introduction and
  elimination for the decent fibre.
* `LinearMap.map_decentFibre_le`: a Frobenius-equivariant linear map sends decent fibres into
  decent fibres.
* `LinearMap.decentFibre_eq_span_range`: the decent fibre is the `K`-span of a decent basis.
* `LinearMap.isBaseChange_decentFibre_subtype`: the inclusion of the decent fibre into `N` is a
  base change from `K` to `L`, that is, `L ⊗[K] Φ.decentFibre K π r ≃ N`.
* `LinearMap.finrank_decentFibre`: the decent fibre has `K`-dimension `dim_L N`.
* `TauCeti.finrank_decentFibre_standardBlockFrobenius`: for the standard block `D(s, r)` and a
  multiple `n` of `r`, the decent fibre of period `n` has dimension `r`.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.1 and Définition 3.3.1.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, §5.1.
-/

public section

open Module

namespace LinearMap

variable {L N N' : Type*} [Field L] [AddCommGroup N] [Module L N] [AddCommGroup N'] [Module L N']
  {σ : L →+* L} (K : Type*) [CommRing K] [Module K N]

/-- The **decent fibre** of a `σ`-semilinear map `Φ` with respect to `π` and a period `r`: the
`K`-span of the vectors `x` with `Φ ^ r x = π ^ c • x` for some integer `c`. When `K` is the
subfield of `L` fixed by `σ ^ r` and `Φ` is the Frobenius of an isocrystal whose slopes have
denominators dividing `r`, it is the fibre `ω_r` of Chen. -/
def decentFibre (Φ : N →ₛₗ[σ] N) (π : L) (r : ℕ) : Submodule K N :=
  Submodule.span K {x | ∃ c : ℤ, Φ^[r] x = π ^ c • x}

variable {K} {Φ : N →ₛₗ[σ] N} {Φ' : N' →ₛₗ[σ] N'} {π : L} {r : ℕ}

/-- Unfolds `LinearMap.decentFibre`. -/
theorem decentFibre_def :
    Φ.decentFibre K π r = Submodule.span K {x | ∃ c : ℤ, Φ^[r] x = π ^ c • x} :=
  (rfl)

/-- A vector with `Φ ^ r x = π ^ c • x` lies in the decent fibre. -/
theorem mem_decentFibre_of_iterate_eq {x : N} {c : ℤ} (hx : Φ^[r] x = π ^ c • x) :
    x ∈ Φ.decentFibre K π r :=
  Submodule.subset_span ⟨c, hx⟩

/-- The decent fibre is the smallest `K`-submodule containing every vector `x` with
`Φ ^ r x = π ^ c • x`. -/
theorem decentFibre_le_iff {W : Submodule K N} :
    Φ.decentFibre K π r ≤ W ↔ ∀ x (c : ℤ), Φ^[r] x = π ^ c • x → x ∈ W := by
  simp only [decentFibre, Submodule.span_le, Set.subset_def, Set.mem_ofPred_eq,
    SetLike.mem_coe, forall_exists_index]

variable [Algebra K L] [IsScalarTower K L N] [Module K N'] [IsScalarTower K L N']

/-- An `L`-linear map intertwining the semilinear maps `Φ` and `Φ'` sends the decent fibre of `Φ`
into the decent fibre of `Φ'`. -/
theorem map_decentFibre_le (f : N →ₗ[L] N') (hf : ∀ x, f (Φ x) = Φ' (f x)) :
    (Φ.decentFibre K π r).map (f.restrictScalars K) ≤ Φ'.decentFibre K π r := by
  rw [Submodule.map_le_iff_le_comap, decentFibre_le_iff]
  intro x c hx
  refine mem_decentFibre_of_iterate_eq (c := c) ?_
  rw [coe_restrictScalars, ← (Function.Semiconj.iterate_right hf r) x, hx, map_smul]

section DecentBasis

/-! ### The decent fibre of a decent basis -/

variable {ι : Type*} [Finite ι] {e : Basis ι L N} {a : ι → ℤ} {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- If `σ` preserves a valuation `v` with `v π ≠ 1` and every element of `L` fixed by `σ ^ r`
comes from `K`, then the decent fibre of `Φ` is the `K`-span of any basis `e` with
`Φ ^ r (e i) = π ^ (a i) • e i`. -/
theorem decentFibre_eq_span_range (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    Φ.decentFibre K π r = Submodule.span K (Set.range e) := by
  refine le_antisymm (decentFibre_le_iff.2 fun x c hx ↦ ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ mem_decentFibre_of_iterate_eq (he i)))
  have := Fintype.ofFinite ι
  rw [← e.sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  -- Each coordinate of `x` is either zero, at a basis vector of the wrong exponent, or fixed by
  -- `σ ^ r`, hence a scalar from `K`.
  obtain ⟨k, hk⟩ : e.repr x i ∈ Set.range (algebraMap K L) := by
    by_cases hi : a i = c
    · refine hK _ (mul_left_cancel₀ (zpow_ne_zero c hπ) ?_).symm
      have h := repr_iterate he x i
      rwa [hx, map_smul, Finsupp.smul_apply, smul_eq_mul, hi, mul_comm (σ^[r] _)] at h
    · exact ⟨0, by rw [map_zero, repr_eq_zero_of_iterate_eq hv hπ hvπ he hx hi]⟩
  rw [← hk, algebraMap_smul]
  exact Submodule.smul_mem _ k (Submodule.subset_span ⟨i, rfl⟩)

variable [FaithfulSMul K L]

/-- For a basis `e` of `N` with `Φ ^ r (e i) = π ^ (a i) • e i`, the `K`-basis of the decent fibre
with the same vectors, when `σ` preserves a valuation `v` with `v π ≠ 1` and every element of `L`
fixed by `σ ^ r` comes from `K`. -/
noncomputable def decentFibreBasis (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) : Basis ι K (Φ.decentFibre K π r) :=
  (Basis.span (e.linearIndependent.restrict_scalars' K)).map
    (LinearEquiv.ofEq _ _ (decentFibre_eq_span_range hv hπ hvπ hK he).symm)

@[simp]
theorem coe_decentFibreBasis (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (i : ι) :
    (decentFibreBasis hv hπ hvπ hK he i : N) = e i := by
  simp [decentFibreBasis]

/-- **Scalar extension of the decent fibre.** If `N` has a basis `e` with
`Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v` with `v π ≠ 1` and every element of
`L` fixed by `σ ^ r` comes from `K`, then the inclusion of the decent fibre into `N` is a base
change from `K` to `L`: the natural map `L ⊗[K] Φ.decentFibre K π r → N` is an isomorphism. -/
theorem isBaseChange_decentFibre_subtype (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    IsBaseChange L (Φ.decentFibre K π r).subtype := by
  set b := decentFibreBasis hv hπ hvπ hK he
  have hb : e = (Φ.decentFibre K π r).subtype ∘ b :=
    funext fun i ↦ (coe_decentFibreBasis hv hπ hvπ hK he i).symm
  convert (IsBaseChange.of_basis K e).comp_equiv b.repr
  ext x
  rw [coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, hb,
    ← Finsupp.apply_linearCombination, b.linearCombination_repr]

/-- If `N` has a basis `e` with `Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v`
with `v π ≠ 1` and every element of `L` fixed by `σ ^ r` comes from `K`, then the `K`-dimension
of the decent fibre is the `L`-dimension of `N`. -/
theorem finrank_decentFibre (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    finrank K (Φ.decentFibre K π r) = finrank L N := by
  have := (algebraMap K L).domain_nontrivial
  rw [finrank_eq_nat_card_basis (decentFibreBasis hv hπ hvπ hK he), finrank_eq_nat_card_basis e]

end DecentBasis

end LinearMap

namespace TauCeti

variable {L : Type*} [Field L] {σ : L ≃+* L} {π : L} (K : Type*) [CommRing K] [Algebra K L]
  [FaithfulSMul K L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- If `σ` fixes `π` and preserves a valuation `v` with `v π ≠ 1`, and every element of `L` fixed
by `σ ^ n` comes from `K`, then for every multiple `n` of `r` the decent fibre of period `n` of the
standard block `D(s, r)` has `K`-dimension `r`. For instance the block `D(1, 2)` of slope `1 / 2`
has a decent fibre of dimension `2` over `ℚ_{p^2}` at period `2`. -/
theorem finrank_decentFibre_standardBlockFrobenius (hσπ : σ π = π) (hv : ∀ x, v (σ x) = v x)
    (hπ : π ≠ 0) (hvπ : v π ≠ 1) {n : ℕ} (hK : ∀ x, σ^[n] x = x → x ∈ Set.range (algebraMap K L))
    (s : ℤ) {r : ℕ} (hrn : r ∣ n) :
    finrank K ((standardBlockFrobenius σ π s r).decentFibre K π n) = r := by
  rw [LinearMap.finrank_decentFibre (e := Pi.basisFun L (Fin r)) (a := fun _ ↦ s * (n / r : ℕ))
    hv hπ hvπ hK fun i ↦ by
      rw [Pi.basisFun_apply, standardBlockFrobenius_iterate_single_of_dvd hσπ hrn],
    finrank_fin_fun]

end TauCeti
