/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RepresentationTheory.MatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction

/-!
# A common compact support for the operators `U_g`

Let `K` be a compact subgroup of a topological group `G`, of pro-order invertible in the
coefficients, and let `U_g = e_K ∘ ρ(g)` be the operators on the invariants `V^K` of a smooth
representation `ρ` (`Representation.invariantsUOperator`). The matrix coefficients of `ρ` for a
`K`-invariant vector and a `K`-invariant linear form are the matrix coefficients of the operators
`U_g`, so they all vanish at `g` if `U_g = 0`.

Let `D` be a subset of `G`, let `S` be the image of a commutative monoid with finitely many
generators `t_i`, and suppose that `g ↦ U_g` is multiplicative on a monoid containing `D` and `S`.
Let `K₀` and `R` be sets that normalise `K`. If `U_{t_i}` is nilpotent, its `c`-th power is zero for
every `c ≥ dim V^K`. So for `g ∈ K₀ D S R` the operator `U_g` is zero unless `g` lies in
`K₀ D S_c R`, where `S_c` is the finite set of products of powers of the `t_i` with exponents less
than `c`. This set depends on `V` only through `c`. The Cartan decomposition of a reductive group
over a nonarchimedean local field has this shape, for a small congruence subgroup `K`: there
`K₀ = R` is a special maximal compact subgroup, `S` is a cone of dominant elements of the centre of
a minimal Levi subgroup, and `D` is finite.

The operator `U_t` is nilpotent on `V^K` if `V^K` is finitely generated, the coinvariants `V_N` are
zero for a subgroup `N`, and conjugation by the powers of `t` contracts `N` into `K`. For a
reductive group and a cuspidal representation `V`, one takes for `N` the unipotent radical of a
proper parabolic subgroup. A bound for `dim V^K` that is uniform in `V` therefore gives one set,
compact modulo the centre, outside which the coefficients of all cuspidal representations at level
`K` vanish.

## Main results

* `Representation.invariantsUOperator_eq_zero_iff_forall_dual`: over a field, `U_g = 0` on `V^K` if
  and only if the matrix coefficients of all `K`-invariant linear forms and vectors vanish at `g`.
* `Representation.isNilpotent_invariantsUOperator`: the operator of a contracting element is
  nilpotent if the coinvariants vanish.
* `Representation.invariantsUOperator_eq_zero_of_notMem`,
  `Representation.invariantsUOperator_eq_zero_of_notMem_of_rank_le`: on `K₀ D S R`, the operators
  vanish outside `K₀ D S_c R`.
* `Representation.exists_isCompact_forall_invariantsUOperator_eq_zero`: **uniform support.** For a
  natural number `c` there is a compact set `C` such that `U_g = 0` for `g ∈ K₀ D S R` outside `C`,
  for all smooth representations with `dim V^K ≤ c` whose coinvariants vanish.

## References

* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter II, §1.4, Proposition 21, and §2.2, Theorem 16.
-/

public section

open Filter Module Pointwise

universe w

namespace Representation

/-! ### Matrix coefficients and nilpotent operators -/

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V) [IsSmooth ρ] (K : Subgroup G)
  [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K)

/-- Over a field, the operator `U_g = e_K ∘ ρ(g)` vanishes on `V^K` if and only if the matrix
coefficients `l (ρ(g) v)` of all `K`-invariant linear forms `l` and vectors `v` vanish at `g`. -/
theorem invariantsUOperator_eq_zero_iff_forall_dual {g : G} :
    ρ.invariantsUOperator K hK g = 0 ↔ ∀ l ∈ invariants (ρ.dual.comp K.subtype),
      ∀ v ∈ invariants (ρ.comp K.subtype), ρ.matrixCoefficient l v g = 0 := by
  have hl {l : Dual k V} (hl : l ∈ invariants (ρ.dual.comp K.subtype)) (w : V) :
      l (smoothAverage (ρ.comp K.subtype) hK w) = l w :=
    map_smoothAverage_of_forall_apply_eq (ρ.comp K.subtype) hK l fun x ↦ by
      simpa [dual_apply, Dual.transpose_apply] using LinearMap.congr_fun (hl x⁻¹) w
  refine ⟨fun h l hl' v hv ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ Subtype.ext ?_⟩
  · have := congrArg Subtype.val (LinearMap.congr_fun h ⟨v, hv⟩)
    rw [coe_invariantsUOperator_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      uOperator_apply] at this
    rw [matrixCoefficient_apply, ← hl hl', this, map_zero]
  · rw [coe_invariantsUOperator_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    refine (forall_dual_apply_eq_zero_iff k _).1 fun l ↦ ?_
    have hle : l ∘ₗ smoothAverage (ρ.comp K.subtype) hK ∈ invariants (ρ.dual.comp K.subtype) :=
      fun x ↦ LinearMap.ext fun w ↦ by
        have := smoothAverage_apply_apply (ρ.comp K.subtype) hK x⁻¹ w
        simp_all [dual_apply, Dual.transpose_apply]
    simpa [uOperator_apply, matrixCoefficient_apply] using h _ hle v v.property

end Field

section Ring

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] (ρ : Representation A G V) [IsSmooth ρ] {K N : Subgroup G}
  [CompactSpace K] (hK : TauCeti.HasUnitProOrder A K)

/-- **Contracting elements act nilpotently if the coinvariants vanish.** Suppose that `V^K` is
finitely generated and contained in the span `V(N)` of the vectors `n v - v` with `n ∈ N`, for
instance because the coinvariants `V_N` are zero. Suppose that conjugation by `t ^ m` carries each
element of `N` into `K` for all large `m`, and that the powers of `U_t` are the operators of the
powers of `t` (see `Representation.invariantsUOperator_pow` and `Representation.uOperatorHom`). Then
`U_t` is nilpotent on `V^K`. -/
theorem isNilpotent_invariantsUOperator [Module.Finite A (invariants (ρ.comp K.subtype))]
    (hN : invariants (ρ.comp K.subtype) ≤ Coinvariants.ker (ρ.comp N.subtype)) {t : G}
    (ht : ∀ n ∈ N, ∀ᶠ m : ℕ in atTop, t ^ m * n * (t ^ m)⁻¹ ∈ K)
    (hpow : ∀ m : ℕ, ρ.invariantsUOperator K hK t ^ m = ρ.invariantsUOperator K hK (t ^ m)) :
    IsNilpotent (ρ.invariantsUOperator K hK t) := by
  refine Module.End.isNilpotent_iff_of_finite.2 fun v ↦ ?_
  obtain ⟨m, hm⟩ :=
    (eventually_uOperator_apply_eq_zero_of_mem_coinvariantsKer hK ht (hN v.property)).exists
  exact ⟨m, Subtype.ext (by simpa [hpow] using hm)⟩

/-! ### Uniform support -/

variable {Λ κ : Type*} [CommMonoid Λ] [Fintype κ] {t : κ → Λ} {s : Λ →* G} {T : Submonoid G}
  {K₀ D R : Set G}

/-- **Support of the operators `U_g`.** Let `K₀` and `R` normalise `K`, let the commutative monoid
`Λ` be generated by finitely many elements `t i`, and let `D` and `s(Λ)` lie in a submonoid `T`
along all pairs of elements of which `K` splits. If `U_{s (t i)} ^ c = 0` on `V^K` for all `i`, then
for `g ∈ K₀ D s(Λ) R` the operator `U_g` vanishes on `V^K` unless `g ∈ K₀ D S_c R`, where `S_c` is
the finite set of the `s (∏ i, t i ^ m i)` with `m i < c`. -/
theorem invariantsUOperator_eq_zero_of_notMem
    (hT : ∀ x ∈ T, ∀ y ∈ T, ∀ c ∈ K, ∃ a b : G, c = a * b ∧ x * a * x⁻¹ ∈ K ∧ y⁻¹ * b * y ∈ K)
    (hs : ∀ l, s l ∈ T) (hD : D ⊆ T) (ht : Submonoid.closure (Set.range t) = ⊤)
    (hK₀ : K₀ ⊆ Subgroup.normalizer (K : Set G)) (hR : R ⊆ Subgroup.normalizer (K : Set G))
    {c : ℕ} (hc : ∀ i, ρ.invariantsUOperator K hK (s (t i)) ^ c = 0) {g : G}
    (hg : g ∈ K₀ * D * Set.range s * R)
    (hg' : g ∉ K₀ * D * (Set.range fun m : κ → Fin c ↦ s (∏ i, t i ^ (m i : ℕ))) * R) :
    ρ.invariantsUOperator K hK g = 0 := by
  obtain ⟨_, ⟨_, ⟨x, hx, d, hd, rfl⟩, _, ⟨l, rfl⟩, rfl⟩, y, hy, rfl⟩ := hg
  obtain ⟨m, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 (ht.ge (Submonoid.mem_top l))
  dsimp only at hg' ⊢
  rw [mul_assoc x, invariantsUOperator_mul_mul_eq_zero_iff ρ K hK (hK₀ hx) (hR hy)]
  -- some exponent is at least `c`, since `g` is not in the given set
  obtain ⟨i, hi⟩ : ∃ i, c ≤ m i := by
    by_contra! h
    exact hg' (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hx hd)
      ⟨fun i ↦ ⟨m i, h i⟩, rfl⟩) hy)
  let U := ρ.uOperatorHom K hK T hT
  let S : Λ →* T := s.codRestrict T hs
  have hU : U (S (∏ j, t j ^ m j)) = 0 := by
    obtain ⟨q, hq⟩ := (pow_dvd_pow (t i) hi).trans
      (Finset.dvd_prod_of_mem (fun j ↦ t j ^ m j) (Finset.mem_univ i))
    have hUi : U (S (t i)) ^ c = 0 := by rw [uOperatorHom_apply]; exact hc i
    rw [hq, map_mul, map_mul, map_pow, map_pow, hUi, zero_mul]
  have := map_mul U ⟨d, hD hd⟩ (S (∏ j, t j ^ m j))
  rwa [hU, mul_zero, uOperatorHom_apply] at this

end Ring

section Rank

variable {k G : Type*} [Field k] [Group G] [TopologicalSpace G] {K : Subgroup G} [CompactSpace K]
  {Λ κ : Type*} [CommMonoid Λ] {t : κ → Λ} {s : Λ →* G} {T : Submonoid G} {K₀ D R : Set G}
  {N : κ → Subgroup G}

/-- **Support of the operators `U_g` and the dimension of the invariants.** In the situation of
`Representation.invariantsUOperator_eq_zero_of_notMem`, let the powers of `s (t i)` contract a
subgroup `N i` of `G` into `K`, for each `i`. If `dim V^K ≤ c` and `V^K` is contained in the span
`V(N i)` of the vectors `n v - v` with `n ∈ N i` for every `i`, then for `g ∈ K₀ D s(Λ) R` the
operator `U_g` vanishes on `V^K` unless `g ∈ K₀ D S_c R`. -/
theorem invariantsUOperator_eq_zero_of_notMem_of_rank_le [SeparatelyContinuousMul G] [Fintype κ]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k G V) [IsSmooth ρ]
    (hK : TauCeti.HasUnitProOrder k K)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ∀ c ∈ K, ∃ a b : G, c = a * b ∧ x * a * x⁻¹ ∈ K ∧ y⁻¹ * b * y ∈ K)
    (hs : ∀ l, s l ∈ T) (hD : D ⊆ T) (ht : Submonoid.closure (Set.range t) = ⊤)
    (hK₀ : K₀ ⊆ Subgroup.normalizer (K : Set G)) (hR : R ⊆ Subgroup.normalizer (K : Set G))
    (hN : ∀ i, ∀ n ∈ N i, ∀ᶠ m : ℕ in atTop, s (t i) ^ m * n * (s (t i) ^ m)⁻¹ ∈ K) {c : ℕ}
    (hc : Module.rank k (invariants (ρ.comp K.subtype)) ≤ c)
    (hV : ∀ i, invariants (ρ.comp K.subtype) ≤ Coinvariants.ker (ρ.comp (N i).subtype)) {g : G}
    (hg : g ∈ K₀ * D * Set.range s * R)
    (hg' : g ∉ K₀ * D * (Set.range fun m : κ → Fin c ↦ s (∏ i, t i ^ (m i : ℕ))) * R) :
    ρ.invariantsUOperator K hK g = 0 := by
  have : FiniteDimensional k (invariants (ρ.comp K.subtype)) :=
    Module.rank_lt_aleph0_iff.1 (hc.trans_lt Cardinal.natCast_lt_aleph0)
  refine ρ.invariantsUOperator_eq_zero_of_notMem hK hT hs hD ht hK₀ hR (fun i ↦ ?_) hg hg'
  refine pow_eq_zero_of_le (Module.finrank_le_of_rank_le hc)
    (LinearMap.pow_finrank_eq_zero_of_isNilpotent ?_)
  refine ρ.isNilpotent_invariantsUOperator hK (hV i) (hN i) fun m ↦ ?_
  have := map_pow (ρ.uOperatorHom K hK T hT) ⟨s (t i), hs (t i)⟩ m
  simpa only [uOperatorHom_apply, SubmonoidClass.coe_pow] using this.symm

/-- **Uniform support.** Let `K₀`, `D` and `R` be compact subsets of `G`, where `K₀` and `R`
normalise `K`, let the commutative monoid `Λ` be generated by finitely many elements `t i`, and let
`D` and `s(Λ)` lie in a submonoid `T` along all pairs of elements of which `K` splits. For each `i`
let `N i` be a subgroup of `G` that the powers of `s (t i)` contract into `K`.

Then for every natural number `c` there is a compact set `C` such that `U_g = e_K ∘ ρ(g)` vanishes
on `V^K` for all `g ∈ K₀ D s(Λ) R` outside `C`, for all smooth representations `V` over the field
`k` such that `dim V^K ≤ c` and such that `V^K` is contained in `V(N i)` for every `i`, for instance
because the coinvariants under all the `N i` are zero. The set `C` does not depend on `V`. -/
theorem exists_isCompact_forall_invariantsUOperator_eq_zero [ContinuousMul G] [Finite κ]
    (hK : TauCeti.HasUnitProOrder k K)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ∀ c ∈ K, ∃ a b : G, c = a * b ∧ x * a * x⁻¹ ∈ K ∧ y⁻¹ * b * y ∈ K)
    (hs : ∀ l, s l ∈ T) (hD : D ⊆ T) (ht : Submonoid.closure (Set.range t) = ⊤)
    (hK₀ : K₀ ⊆ Subgroup.normalizer (K : Set G)) (hR : R ⊆ Subgroup.normalizer (K : Set G))
    (hK₀c : IsCompact K₀) (hDc : IsCompact D) (hRc : IsCompact R)
    (hN : ∀ i, ∀ n ∈ N i, ∀ᶠ m : ℕ in atTop, s (t i) ^ m * n * (s (t i) ^ m)⁻¹ ∈ K) (c : ℕ) :
    ∃ C : Set G, IsCompact C ∧ ∀ (V : Type w) [AddCommGroup V] [Module k V]
      (ρ : Representation k G V) [IsSmooth ρ],
      Module.rank k (invariants (ρ.comp K.subtype)) ≤ c →
      (∀ i, invariants (ρ.comp K.subtype) ≤ Coinvariants.ker (ρ.comp (N i).subtype)) →
      ∀ g ∈ K₀ * D * Set.range s * R, g ∉ C → ρ.invariantsUOperator K hK g = 0 := by
  cases nonempty_fintype κ
  exact ⟨_, ((hK₀c.mul hDc).mul (Set.finite_range _).isCompact).mul hRc, fun V _ _ ρ _ hc hV g hg ↦
    ρ.invariantsUOperator_eq_zero_of_notMem_of_rank_le hK hT hs hD ht hK₀ hR hN hc hV hg⟩

end Rank

end Representation
