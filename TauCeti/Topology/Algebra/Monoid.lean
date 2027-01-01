/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.CompactOpen

/-!
# Continuous maps on a topological magma, and the coordinate embeddings of a product

Continuous-map constructions that use the multiplication of a topological magma, next to
Mathlib's `ContinuousMap.mulLeft` and `ContinuousMap.mulRight`, and the convergence of the
coordinate embeddings `Pi.mulSingle` of a product of pointed topological spaces, next to Mathlib's
`continuous_mulSingle`. The continuous family of right multiplications, viewed as a map into the
compact-open topology, also shows that the right translations carrying a compact set into an open
set form an open set. In a topological monoid, the pointwise powers of a compact set are compact,
next to Mathlib's `IsCompact.mul`, and in a commutative one so are finite pointwise products of
compact sets. The partial products `Fin.partialProd` of a tuple of continuous
functions into a topological monoid are continuous, next to Mathlib's `continuous_list_prod`, and so
is the homomorphism `MonoidHom.noncommPiCoprod` out of a finite product built from continuous
homomorphisms with commuting images, in particular `Subgroup.noncommPiCoprod` for commuting
subgroups. In a Hausdorff monoid with separately continuous multiplication, the powers of an element
tend to `1` only when the element is `1`. In a topological commutative monoid, countably many
neighbourhoods of `1` can be chosen with small finite products. A jointly continuous family
`(t, x) ↦ g t x` indexed by a topological magma stays jointly continuous when its parameter `t` is
translated.
For open sets `U` and `W` and an open map `f`, the
pairs `(g, f u)` with `u ∈ U` and `g * u ∈ W` form an open set.

## Main definitions

* `ContinuousMap.compSwapShearMulRight`: the family `x ↦ (y ↦ Ψ y (y * x))` attached to a
  two-variable continuous map `Ψ`, that is, `Ψ` precomposed with the coordinate swap followed by
  the shear `(a, b) ↦ (a, a * b)` of `Homeomorph.shearMulRight`, with
  `ContinuousMap.compSwapShearMulRight_apply_apply` its pointwise formula.

## Main results

* `Continuous.uncurry_comp_mul_left`: if `(t, x) ↦ g t x` is continuous, then so is
  `(t, x) ↦ g (a * t) x`, with additive version `Continuous.uncurry_comp_add_left`.
* `IsOpenMap.isOpen_exists_mem_mul_mem`: for an open map `f` and open sets `U` and `W`,
  the pairs `(g, f u)` with `u ∈ U` and `g * u ∈ W` form an open set. The additive version is
  `IsOpenMap.isOpen_exists_mem_add_mem`.
* `Continuous.finPartialProd`: the partial products of a tuple of continuous functions into a
  topological monoid are continuous, with additive version `Continuous.finPartialSum`.
* `IsCompact.isOpen_setOf_mapsTo_mul`: the right translations carrying a compact set into an open
  set form an open set, with additive version `IsCompact.isOpen_setOf_mapsTo_add`.
* `IsCompact.pow`: the powers of a compact subset of a topological monoid are compact, with
  additive version `IsCompact.nsmul`.
* `Finset.isCompact_prod`: a finite pointwise product of compact subsets of a topological
  commutative monoid is compact, with additive version `Finset.isCompact_sum`.
* `TauCeti.tendsto_mulSingle_cofinite`: in a product `∀ i, M i` of pointed topological spaces, the
  elements `Pi.mulSingle i (x i)` supported at a single coordinate tend to `1` along the cofinite
  filter on the index type.
* `TauCeti.tendsto_pow_atTop_nhds_one_iff`: in a Hausdorff monoid with separately continuous
  multiplication, `c ^ n → 1` exactly when `c = 1`, with additive version
  `TauCeti.tendsto_nsmul_atTop_nhds_zero_iff`.
* `TauCeti.exists_mem_nhds_one_forall_prod_mem`: in a topological commutative monoid, a countable
  family of neighbourhoods of `1` can be chosen such that all finite products of elements of
  distinct members lie in a given neighbourhood of `1`, with additive version
  `TauCeti.exists_mem_nhds_zero_forall_sum_mem`.
-/

public section

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] [Mul X] [ContinuousMul X]
  {Z : Type*} [TopologicalSpace Z] [LocallyCompactPair X Z]

/-- The family `x ↦ (y ↦ Ψ y (y * x))` attached to a two-variable continuous map `Ψ`: the
uncurried `Ψ` precomposed with the coordinate swap `(x, y) ↦ (y, x)` followed by the shear
`(a, b) ↦ (a, a * b)` of `Homeomorph.shearMulRight`, curried again. Local compactness of the pair
`(X, Z)`, for instance local compactness of `X`, makes evaluation `C(X, Z) × X → Z` continuous,
which is what makes the family jointly continuous. -/
noncomputable def compSwapShearMulRight (Ψ : C(X, C(X, Z))) : C(X, C(X, Z)) :=
  curry ⟨fun p : X × X => Ψ p.2 (p.2 * p.1),
    continuous_eval.comp ((Ψ.continuous.comp continuous_snd).prodMk
      (continuous_snd.mul continuous_fst))⟩

@[simp]
theorem compSwapShearMulRight_apply_apply (Ψ : C(X, C(X, Z))) (x y : X) :
    compSwapShearMulRight Ψ x y = Ψ y (y * x) := (rfl)

end ContinuousMap

/-- **Translating the parameter of a jointly continuous family**: if `(t, x) ↦ g t x` is
continuous, then so is `(t, x) ↦ g (a * t) x`. -/
@[to_additive /-- **Translating the parameter of a jointly continuous family**: if
`(t, x) ↦ g t x` is continuous, then so is `(t, x) ↦ g (a + t) x`. For instance, a jointly
continuous time-dependent vector field stays so when its time is shifted by a phase `a`. -/]
theorem Continuous.uncurry_comp_mul_left {T X Y : Type*} [TopologicalSpace T] [Mul T]
    [SeparatelyContinuousMul T] [TopologicalSpace X] [TopologicalSpace Y] {g : T → X → Y}
    (hg : Continuous (Function.uncurry g)) (a : T) :
    Continuous (Function.uncurry fun t ↦ g (a * t)) :=
  hg.comp ((continuous_const_mul a).prodMap continuous_id)

/-- **The partial products of continuous functions are continuous.** -/
@[to_additive /-- **The partial sums of continuous functions are continuous.** -/]
theorem Continuous.finPartialProd {X M : Type*} [TopologicalSpace X] [Monoid M]
    [TopologicalSpace M] [ContinuousMul M] {n : ℕ} {f : Fin n → X → M}
    (hf : ∀ i, Continuous (f i)) (i : Fin (n + 1)) :
    Continuous fun x ↦ Fin.partialProd (fun j ↦ f j x) i := by
  induction i using Fin.induction with
  | zero => simpa only [Fin.partialProd_zero] using continuous_const
  | succ i ih =>
    simp only [Fin.partialProd_succ]
    exact ih.mul (hf i)

/-- **A finite coproduct of continuous homomorphisms is continuous.** The homomorphism
`∏ᵢ Nᵢ → M` built from continuous homomorphisms `Nᵢ → M` with pairwise commuting images is
continuous. -/
@[to_additive /-- **A finite coproduct of continuous additive homomorphisms is continuous.** The
additive homomorphism `∏ᵢ Nᵢ → M` built from continuous additive homomorphisms `Nᵢ → M` with
pairwise commuting images is continuous. -/]
theorem MonoidHom.continuous_noncommPiCoprod {ι M : Type*} [Fintype ι] [Monoid M]
    [TopologicalSpace M] [ContinuousMul M] {N : ι → Type*} [∀ i, Monoid (N i)]
    [∀ i, TopologicalSpace (N i)] {ϕ : ∀ i, N i →* M}
    (hcomm : Pairwise fun i j ↦ ∀ x y, Commute (ϕ i x) (ϕ j y)) (hϕ : ∀ i, Continuous (ϕ i)) :
    Continuous (MonoidHom.noncommPiCoprod ϕ hcomm) := by
  classical
  have h (f : ∀ i, N i) : MonoidHom.noncommPiCoprod ϕ hcomm f =
      ((Finset.univ : Finset ι).toList.map fun i ↦ ϕ i (f i)).prod := by
    rw [MonoidHom.noncommPiCoprod_apply,
      Finset.noncommProd_congr Finset.univ.toList_toFinset.symm fun _ _ ↦ rfl]
    exact Finset.noncommProd_toFinset _ _ _ (Finset.nodup_toList _)
  rw [funext h]
  exact continuous_list_prod _ fun i _ ↦ (hϕ i).comp (continuous_apply i)

/-- The homomorphism `Subgroup.noncommPiCoprod` out of the product of finitely many pairwise
commuting subgroups of a group with continuous multiplication is continuous. -/
@[to_additive /-- The homomorphism `AddSubgroup.noncommPiCoprod` out of the product of finitely many
pairwise commuting additive subgroups of an additive group with continuous addition is
continuous. -/]
theorem Subgroup.continuous_noncommPiCoprod {ι G : Type*} [Fintype ι] [Group G]
    [TopologicalSpace G] [ContinuousMul G] {H : ι → Subgroup G}
    (hcomm : Pairwise fun i j ↦ ∀ x y : G, x ∈ H i → y ∈ H j → Commute x y) :
    Continuous (Subgroup.noncommPiCoprod hcomm) :=
  MonoidHom.continuous_noncommPiCoprod (Subgroup.commute_subtype_of_commute hcomm)
    fun _ ↦ continuous_subtypeVal

open Set in
/-- For an open map `f`, pairs `(g, f u)` with `u ∈ U` and `g * u ∈ W` form
an open set when `U` and `W` are open. -/
@[to_additive
/-- For an open map `f`, pairs `(g, f u)` with `u ∈ U` and `g + u ∈ W` form
an open set when `U` and `W` are open. -/]
theorem IsOpenMap.isOpen_exists_mem_mul_mem {G X : Type*} [Mul G]
    [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace X] {f : G → X}
    (ho : IsOpenMap f) {U W : Set G} (hU : IsOpen U) (hW : IsOpen W) :
    IsOpen {p : G × X | ∃ u ∈ U, f u = p.2 ∧ p.1 * u ∈ W} := by
  let S := {p : G × X | ∃ u ∈ U, f u = p.2 ∧ p.1 * u ∈ W}
  have he : S = Prod.map id f ''
      {p : G × G | p.2 ∈ U ∧ p.1 * p.2 ∈ W} := by
    ext ⟨g, y⟩
    constructor
    · rintro ⟨u, hu, rfl, hgu⟩
      exact ⟨(g, u), ⟨hu, hgu⟩, rfl⟩
    · rintro ⟨⟨g', u⟩, ⟨hu, hgu⟩, he⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨u, hu, rfl, hgu⟩
  suffices IsOpen S from this
  rw [he]
  exact IsOpenMap.id.prodMap ho _ ((hU.preimage continuous_snd).inter
    (hW.preimage (continuous_fst.mul continuous_snd)))

namespace IsCompact

open Set

variable {X : Type*} [TopologicalSpace X] [Mul X] [ContinuousMul X] {K U : Set X}

/-- **Right translations carrying a compact set into an open set form an open set.** This is the
preimage of a subbasic open set of the compact-open topology under the continuous family of right
multiplications. -/
@[to_additive /-- **Right translations carrying a compact set into an open set form an open
set.** This is the preimage of a subbasic open set of the compact-open topology under the
continuous family of right additions. -/]
theorem isOpen_setOf_mapsTo_mul (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen {x : X | MapsTo (· * x) K U} :=
  (ContinuousMap.isOpen_setOfPred_mapsTo hK hU).preimage
    (ContinuousMap.curry ⟨fun p : X × X => p.2 * p.1, continuous_snd.mul continuous_fst⟩).continuous

open scoped Pointwise in
/-- Every power of a compact subset of a topological monoid is compact. -/
@[to_additive /-- Every multiple of a compact subset of a topological additive monoid is
compact. -/]
theorem pow {M : Type*} [Monoid M] [TopologicalSpace M] [ContinuousMul M] {s : Set M}
    (hs : IsCompact s) : ∀ n : ℕ, IsCompact (s ^ n)
  | 0 => by simpa only [pow_zero, ← singleton_one] using isCompact_singleton
  | n + 1 => by simpa only [pow_succ] using (hs.pow n).mul hs

end IsCompact

namespace Finset

open scoped Pointwise in
/-- A finite pointwise product of compact subsets of a topological commutative monoid is
compact. -/
@[to_additive /-- A finite Minkowski sum of compact subsets of a topological additive commutative
monoid is compact. -/]
theorem isCompact_prod {ι M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (s : Finset ι) {K : ι → Set M} (hK : ∀ i ∈ s, IsCompact (K i)) :
    IsCompact (∏ i ∈ s, K i) :=
  Finset.prod_induction _ IsCompact (fun _ _ ha hb ↦ ha.mul hb)
    (by simpa only [← Set.singleton_one] using isCompact_singleton) hK

end Finset

namespace TauCeti

open Filter Topology

variable {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, One (M i)]
  [∀ i, TopologicalSpace (M i)]

/-- **The coordinate embeddings of a product tend to `1` along the cofinite filter.** For any
family `x`, the element `Pi.mulSingle i (x i)` of the product, supported at the single coordinate
`i`, tends to `1` as `i` leaves every finite set. -/
@[to_additive /-- **The coordinate embeddings of a product tend to `0` along the cofinite
filter.** For any family `x`, the element `Pi.single i (x i)` of the product, supported at the
single coordinate `i`, tends to `0` as `i` leaves every finite set. -/]
theorem tendsto_mulSingle_cofinite (x : ∀ i, M i) :
    Tendsto (fun i ↦ Pi.mulSingle i (x i)) cofinite (𝓝 1) := by
  -- coordinatewise: the `j`-th coordinate of `Pi.mulSingle i (x i)` is `1` as soon as `i ≠ j`
  rw [tendsto_pi_nhds]
  intro j
  refine tendsto_const_nhds.congr' ((eventually_cofinite_ne j).mono fun i hij ↦ ?_)
  exact (Pi.mulSingle_eq_of_ne hij.symm (x i)).symm

/-- In a Hausdorff monoid with separately continuous multiplication, the powers of `c` tend to `1`
exactly when `c = 1`. -/
@[to_additive (attr := simp) /-- In a Hausdorff additive monoid with separately continuous addition,
the multiples of `c` tend to `0` exactly when `c = 0`. -/]
theorem tendsto_pow_atTop_nhds_one_iff {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [SeparatelyContinuousMul M] {c : M} :
    Tendsto (fun n : ℕ ↦ c ^ n) atTop (𝓝 1) ↔ c = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  -- Both `c ^ (n + 1) = c ^ n * c → c` and `c ^ (n + 1) → 1`.
  refine tendsto_nhds_unique ?_ (h.comp (tendsto_add_atTop_nat 1))
  simpa [Function.comp_def, pow_succ] using h.mul_const c

/-- **Neighbourhoods with small finite products.** For a countable index type `κ` and a
neighbourhood `N` of `1` in a topological commutative monoid, there are neighbourhoods `B k` of `1`
such that every finite product of elements of distinct `B k` lies in `N`. -/
@[to_additive /-- **Neighbourhoods with small finite sums.** For a countable index type `κ` and a
neighbourhood `N` of `0` in a topological additive commutative monoid, there are neighbourhoods
`B k` of `0` such that every finite sum of elements of distinct `B k` lies in `N`. -/]
theorem exists_mem_nhds_one_forall_prod_mem (κ : Type*) [Countable κ] {M : Type*} [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] {N : Set M} (hN : N ∈ 𝓝 1) :
    ∃ B : κ → Set M, (∀ k, B k ∈ 𝓝 1) ∧
      ∀ (s : Finset κ) (x : κ → M), (∀ k ∈ s, x k ∈ B k) → ∏ k ∈ s, x k ∈ N := by
  classical
  -- Iterate `H`, with `H s * H s ⊆ s`, to get `C 0 = N`, `C 1`, … with `C (n + 1) ^ 2 ⊆ C n`.
  choose! H hH hHmul using fun (s : Set M) (hs : s ∈ 𝓝 1) ↦ exists_nhds_one_split hs
  let C (n : ℕ) : Set M := H^[n] N
  have hC (n : ℕ) : C n ∈ 𝓝 1 := by
    induction n with
    | zero => exact hN
    | succ n ih => simpa only [C, Function.iterate_succ_apply'] using hH _ ih
  have hCmul (n : ℕ) {v w : M} (hv : v ∈ C (n + 1)) (hw : w ∈ C (n + 1)) : v * w ∈ C n := by
    simp only [C, Function.iterate_succ_apply'] at hv hw
    exact hHmul _ (hC n) v hv w hw
  have hCanti : Antitone C := antitone_nat_of_succ_le fun n v hv ↦ by
    simpa using hCmul n hv (mem_of_mem_nhds (hC (n + 1)))
  obtain ⟨e, he⟩ := exists_injective_nat κ
  refine ⟨fun k ↦ C (e k + 1), fun k ↦ hC _, fun s x ↦ ?_⟩
  -- Split off the factor with the smallest index.
  suffices ∀ n, (∀ k ∈ s, n ≤ e k) → (∀ k ∈ s, x k ∈ C (e k + 1)) → ∏ k ∈ s, x k ∈ C n from
    this 0 fun _ _ ↦ Nat.zero_le _
  induction s using Finset.induction_on_min_value e with
  | empty => exact fun n _ _ ↦ by simpa using mem_of_mem_nhds (hC n)
  | insert a s ha hmin ih =>
    intro n hn hx
    rw [Finset.prod_insert ha]
    refine hCanti (hn a (s.mem_insert_self a)) (hCmul _ (hx a (s.mem_insert_self a)) ?_)
    refine ih _ (fun k hk ↦ ?_) fun k hk ↦ hx k (Finset.mem_insert_of_mem hk)
    exact (hmin k hk).lt_of_ne (he.ne (ne_of_mem_of_not_mem hk ha).symm)

end TauCeti
