/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Topologically nilpotent endomorphisms of topological modules

A continuous endomorphism `T` of a topological module `M` is *topologically nilpotent* if
`Tⁿ m' → 0` as `n → ∞` and `m' → m`, for every `m` in `M`. So the powers of `T` tend to zero
pointwise, and they do so uniformly near every point. If `M` is complete, Hausdorff and
linearly topologized, then the first condition makes the series `∑ aₙ Tⁿ m` converge, and the second
one makes the operators `∑ aₙ Tⁿ` continuous; see
`TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.PowerSeries`. The second
condition does not follow from the first one: on `R[t]` with the `t`-adic topology, for a nonzero
ring `R`, the endomorphism `f ↦ (f - f(0)) / t` is continuous and every `f` is killed by one of its
powers, but its `n`-th power sends `tⁿ` to `1`.

The condition splits into its two halves
(`ContinuousLinearMap.isTopologicallyNilpotent_iff_forall_mem_nhds`): `Tⁿ m → 0` for all `m`, and
every neighbourhood `U` of zero contains `Tⁿ V` for all `n`, for some neighbourhood `V` of zero.

## Main definitions

* `ContinuousLinearMap.IsTopologicallyNilpotent`: topologically nilpotent endomorphisms.

## Main results

* `ContinuousLinearMap.isTopologicallyNilpotent_iff_forall_mem_nhds`: topological nilpotence is
  pointwise convergence to zero together with equicontinuity at zero.
* `ContinuousLinearMap.IsTopologicallyNilpotent.mul_of_commute`,
  `ContinuousLinearMap.IsTopologicallyNilpotent.pow`,
  `ContinuousLinearMap.IsTopologicallyNilpotent.prodMap`,
  `ContinuousLinearMap.IsTopologicallyNilpotent.of_isInducing`,
  `ContinuousLinearMap.IsTopologicallyNilpotent.of_leftInverse`: products of commuting
  endomorphisms, powers, direct sums, invariant submodules, and direct summands.
* `ContinuousLinearMap.IsTopologicallyNilpotent.subsingleton_of_mul_eq_one`: if `T` and a left
  inverse of `T` are both topologically nilpotent and the module is T₁, then the module is zero.
* `ContinuousLinearEquiv.isTopologicallyNilpotent_conj_iff`: invariance under conjugation.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*, §3.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] {S T : M →L[R] M}

/-- A continuous endomorphism `T` of a topological module is **topologically nilpotent** if its
powers tend to zero uniformly near every point: `Tⁿ m' → 0` as `n → ∞` and `m' → m`. -/
def IsTopologicallyNilpotent (T : M →L[R] M) : Prop :=
  ∀ m : M, Tendsto (fun p : ℕ × M ↦ (T ^ p.1) p.2) (atTop ×ˢ 𝓝 m) (𝓝 0)

/-- The definition of topological nilpotence. -/
theorem isTopologicallyNilpotent_iff :
    T.IsTopologicallyNilpotent ↔
      ∀ m : M, Tendsto (fun p : ℕ × M ↦ (T ^ p.1) p.2) (atTop ×ˢ 𝓝 m) (𝓝 0) :=
  Iff.rfl

namespace IsTopologicallyNilpotent

/-- The powers of a topologically nilpotent endomorphism tend to zero pointwise. -/
theorem tendsto_pow_apply (hT : T.IsTopologicallyNilpotent) (m : M) :
    Tendsto (fun n : ℕ ↦ (T ^ n) m) atTop (𝓝 0) :=
  (hT m).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The powers of a topologically nilpotent endomorphism are equicontinuous at zero: every
neighbourhood `U` of zero contains `Tⁿ m` for all `n`, for all `m` near zero. -/
theorem eventually_forall_pow_apply_mem (hT : T.IsTopologicallyNilpotent) {U : Set M}
    (hU : U ∈ 𝓝 0) : ∀ᶠ m in 𝓝 (0 : M), ∀ n : ℕ, (T ^ n) m ∈ U := by
  obtain ⟨A, hA, V, hV, h⟩ := mem_prod_iff.mp (hT 0 hU)
  obtain ⟨N, hN⟩ := mem_atTop_sets.mp hA
  -- The powers `Tⁿ` with `n < N` are finitely many continuous maps.
  have hfin : ∀ᶠ m in 𝓝 (0 : M), ∀ n ∈ Finset.range N, (T ^ n) m ∈ U :=
    (Finset.eventually_all _).mpr fun n _ ↦
      (T ^ n).continuous.tendsto' 0 0 (map_zero _) hU
  filter_upwards [hV, hfin] with m hm hm' n
  obtain hn | hn := lt_or_ge n N
  · exact hm' n (Finset.mem_range.mpr hn)
  · exact h (a := (n, m)) ⟨hN n hn, hm⟩

/-- The zero endomorphism is topologically nilpotent. -/
@[simp]
theorem zero : (0 : M →L[R] M).IsTopologicallyNilpotent := fun m ↦ by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 m)] with p hp
  simp [zero_pow (Nat.one_le_iff_ne_zero.mp hp)]

/-- A product of two commuting topologically nilpotent endomorphisms is topologically nilpotent. -/
theorem mul_of_commute (hS : S.IsTopologicallyNilpotent) (hT : T.IsTopologicallyNilpotent)
    (h : Commute S T) : (S * T).IsTopologicallyNilpotent := fun m ↦ by
  refine ((hS 0).comp (tendsto_fst.prodMk (hT m))).congr fun p ↦ ?_
  simp [h.mul_pow]

/-- The positive powers of a topologically nilpotent endomorphism are topologically nilpotent. -/
theorem pow (hT : T.IsTopologicallyNilpotent) {k : ℕ} (hk : k ≠ 0) :
    (T ^ k).IsTopologicallyNilpotent := fun m ↦ by
  refine ((hT m).comp ((tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hk)).prodMap
    tendsto_id)).congr fun p ↦ ?_
  simp [pow_mul]

/-- Topological nilpotence passes to invariant submodules with the subspace topology: if
`i : N → M` induces the topology of `N`, preserves zero and intertwines `S` with a topologically
nilpotent `T`, then `S` is topologically nilpotent. -/
theorem of_isInducing (hT : T.IsTopologicallyNilpotent) {S : N →L[R] N} {F : Type*} [FunLike F N M]
    [ZeroHomClass F N M] {i : F} (hi : IsInducing i) (h : ∀ n, i (S n) = T (i n)) :
    S.IsTopologicallyNilpotent := fun n ↦ by
  have hpow (k : ℕ) (x : N) : i ((S ^ k) x) = (T ^ k) (i x) := by
    simp only [FunLike.coe_pow_eq_iterate]
    exact Function.Semiconj.iterate_right h k x
  rw [hi.tendsto_nhds_iff, map_zero]
  exact ((hT (i n)).comp (tendsto_id.prodMap (hi.continuous.tendsto n))).congr fun p ↦
    (hpow p.1 p.2).symm

/-- Topological nilpotence passes to direct summands: if `i : N → M` has the continuous linear left
inverse `r` and intertwines `S` with a topologically nilpotent `T`, then `S` is topologically
nilpotent. -/
theorem of_leftInverse (hT : T.IsTopologicallyNilpotent) {S : N →L[R] N} (i : N →L[R] M)
    (r : M →L[R] N) (hri : Function.LeftInverse r i) (h : ∀ n, i (S n) = T (i n)) :
    S.IsTopologicallyNilpotent :=
  hT.of_isInducing (IsEmbedding.of_leftInverse hri r.continuous i.continuous).isInducing h

/-- The direct sum of two topologically nilpotent endomorphisms is topologically nilpotent. -/
theorem prodMap (hT : T.IsTopologicallyNilpotent) {S : N →L[R] N}
    (hS : S.IsTopologicallyNilpotent) : (T.prodMap S).IsTopologicallyNilpotent := fun m ↦ by
  have hpow (k : ℕ) (x : M × N) : ((T.prodMap S) ^ k) x = ((T ^ k) x.1, (S ^ k) x.2) := by
    simp [FunLike.coe_pow_eq_iterate, Prod.map_iterate, Prod.map_apply']
  simp only [hpow, Prod.zero_eq_mk]
  exact ((hT m.1).comp (tendsto_id.prodMap continuous_fst.continuousAt)).prodMk_nhds
    ((hS m.2).comp (tendsto_id.prodMap continuous_snd.continuousAt))

/-- If a topologically nilpotent endomorphism of a T₁ module has a topologically nilpotent left
inverse, then the module is zero. -/
theorem subsingleton_of_mul_eq_one [T1Space M] (hS : S.IsTopologicallyNilpotent)
    (hT : T.IsTopologicallyNilpotent) (h : S * T = 1) : Subsingleton M := by
  refine subsingleton_of_forall_eq 0 fun m ↦ tendsto_const_nhds_iff.mp <|
    ((hS 0).comp (tendsto_id.prodMk (hT.tendsto_pow_apply m))).congr fun n ↦ ?_
  have h' : Function.LeftInverse S T := fun x ↦ by simpa using congr($h x)
  simpa [FunLike.coe_pow_eq_iterate] using h'.iterate n m

end IsTopologicallyNilpotent

/-- Topological nilpotence is invariant under conjugation by a topological isomorphism. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.isTopologicallyNilpotent_conj_iff (e : M ≃L[R] N) :
    ((e : M →L[R] N) ∘L T ∘L (e.symm : N →L[R] M)).IsTopologicallyNilpotent ↔
      T.IsTopologicallyNilpotent :=
  ⟨fun h ↦ h.of_isInducing e.isHomeomorph.isInducing (by simp),
    fun h ↦ h.of_isInducing e.symm.isHomeomorph.isInducing (by simp)⟩

/-- An endomorphism `T` is topologically nilpotent exactly when `Tⁿ m → 0` for every `m` and the
powers of `T` are equicontinuous at zero. -/
theorem isTopologicallyNilpotent_iff_forall_mem_nhds :
    T.IsTopologicallyNilpotent ↔ (∀ m, Tendsto (fun n : ℕ ↦ (T ^ n) m) atTop (𝓝 0)) ∧
      ∀ U ∈ 𝓝 (0 : M), ∀ᶠ m in 𝓝 (0 : M), ∀ n : ℕ, (T ^ n) m ∈ U := by
  refine ⟨fun hT ↦ ⟨hT.tendsto_pow_apply, fun _ ↦ hT.eventually_forall_pow_apply_mem⟩,
    fun ⟨h, h'⟩ m U hU ↦ ?_⟩
  -- Some power `Tᴺ` sends a neighbourhood of `m` to where all powers of `T` take values in `U`.
  obtain ⟨N, hN⟩ := ((h m).eventually (eventually_eventually_nhds.mpr (h' U hU))).exists
  refine mem_map.mpr ?_
  filter_upwards [(eventually_ge_atTop N).prod_mk ((T ^ N).continuous.continuousAt.eventually hN)]
    with p hp
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hp.1
  simpa [hk, pow_add] using hp.2 k

end Semiring

end ContinuousLinearMap
