/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.RingTheory.Isocrystal.NewtonVector
public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Basic
public import TauCeti.RingTheory.WittVector.FractionRing
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Data.Fintype.Fin
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Basis.RationalSubspace
import TauCeti.LinearAlgebra.LinearIndependent.Powers
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.Isocrystal.DecentBasis.Subquotient

/-!
# Existence of weakly admissible filtrations

Let `L` be a field with an endomorphism `σ`, a `σ`-invariant discrete valuation and an element `π`
of additive valuation `1`, and let `(N, Φ)` be a `σ`-semilinear map with Newton slopes
`ν₀ ≥ ⋯ ≥ νₙ₋₁` with respect to `π`. Let `K / L` be any field extension and let `w₀ ≥ ⋯ ≥ wₙ₋₁`
be integers. If for every `m` some element of `L` has `m` distinct iterates under `σ`, then `K ⊗ N`
has a weakly admissible filtration of type `w` if and only if `ν ≼ w` in the dominance order.

For `L = K(p, k)` with `k` algebraically closed this says that an isocrystal `N` of height `n` has a
weakly admissible filtration of type `w` if and only if its Newton vector lies in `B(GL_n, w)`: this
is the nonemptiness criterion for the period domains of `GL_n`, due to Fontaine and Rapoport.

* *Necessity.* Let `m` be a length at which `ν` drops strictly. The span `W` of the vectors of a
  decent basis with the `n - m` smallest slopes is `Φ`-stable, with
  `t_N(W) = ∑ᵢ νᵢ - (ν₀ + ⋯ + νₘ₋₁)`. For every filtration of type `w` we have
  `t_H(W) ≥ ∑ᵢ wᵢ - (w₀ + ⋯ + wₘ₋₁)`, so weak admissibility gives
  `ν₀ + ⋯ + νₘ₋₁ ≤ w₀ + ⋯ + wₘ₋₁`. The inequalities at these `m` imply those at all others.
* *Sufficiency.* In the coordinates of one basis, all `Φ`-stable subspaces are defined over the
  subfield of `L` fixed by one power of `σ`. An element of `L` with sufficiently many iterates gives
  a complete flag of `N` in general position to all of them. The filtration of type `w` by members
  of this flag has the smallest possible `t_H(W) = ∑ᵢ wᵢ - ∑_{i < n - dim W} wᵢ` on every stable
  `W`, and this is at most `∑ᵢ νᵢ - ∑_{i < n - dim W} νᵢ ≤ t_N(W)`.

The flag is already defined over `L`, which is why no condition on `K` is needed. The condition on
`σ` is needed: for `L = ℚ_p`, `σ = id` and `Φ = id` on `ℚ_p²`, every line is stable, so no
filtration of type `(1, -1)` over `K = ℚ_p` is weakly admissible, although `(0, 0) ≼ (1, -1)`.

## Main results

* `LinearMap.HasNewtonSlopes.exists_basis_forall_disjoint_flag`: one flag in general position to
  all stable subspaces.
* `LinearMap.HasNewtonSlopes.sum_sub_prefixSum_le_newtonNumber_restrict`: the Newton number of a
  stable subspace of dimension `r` is at least the sum of the `r` smallest slopes.
* `LinearMap.HasNewtonSlopes.newtonNumber_restrict_le_prefixSum`: it is at most the sum of the `r`
  largest slopes.
* `LinearMap.HasNewtonSlopes.exists_submodule_newtonNumber_restrict_eq`: the stable subspace of the
  smallest slopes, for every length at which the slopes drop strictly.
* `LinearMap.IsWeaklyAdmissible.dominates`, `LinearMap.IsWeaklyAdmissible.majorizes`: necessity, for
  decreasing and for unordered tuples.
* `LinearMap.HasNewtonSlopes.exists_isWeaklyAdmissible_iff_dominates`: the criterion.
* `WittVector.exists_isWeaklyAdmissible_iff_mem_admissibleNewtonVectors`: the criterion for
  isocrystals over the fraction field of the Witt vectors.

## References

* J.-M. Fontaine and M. Rapoport, *Existence de filtrations admissibles sur des isocristaux*,
  Bull. Soc. Math. France 133 (2005), 73–86.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
-/

public section

open Finset Function Module TauCeti
open scoped Isocrystal TensorProduct WithZero

namespace LinearMap

variable {L N : Type*} [Field L] [AddCommGroup N] [Module L N] {σ : L →+* L} {Φ : N →ₛₗ[σ] N}
  {v : Valuation L ℤᵐ⁰} {π : L} {n : ℕ} {ν : Fin n → ℚ}

/-- **A flag in general position to all stable subspaces.** Let `Φ` have Newton slopes
with respect to some `π ≠ 0`, and for every `m` let some element of `L` have `m` distinct iterates
under `σ`. Then `N` has a basis `f` such that the `k`-dimensional member of the flag of `f` meets
every `Φ`-stable subspace `W` with `k + dim W ≤ n` only in zero. -/
theorem HasNewtonSlopes.exists_basis_forall_disjoint_flag (hπ : π ≠ 0)
    (hσ : ∀ m, ∃ c, Set.InjOn (fun j ↦ σ^[j] c) (Set.Iio m)) (h : Φ.HasNewtonSlopes π ν) :
    ∃ f : Basis (Fin n) L N, ∀ W : Submodule L N, (∀ x ∈ W, Φ x ∈ W) →
      ∀ k : Fin (n + 1), k + finrank L W ≤ n → Disjoint (f.flag k) W := by
  -- Every stable subspace is defined over the fixed field `F` of `σ ^ r`.
  obtain ⟨r, e, hr, he⟩ := h.exists_basis_forall_isDefinedOver hπ
  let F := (σ ^ r).eqLocusField (RingHom.id L)
  -- An element with `r * n ^ n` distinct iterates has `n ^ n` independent powers over `F`.
  obtain ⟨x, hx⟩ := hσ (r * n ^ n)
  have hmem {i : ℕ} (hi : i < n ^ n) : r * i ∈ Set.Iio (r * n ^ n) :=
    Nat.mul_lt_mul_of_pos_left hi hr
  have hli : LinearIndependent F fun i : Fin (n ^ n) ↦ x ^ (i : ℕ) := by
    refine RingHom.linearIndependent_pow_of_injOn_iterate (R := F) (σ ^ r)
      (fun a ↦ RingHom.mem_eqLocusField.1 a.property) fun i hi j hj hij ↦ ?_
    simp only [RingHom.coe_pow, ← iterate_mul] at hij
    exact Nat.eq_of_mul_eq_mul_left hr (hx (hmem hi) (hmem hj) hij)
  obtain ⟨f, hf⟩ := e.exists_basis_forall_disjoint_flag hli
  refine ⟨f, fun W hW ↦ hf W (he W fun _ hx ↦ ?_)⟩
  have hmaps : Set.MapsTo Φ W W := fun x hx ↦ hW x hx
  exact hmaps.iterate r hx

section

variable [FiniteDimensional L N]

/-- Let `σ` preserve the valuation `v` and let `Φ` have Newton slopes `ν₀ ≥ ⋯ ≥ νₙ₋₁` with respect
to an element `π` of additive valuation `1`. Then the Newton number of a `Φ`-stable subspace of
dimension `r` is at least the sum of the `r` smallest slopes. -/
theorem HasNewtonSlopes.sum_sub_prefixSum_le_newtonNumber_restrict (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (h : Φ.HasNewtonSlopes π ν) (hν : Antitone ν)
    {W : Submodule L N} (hW : ∀ x ∈ W, Φ x ∈ W) :
    ∑ i, ν i - prefixSum (n - finrank L W) ν ≤ (Φ.restrict hW).newtonNumber v := by
  classical
  obtain ⟨s, hs⟩ := h.exists_set_restrict hW
  obtain ⟨b, -⟩ := hasNewtonSlopes_iff.1 hs
  have hcard : #s.toFinsetᶜ = n - finrank L W := by
    rw [card_compl, Fintype.card_fin, Set.toFinset_card, finrank_eq_card_basis b]
  rw [hs.newtonNumber_eq_sum hv hvπ, sub_le_iff_le_add, ← hcard,
    ← sum_add_sum_compl s.toFinset ν, ← sum_subtype s.toFinset (fun _ ↦ Set.mem_toFinset) ν]
  exact add_le_add_right (hν.sum_le_prefixSum _) _

/-- Let `σ` preserve the valuation `v` and let `Φ` have Newton slopes `ν₀ ≥ ⋯ ≥ νₙ₋₁` with respect
to an element `π` of additive valuation `1`. Then the Newton number of a `Φ`-stable subspace of
dimension `r` is at most the sum of the `r` largest slopes. -/
theorem HasNewtonSlopes.newtonNumber_restrict_le_prefixSum (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (h : Φ.HasNewtonSlopes π ν) (hν : Antitone ν)
    {W : Submodule L N} (hW : ∀ x ∈ W, Φ x ∈ W) :
    (Φ.restrict hW).newtonNumber v ≤ prefixSum (finrank L W) ν := by
  classical
  obtain ⟨s, hs⟩ := h.exists_set_restrict hW
  obtain ⟨b, -⟩ := hasNewtonSlopes_iff.1 hs
  rw [hs.newtonNumber_eq_sum hv hvπ, finrank_eq_card_basis b, ← Set.toFinset_card,
    ← sum_subtype s.toFinset (fun _ ↦ Set.mem_toFinset) ν]
  exact hν.sum_le_prefixSum _

/-- **The part of small slopes.** Let `σ` preserve the valuation `v` and let `Φ` have Newton slopes
`ν` with respect to an element `π` of additive valuation `1`. Let `ν` drop strictly at `m`, that is,
`ν j < ν i` for all `i < m ≤ j`. Then `N` has a `Φ`-stable subspace of dimension `n - m`
whose Newton number is the sum of the slopes `ν j` with `m ≤ j`. -/
theorem HasNewtonSlopes.exists_submodule_newtonNumber_restrict_eq (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (h : Φ.HasNewtonSlopes π ν) {m : ℕ}
    (hm : ∀ i j : Fin n, i.val < m → m ≤ j.val → ν j < ν i) :
    ∃ (W : Submodule L N) (hW : ∀ x ∈ W, Φ x ∈ W), finrank L W = n - m ∧
      ((Φ.restrict hW).newtonNumber v : ℚ) = ∑ i, ν i - prefixSum m ν := by
  classical
  have hπ : π ≠ 0 := v.ne_zero_iff.1 (hvπ ▸ WithZero.exp_ne_zero)
  have hvπ1 : v π ≠ 1 := by simp [hvπ, ← WithZero.exp_zero]
  obtain ⟨W, hW, hs⟩ := h.exists_submodule_restrict hv hπ hvπ1 (s := {j | m ≤ j.val})
    fun i hi j hj ↦ (hm i j (not_le.1 hi) hj).ne'
  obtain ⟨b, -⟩ := hasNewtonSlopes_iff.1 hs
  refine ⟨W, hW, ?_, ?_⟩
  · rw [finrank_eq_card_basis b, ← Set.toFinset_card, Set.toFinset_ofPred, Fin.card_filter_le_val]
  · rw [hs.newtonNumber_eq_sum hv hvπ, prefixSum_def, eq_sub_iff_add_eq',
      ← sum_filter_add_sum_filter_not univ (fun j : Fin n ↦ j.val < m)]
    simp only [not_lt]
    rw [← sum_subtype {j : Fin n | m ≤ j.val} (fun j ↦ by simp) ν]

variable {K : Type*} [Field K] [Algebra L K] {w : Fin n → ℤ}

/-- **Necessity.** Let `σ` preserve the valuation `v` and let `Φ` have Newton slopes
`ν₀ ≥ ⋯ ≥ νₙ₋₁` with respect to an element `π` of additive valuation `1`. If a filtration of type
`w₀ ≥ ⋯ ≥ wₙ₋₁` is weakly admissible, then `ν ≼ w`. -/
theorem IsWeaklyAdmissible.dominates (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (h : Φ.HasNewtonSlopes π ν) (hν : Antitone ν)
    (hw : Antitone w) {Fil : ℤ → Submodule K (K ⊗[L] N)} (hFil : HasFiltrationType Fil w)
    (hadm : Φ.IsWeaklyAdmissible v Fil) : Dominates ν fun i ↦ (w i : ℚ) := by
  have hsum : ∑ i, (w i : ℚ) = ∑ i, ν i := by
    rw [← h.newtonNumber_eq_sum hv hvπ, ← hadm.hodgeNumber_eq, hFil.hodgeNumber_eq, Int.cast_sum]
  refine dominates_of_forall_prefixSum_le_of_lt hν (fun i j hij ↦ Int.cast_le.2 (hw hij)) hsum
    fun m hm ↦ ?_
  -- Compare the Hodge and Newton numbers of the part of small slopes.
  obtain ⟨W, hW, hdim, ht⟩ := h.exists_submodule_newtonNumber_restrict_eq hv hvπ hm
  have hinj : Injective (W.subtype.baseChange K) :=
    (baseChange_injective_iff L W).2 W.injective_subtype
  have hlen : prefixSum (n - finrank K (K ⊗[L] W)) w = prefixSum m w := by
    rw [finrank_baseChange, hdim, Nat.sub_sub_eq_min, min_comm, prefixSum_min]
  have hle := (hFil.sum_sub_prefixSum_le_hodgeNumber_comap hw hinj).trans
    (hadm.hodgeNumber_comap_le W hW)
  rw [hlen] at hle
  have hle' : ∑ i, (w i : ℚ) - prefixSum m (fun i ↦ (w i : ℚ)) ≤
      (Φ.restrict hW).newtonNumber v := by
    exact_mod_cast hle
  linarith

/-- **Necessity, for unordered tuples.** Let `σ` preserve the valuation `v` and let `Φ` have Newton
slopes `s` with respect to an element `π` of additive valuation `1`. If a filtration of type `w` is
weakly admissible, then `w` majorizes `s`. -/
theorem IsWeaklyAdmissible.majorizes {ι : Type*} [Fintype ι] (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) {s : ι → ℚ} (h : Φ.HasNewtonSlopes π s) {w : ι → ℤ}
    {Fil : ℤ → Submodule K (K ⊗[L] N)} (hFil : HasFiltrationType Fil w)
    (hadm : Φ.IsWeaklyAdmissible v Fil) : Majorizes s fun i ↦ (w i : ℚ) := by
  -- List both tuples in decreasing order.
  let ε := (Fintype.equivFin ι).symm
  rw [← majorizes_comp_equiv_iff ε, majorizes_iff_dominates]
  exact hadm.dominates hv hvπ ((h.comp_equiv ε).comp_equiv _) (Tuple.antitone_sortDesc _)
    (fun _ _ hij ↦ Int.cast_le.1 (Tuple.antitone_sortDesc (fun i ↦ (w (ε i) : ℚ)) hij))
    ((hFil.comp_equiv ε).comp_equiv _)

/-- **Sufficiency.** Let `σ` preserve the valuation `v`, let for every `m` some element of `L` have
`m` distinct iterates under `σ`, and let `Φ` have Newton slopes `ν₀ ≥ ⋯ ≥ νₙ₋₁` with respect to an
element `π` of additive valuation `1`. If `w₀ ≥ ⋯ ≥ wₙ₋₁` and `ν ≼ w`, then `K ⊗[L] N` has a weakly
admissible filtration of type `w`. -/
private theorem HasNewtonSlopes.exists_isWeaklyAdmissible (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (hσ : ∀ m, ∃ c, Set.InjOn (fun j ↦ σ^[j] c) (Set.Iio m))
    (h : Φ.HasNewtonSlopes π ν) (hν : Antitone ν) (hw : Antitone w)
    (hdom : Dominates ν fun i ↦ (w i : ℚ)) (K : Type*) [Field K] [Algebra L K] :
    ∃ Fil : ℤ → Submodule K (K ⊗[L] N),
      HasFiltrationType Fil w ∧ Φ.IsWeaklyAdmissible v Fil := by
  obtain ⟨hsum, hdom⟩ := dominates_iff_forall_prefixSum_le.1 hdom
  -- The filtration consists of members of a flag in general position to all stable subspaces.
  obtain ⟨f, hf⟩ := h.exists_basis_forall_disjoint_flag
    (v.ne_zero_iff.1 (hvπ ▸ WithZero.exp_ne_zero)) hσ
  let g := f.baseChange K
  have hFil := g.hasFiltrationType_flag w
  refine ⟨_, hFil, ?_, fun W hW ↦ ?_⟩
  · rw [hFil.hodgeNumber_eq, ← Int.cast_inj (α := ℚ), h.newtonNumber_eq_sum hv hvπ, Int.cast_sum,
      hsum]
  have hinj : Injective (W.subtype.baseChange K) :=
    (baseChange_injective_iff L W).2 W.injective_subtype
  -- The flag member of dimension `n - dim W` is a complement of `K ⊗ W`.
  have hWn : finrank L W ≤ n := by simpa [finrank_eq_card_basis f] using W.finrank_le
  let k : Fin (n + 1) := ⟨n - finrank L W, by omega⟩
  have hk : k + finrank L W = n := Nat.sub_add_cancel hWn
  have hcompl : IsCompl (g.flag k) (range (W.subtype.baseChange K)) := by
    refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 ?_
    · rw [Basis.finrank_flag, finrank_range_of_inj hinj, finrank_baseChange, finrank_baseChange, hk,
        finrank_eq_card_basis f, Fintype.card_fin]
    · rw [range_baseChange, Submodule.range_subtype, f.flag_baseChange K k, disjoint_iff,
        ← Submodule.baseChange_inf_of_flat, (hf W hW k hk.le).eq_bot, Submodule.baseChange_bot]
  have hle : ∑ i, (w i : ℚ) - prefixSum (n - finrank L W) (fun i ↦ (w i : ℚ)) ≤
      (Φ.restrict hW).newtonNumber v := by
    rw [hsum]
    exact (sub_le_sub_left (hdom _) _).trans
      (h.sum_sub_prefixSum_le_newtonNumber_restrict hv hvπ hν hW)
  rw [hFil.hodgeNumber_comap_eq hw hinj hcompl fun i ↦
    (le_total _ _).imp (fun h ↦ g.flag_mono h) fun h ↦ g.flag_mono h, finrank_baseChange]
  exact_mod_cast hle

/-- **Existence of weakly admissible filtrations.** Let `σ` be an endomorphism of the field `L`
preserving a discrete valuation `v`, let `π` have additive valuation `1`, and for every `m` let some
element of `L` have `m` distinct iterates under `σ`. Let `Φ` be a `σ`-semilinear map with Newton
slopes `ν₀ ≥ ⋯ ≥ νₙ₋₁`, let `K / L` be a field extension and let `w₀ ≥ ⋯ ≥ wₙ₋₁` be integers. Then
`K ⊗[L] N` has a weakly admissible filtration of type `w` if and only if `ν ≼ w`. -/
theorem HasNewtonSlopes.exists_isWeaklyAdmissible_iff_dominates (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (hσ : ∀ m, ∃ c, Set.InjOn (fun j ↦ σ^[j] c) (Set.Iio m))
    (h : Φ.HasNewtonSlopes π ν) (hν : Antitone ν) (hw : Antitone w) (K : Type*) [Field K]
    [Algebra L K] :
    (∃ Fil : ℤ → Submodule K (K ⊗[L] N), HasFiltrationType Fil w ∧ Φ.IsWeaklyAdmissible v Fil) ↔
      Dominates ν fun i ↦ (w i : ℚ) :=
  ⟨fun ⟨_, hFil, hadm⟩ ↦ hadm.dominates hv hvπ h hν hw hFil,
    fun hdom ↦ h.exists_isWeaklyAdmissible hv hvπ hσ hν hw hdom K⟩

end

end LinearMap

namespace WittVector

/-- **Existence of weakly admissible filtrations on isocrystals.** Let `N` be an isocrystal over
the fraction field `K(p, k)` of the Witt vectors of an algebraically closed field, with decreasing
Newton slopes `ν`. For a field extension `K` of `K(p, k)` and integers `w₀ ≥ ⋯ ≥ wₙ₋₁`, there is a
weakly admissible filtration of type `w` on `K ⊗ N` if and only if `ν` lies in the admissible set
`B(GL_n, w)`. -/
theorem exists_isWeaklyAdmissible_iff_mem_admissibleNewtonVectors {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [IsAlgClosed k] [CharP k p] {N : Type*} [AddCommGroup N]
    [Isocrystal p k N] [FiniteDimensional K(p, k) N] {n : ℕ} {ν : Fin n → ℚ}
    (h : (Isocrystal.frobenius p k (V := N)).toLinearMap.HasNewtonSlopes (p : K(p, k)) ν)
    (hν : Antitone ν) {w : Fin n → ℤ} (hw : Antitone w) (K : Type*) [Field K]
    [Algebra K(p, k) K] :
    (∃ Fil : ℤ → Submodule K (K ⊗[K(p, k)] N), HasFiltrationType Fil w ∧
      (Isocrystal.frobenius p k (V := N)).toLinearMap.IsWeaklyAdmissible
        ((IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)) Fil) ↔
      ν ∈ admissibleNewtonVectors w := by
  rw [mem_admissibleNewtonVectors, and_iff_right (h.isNewtonVector
    (FractionRing.valuation_frobenius p k) (FractionRing.isUniformizer_natCast p k) hν)]
  exact h.exists_isWeaklyAdmissible_iff_dominates (FractionRing.valuation_frobenius p k)
    (FractionRing.valuation_natCast_p p k)
    (fun m ↦ (FractionRing.exists_minimalPeriod_frobenius_eq p k m).imp fun _ hc ↦ by
      rw [← hc]
      exact iterate_injOn_Iio_minimalPeriod) hν hw K

end WittVector
