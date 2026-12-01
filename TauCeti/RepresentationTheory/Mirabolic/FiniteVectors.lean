/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.GroupTheory.SpecificGroups.Affine.Padic
public import TauCeti.RepresentationTheory.GFinite
import Mathlib.Algebra.Polynomial.Div
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.Algebra.Polynomial.Semiconj
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# `P`-finite vectors and vectors of infinite slope

Let `P = P(ℚ_p)` be the mirabolic group of matrices `(a b; 0 1)`, realised as the affine group
`TauCeti.AffineGroup ℚ_[p]`, and let `ρ` be an `L`-linear representation of `P` on `V`. Write
`u(b) = (1 b; 0 1)` for the unipotent elements, `diag(a, 1)` for the diagonal ones and
`φ = diag(p, 1)` (`TauCeti.AffineGroup.padicPhi`). Following Dospinescu and Le Bras, a vector `v`
is

* *`P`-finite* if some `(u(p^n) - 1)^k` kills `v` and the orbit of `v` under `diag(ℤ_p^×, 1)`
  spans a finite-dimensional space, that is `v` is `G`-finite (`Representation.IsGFinite`) for the
  restriction of `ρ` to `diag(ℤ_p^×, 1) ⊆ P(ℤ_p) ⊆ P(ℚ_p)`;
* *of infinite slope* if `(∑_{i < p^n} u(i))^k diag(p^m, 1) v = 0` for some `n`, `k` and
  `m ∈ ℤ`.

The `P`-finite vectors of infinite slope form the space `Π_c^{P-fin}`, which is identified with
the compactly supported functions of the `P`-finite Kirillov model. Both conditions use only the
action of `P` and no topology.

Infinite slope already forces the first `P`-finiteness condition, since
`(u(1) - 1) ∑_{i < p^n} u(i) = u(p^n) - 1`; so `Π_c^{P-fin}` consists of the vectors of infinite
slope whose `diag(ℤ_p^×, 1)`-orbit spans a finite-dimensional space.

For stability under `P` we assume that the orbit maps `x ↦ u(x) v` on `ℚ_p` are continuous, for a
Hausdorff topology on `V`. Continuity enters through the compact subgroups `u(p^n ℤ_p)`, on which
a vector killed by `(u(p^n) - 1)^k` is killed by every `(u(p^n y) - 1)^k`, `y ∈ ℤ_p`, because the
natural numbers are dense in `ℤ_p`. This suffices for the vectors of infinite slope. For
`Π^{P-fin}` and `Π_c^{P-fin}` we further assume that `L` is a complete nontrivially normed field
(for instance a finite extension of `ℚ_p`) and that `V` is a topological vector space over `L`,
because the proof needs finite-dimensional subspaces of `V` to be closed.

## Main definitions

* `Representation.mirabolicFinite`: the subspace `Π^{P-fin}` of `P`-finite vectors.
* `Representation.infiniteSlope`: the subspace of vectors of infinite slope.
* `Representation.compactMirabolicFinite`: their intersection `Π_c^{P-fin}`.

## Main results

* `Representation.sub_one_pow_apply_eq_zero_of_sum_pow_apply_eq_zero`: vectors of infinite slope
  are killed by some `(u(p^N) - 1)^k`; hence `Representation.mem_compactMirabolicFinite_iff`.
* `Representation.isGFinite_comp_map_comp_inr_iff`: the orbit condition of `P`-finiteness is
  finite dimensionality of the span of the `diag(a, 1) v` with `‖a‖ = 1`; hence
  `Representation.mem_mirabolicFinite_iff_finiteDimensional_span` and
  `Representation.mem_compactMirabolicFinite_iff_finiteDimensional_span`.
* `Representation.apply_mem_infiniteSlope`: the vectors of infinite slope form a `P`-stable
  subspace when the orbit maps `x ↦ u(x) v` are continuous;
  `Representation.apply_mem_mirabolicFinite` and
  `Representation.apply_mem_compactMirabolicFinite`: so do `Π^{P-fin}` and `Π_c^{P-fin}` when, in
  addition, `L` is a complete nontrivially normed field acting continuously on `V`.
* `Representation.IntertwiningMap.apply_mem_mirabolicFinite` and its companions: `P`-equivariant
  maps preserve the three subspaces.
* `Representation.sum_pow_apply_padicPhi_zpow_one_sub_pow_eq_zero` and
  `Representation.one_sub_pow_apply_mem_compactMirabolicFinite`: if `(u(p^n) - 1)^k v = 0`, then
  `(1 - u(b))^k v` has infinite slope for every `b ∈ ℚ_p`, with explicit `m` and `N`.
* `Representation.mirabolicFinite_trivial` and `Representation.infiniteSlope_trivial`: in the
  trivial representation every vector is `P`-finite and, in characteristic different from `p`,
  only zero has infinite slope.

## References

* G. Dospinescu, A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), Définition 7.4 and Remarque 7.5.
* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010), §VI.
-/

public noncomputable section

namespace Representation

open Finset Multiplicative Polynomial SemidirectProduct Submodule TauCeti

section Algebraic

variable {p : ℕ} [Fact p.Prime] {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
  (ρ : Representation L (AffineGroup ℚ_[p]) V)

/-! ### Identities in `P` -/

/-- `u(n b) = u(b)^n`. -/
private lemma map_inl_natCast_mul (b : ℚ_[p]) (n : ℕ) :
    ρ (inl (ofAdd ((n : ℚ_[p]) * b))) = ρ (inl (ofAdd b)) ^ n := by
  rw [← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]

private lemma map_inl_add (a b : ℚ_[p]) :
    ρ (inl (ofAdd (a + b))) = ρ (inl (ofAdd a)) * ρ (inl (ofAdd b)) := by
  rw [ofAdd_add, map_mul, map_mul]

/-- The unipotent elements commute. -/
private lemma commute_map_inl (a b : ℚ_[p]) :
    Commute (ρ (inl (ofAdd a))) (ρ (inl (ofAdd b))) := by
  rw [Commute, SemiconjBy, ← map_inl_add, ← map_inl_add, add_comm]

/-- `diag(a, 1) u(b) = u(a b) diag(a, 1)`. -/
private lemma semiconjBy_map_inr_map_inl (a : ℚ_[p]ˣ) (b : ℚ_[p]) :
    SemiconjBy (ρ (inr a)) (ρ (inl (ofAdd b))) (ρ (inl (ofAdd ((a : ℚ_[p]) * b)))) := by
  rw [SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  ext <;> simp

/-- `φ^m u(x) = u(p^m x) φ^m`. -/
private lemma semiconjBy_map_padicPhi_zpow (m : ℤ) (x : ℚ_[p]) :
    SemiconjBy (ρ (AffineGroup.padicPhi p ^ m)) (ρ (inl (ofAdd x)))
      (ρ (inl (ofAdd ((p : ℚ_[p]) ^ m * x)))) := by
  rw [SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  ext <;> simp

private lemma commute_map_padicPhi_zpow_map_inr (m : ℤ) (a : ℚ_[p]ˣ) :
    Commute (ρ (AffineGroup.padicPhi p ^ m)) (ρ (inr a)) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  ext <;> simp [mul_comm]

private lemma p_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

/-! ### Polynomials in `u(b)` -/

/-- The sum `∑_{i < N} u(i)` is the geometric sum in `u(1)`. -/
private lemma sum_map_inl_natCast_eq_aeval (N : ℕ) :
    ∑ i ∈ range N, ρ (inl (ofAdd (i : ℚ_[p]))) =
      aeval (ρ (inl (ofAdd (1 : ℚ_[p])))) (∑ i ∈ range N, (X : L[X]) ^ i) := by
  simp [← map_inl_natCast_mul]

/-- If `(u(b) - 1)^k` kills `v`, then so does `(u(c b) - 1)^K` for every natural `c` and
`K ≥ k`. -/
private lemma sub_one_pow_map_inl_natCast_mul_apply_eq_zero {b : ℚ_[p]} {k : ℕ} {v : V}
    (hv : ((ρ (inl (ofAdd b)) - 1) ^ k) v = 0) (c : ℕ) {K : ℕ} (hK : k ≤ K) :
    ((ρ (inl (ofAdd ((c : ℚ_[p]) * b))) - 1) ^ K) v = 0 := by
  rw [map_inl_natCast_mul]
  have h : ((X : L[X]) - 1) ^ k ∣ (X ^ c - 1) ^ K :=
    (pow_dvd_pow _ hK).trans (pow_dvd_pow_of_dvd (sub_one_dvd_pow_sub_one X c) K)
  simpa using Module.End.aeval_apply_eq_zero_of_dvd h (f := ρ (inl (ofAdd b))) (by simpa using hv)

/-- If `(u(p^n) - 1)^k` kills `v`, then `(u(p^N) - 1)^k` kills `φ^j v` once `n + j ≤ N`. -/
private lemma sub_one_pow_apply_padicPhi_zpow_eq_zero {n k : ℕ} {v : V}
    (hv : ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) v = 0) {j : ℤ} {N : ℕ}
    (hN : n + j ≤ N) :
    ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ N))) - 1) ^ k) (ρ (AffineGroup.padicPhi p ^ j) v) = 0 := by
  set c := (N - j - n).toNat
  have hc : (c : ℤ) = N - j - n := Int.toNat_of_nonneg (by omega)
  have hx : (p : ℚ_[p]) ^ j * (((p ^ c : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ n) = (p : ℚ_[p]) ^ N := by
    rw [Nat.cast_pow, ← zpow_natCast, ← zpow_natCast (p : ℚ_[p]) n, ← zpow_natCast (p : ℚ_[p]) N,
      ← zpow_add₀ p_ne_zero, ← zpow_add₀ p_ne_zero, hc]
    congr 1
    ring
  have h := ((semiconjBy_map_padicPhi_zpow ρ j (((p ^ c : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ n)).sub_right
    (SemiconjBy.one_right _)).pow_right k
  rw [hx] at h
  rw [← mul_apply_eq_comp, ← h.eq, mul_apply_eq_comp,
    sub_one_pow_map_inl_natCast_mul_apply_eq_zero ρ hv _ le_rfl, map_zero]

/-! ### `P`-finite vectors -/

/-- The condition `(u(p^n) - 1)^k v = 0` persists when `n` and `k` grow. -/
theorem sub_one_pow_map_inl_pow_apply_eq_zero_of_le {n k : ℕ} {v : V}
    (hv : ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) v = 0) {N K : ℕ} (hN : n ≤ N)
    (hK : k ≤ K) : ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ N))) - 1) ^ K) v = 0 := by
  have := sub_one_pow_map_inl_natCast_mul_apply_eq_zero ρ hv (p ^ (N - n)) hK
  rwa [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hN] at this

private lemma units_map_mkUnits {a : ℚ_[p]ˣ} (ha : ‖(a : ℚ_[p])‖ = 1) :
    Units.map (PadicInt.Coe.ringHom (p := p) : ℤ_[p] →* ℚ_[p]) (PadicInt.mkUnits ha) = a := by
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, PadicInt.Coe.ringHom_apply, PadicInt.mkUnits_eq]

/-- `G`-finiteness for the restriction of `ρ` to the diagonal units `diag(ℤ_p^×, 1)` is finite
dimensionality of the span of the orbit of `v` under the `diag(a, 1)` with `‖a‖ = 1`. -/
theorem isGFinite_comp_map_comp_inr_iff (v : V) :
    IsGFinite (ρ.comp ((AffineGroup.map PadicInt.Coe.ringHom).comp inr)) v ↔
      FiniteDimensional L
        (span L ((fun a : ℚ_[p]ˣ ↦ ρ (inr a) v) '' {a | ‖(a : ℚ_[p])‖ = 1})) := by
  rw [isGFinite_iff]
  have h : Set.range (fun a : ℤ_[p]ˣ ↦
      ρ.comp ((AffineGroup.map PadicInt.Coe.ringHom).comp inr) a v) =
        (fun a : ℚ_[p]ˣ ↦ ρ (inr a) v) '' {a | ‖(a : ℚ_[p])‖ = 1} := by
    ext w
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Units.map (PadicInt.Coe.ringHom (p := p) : ℤ_[p] →* ℚ_[p]) a, by simp, by simp⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨PadicInt.mkUnits ha, ?_⟩
      simp only [MonoidHom.comp_apply, AffineGroup.map_inr, units_map_mkUnits]
  rw [h]

/-- The space `Π^{P-fin}` of `P`-finite vectors: the vectors `v` killed by `(u(p^n) - 1)^k` for
some `n` and `k`, whose orbit under the diagonal units `diag(ℤ_p^×, 1)` spans a
finite-dimensional space, that is which are `G`-finite for the restriction of `ρ` along
`ℤ_p^× → P(ℤ_p) → P(ℚ_p)`, `a ↦ diag(a, 1)`. Requiring `n, k ≥ 1` gives the same space
(`Representation.sub_one_pow_map_inl_pow_apply_eq_zero_of_le`). -/
def mirabolicFinite : Submodule L V where
  carrier := {v | (∃ n k : ℕ, ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) v = 0) ∧
    IsGFinite (ρ.comp ((AffineGroup.map PadicInt.Coe.ringHom).comp inr)) v}
  zero_mem' := ⟨⟨0, 0, by simp⟩, IsGFinite.zero⟩
  add_mem' := by
    rintro v w ⟨⟨n, k, hv⟩, hv'⟩ ⟨⟨n', k', hw⟩, hw'⟩
    refine ⟨⟨max n n', max k k', ?_⟩, ?_⟩
    · rw [map_add,
        sub_one_pow_map_inl_pow_apply_eq_zero_of_le ρ hv (le_max_left _ _) (le_max_left _ _),
        sub_one_pow_map_inl_pow_apply_eq_zero_of_le ρ hw (le_max_right _ _) (le_max_right _ _),
        add_zero]
    · exact hv'.add hw'
  smul_mem' := by
    rintro c v ⟨⟨n, k, hv⟩, hv'⟩
    exact ⟨⟨n, k, by rw [_root_.map_smul, hv, smul_zero]⟩, hv'.smul c⟩

/-- Unfolding `P`-finiteness. -/
theorem mem_mirabolicFinite_iff {v : V} :
    v ∈ ρ.mirabolicFinite ↔ (∃ n k : ℕ, ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) v = 0) ∧
      IsGFinite (ρ.comp ((AffineGroup.map PadicInt.Coe.ringHom).comp inr)) v :=
  Iff.rfl

/-- `P`-finiteness with the orbit condition written out: `v` is killed by some `(u(p^n) - 1)^k`
and its orbit under the `diag(a, 1)` with `‖a‖ = 1` spans a finite-dimensional space. -/
theorem mem_mirabolicFinite_iff_finiteDimensional_span {v : V} :
    v ∈ ρ.mirabolicFinite ↔ (∃ n k : ℕ, ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) v = 0) ∧
      FiniteDimensional L
        (span L ((fun a : ℚ_[p]ˣ ↦ ρ (inr a) v) '' {a | ‖(a : ℚ_[p])‖ = 1})) := by
  rw [mem_mirabolicFinite_iff, isGFinite_comp_map_comp_inr_iff]

/-! ### Vectors of infinite slope -/

/-- `(∑_{i < p^n} u(i))^k` written as a polynomial in `u(1)`. -/
private lemma sum_pow_eq_aeval (n k : ℕ) :
    (∑ i ∈ range (p ^ n), ρ (inl (ofAdd (i : ℚ_[p])))) ^ k =
      aeval (ρ (inl (ofAdd (1 : ℚ_[p])))) ((∑ i ∈ range (p ^ n), (X : L[X]) ^ i) ^ k) := by
  rw [sum_map_inl_natCast_eq_aeval, map_pow]

/-- Raising `n` and `k` in the infinite-slope condition. -/
private lemma aeval_geom_sum_pow_apply_eq_zero_of_le {n k : ℕ} {w : V}
    (hw : aeval (ρ (inl (ofAdd (1 : ℚ_[p])))) ((∑ i ∈ range (p ^ n), (X : L[X]) ^ i) ^ k) w = 0)
    {N K : ℕ} (hN : n ≤ N) (hK : k ≤ K) :
    aeval (ρ (inl (ofAdd (1 : ℚ_[p])))) ((∑ i ∈ range (p ^ N), (X : L[X]) ^ i) ^ K) w = 0 := by
  refine Module.End.aeval_apply_eq_zero_of_dvd
    ((pow_dvd_pow _ hK).trans (pow_dvd_pow_of_dvd ?_ K)) hw
  rw [show p ^ N = p ^ n * p ^ (N - n) by rw [← pow_add, Nat.add_sub_cancel' hN],
    geom_sum_range_mul]
  exact dvd_mul_right _ _

/-- Raising `n` and `m` together in the infinite-slope condition. -/
private lemma aeval_geom_sum_pow_apply_padicPhi_zpow_add_one_eq_zero {n k : ℕ} {m : ℤ} {v : V}
    (hv : aeval (ρ (inl (ofAdd (1 : ℚ_[p])))) ((∑ i ∈ range (p ^ n), (X : L[X]) ^ i) ^ k)
      (ρ (AffineGroup.padicPhi p ^ m) v) = 0) :
    aeval (ρ (inl (ofAdd (1 : ℚ_[p])))) ((∑ i ∈ range (p ^ (n + 1)), (X : L[X]) ^ i) ^ k)
      (ρ (AffineGroup.padicPhi p ^ (m + 1)) v) = 0 := by
  set w := ρ (AffineGroup.padicPhi p ^ m) v
  set B := ρ (inl (ofAdd ((p : ℚ_[p])⁻¹)))
  have hB : B ^ p = ρ (inl (ofAdd (1 : ℚ_[p]))) := by
    rw [← map_inl_natCast_mul, mul_inv_cancel₀ p_ne_zero]
  -- `φ u(p⁻¹) = u(1) φ`.
  have hφ : SemiconjBy (ρ (AffineGroup.padicPhi p ^ (1 : ℤ))) B (ρ (inl (ofAdd (1 : ℚ_[p])))) := by
    simpa [mul_inv_cancel₀ p_ne_zero] using semiconjBy_map_padicPhi_zpow ρ 1 (p : ℚ_[p])⁻¹
  have hφ' : SemiconjBy (ρ (AffineGroup.padicPhi p ^ (1 : ℤ)))
      (aeval B ((∑ i ∈ range (p ^ (n + 1)), (X : L[X]) ^ i) ^ k))
      (aeval (ρ (inl (ofAdd (1 : ℚ_[p])))) ((∑ i ∈ range (p ^ (n + 1)), (X : L[X]) ^ i) ^ k)) := by
    simpa only [aeval_eq_smeval] using hφ.smeval_right _
  rw [add_comm m, zpow_add, map_mul, mul_apply_eq_comp, ← mul_apply_eq_comp, ← hφ'.eq,
    mul_apply_eq_comp]
  refine (map_eq_zero_iff _ (ρ.apply_bijective _).injective).mpr ?_
  have hw : aeval B ((∑ i ∈ range (p ^ n), ((X : L[X]) ^ p) ^ i) ^ k) w = 0 := by
    have h : aeval B ((∑ i ∈ range (p ^ n), ((X : L[X]) ^ p) ^ i) ^ k) =
        aeval (B ^ p) ((∑ i ∈ range (p ^ n), (X : L[X]) ^ i) ^ k) := by
      simp
    rwa [h, hB]
  refine Module.End.aeval_apply_eq_zero_of_dvd ?_ hw
  rw [pow_succ', geom_sum_range_mul]
  exact pow_dvd_pow_of_dvd (dvd_mul_left _ _) k

/-- Raising `n`, `k` and `m` in the infinite-slope condition. -/
private lemma aeval_geom_sum_pow_apply_padicPhi_zpow_eq_zero_of_le {n k : ℕ} {m : ℤ} {v : V}
    (hv : aeval (ρ (inl (ofAdd (1 : ℚ_[p])))) ((∑ i ∈ range (p ^ n), (X : L[X]) ^ i) ^ k)
      (ρ (AffineGroup.padicPhi p ^ m) v) = 0) {d N K : ℕ} (hN : n + d ≤ N) (hK : k ≤ K) :
    aeval (ρ (inl (ofAdd (1 : ℚ_[p])))) ((∑ i ∈ range (p ^ N), (X : L[X]) ^ i) ^ K)
      (ρ (AffineGroup.padicPhi p ^ (m + d)) v) = 0 := by
  refine aeval_geom_sum_pow_apply_eq_zero_of_le ρ ?_ hN hK
  induction d with
  | zero => simpa using hv
  | succ d ih =>
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc]
    exact aeval_geom_sum_pow_apply_padicPhi_zpow_add_one_eq_zero ρ (ih (by omega))

/-- The space of vectors of infinite slope: the `v` with
`(∑_{i < p^n} u(i))^k diag(p^m, 1) v = 0` for some `n`, `k` and `m ∈ ℤ`. -/
def infiniteSlope : Submodule L V where
  carrier := {v | ∃ n k : ℕ, ∃ m : ℤ,
    ((∑ i ∈ range (p ^ n), ρ (inl (ofAdd (i : ℚ_[p])))) ^ k)
      (ρ (AffineGroup.padicPhi p ^ m) v) = 0}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := by
    rintro v w ⟨n, k, m, hv⟩ ⟨n', k', m', hw⟩
    rw [sum_pow_eq_aeval] at hv hw
    set d := (max m m' - m).toNat
    set d' := (max m m' - m').toNat
    have hd : m + d = max m m' := by omega
    have hd' : m' + d' = max m m' := by omega
    refine ⟨max (n + d) (n' + d'), max k k', max m m', ?_⟩
    rw [sum_pow_eq_aeval, map_add, map_add,
      ← hd, aeval_geom_sum_pow_apply_padicPhi_zpow_eq_zero_of_le ρ hv (le_max_left _ _)
        (le_max_left _ _), zero_add, hd, ← hd',
      aeval_geom_sum_pow_apply_padicPhi_zpow_eq_zero_of_le ρ hw (le_max_right _ _)
        (le_max_right _ _)]
  smul_mem' := by
    rintro c v ⟨n, k, m, hv⟩
    exact ⟨n, k, m, by rw [_root_.map_smul, _root_.map_smul, hv, smul_zero]⟩

/-- Unfolding infinite slope. -/
theorem mem_infiniteSlope_iff {v : V} :
    v ∈ ρ.infiniteSlope ↔ ∃ n k : ℕ, ∃ m : ℤ,
      ((∑ i ∈ range (p ^ n), ρ (inl (ofAdd (i : ℚ_[p])))) ^ k)
        (ρ (AffineGroup.padicPhi p ^ m) v) = 0 :=
  Iff.rfl

/-- Vectors of infinite slope satisfy the first condition of `P`-finiteness: if
`(∑_{i < p^n} u(i))^k diag(p^m, 1) v = 0`, then `(u(p^N) - 1)^k v = 0` for every `N ≥ n - m`.
This is because `(u(1) - 1) ∑_{i < p^n} u(i) = u(p^n) - 1` and
`diag(p^m, 1)⁻¹ u(p^n) diag(p^m, 1) = u(p^(n - m))`. -/
theorem sub_one_pow_apply_eq_zero_of_sum_pow_apply_eq_zero {n k : ℕ} {m : ℤ} {v : V}
    (hv : ((∑ i ∈ range (p ^ n), ρ (inl (ofAdd (i : ℚ_[p])))) ^ k)
      (ρ (AffineGroup.padicPhi p ^ m) v) = 0) {N : ℕ} (hN : n ≤ N + m) :
    ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ N))) - 1) ^ k) v = 0 := by
  set A := ρ (inl (ofAdd (1 : ℚ_[p])))
  set w := ρ (AffineGroup.padicPhi p ^ m) v
  -- First `(u(p^n) - 1)^k` kills `w = φ^m v`.
  have hw : ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) w = 0 := by
    rw [sum_pow_eq_aeval] at hv
    have h := Module.End.aeval_apply_eq_zero_of_dvd (f := A) (pow_dvd_pow_of_dvd
      (Dvd.intro _ (geom_sum_mul (X : L[X]) (p ^ n))) k) hv
    have hA : A ^ p ^ n = ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) := by
      rw [← map_inl_natCast_mul, mul_one, Nat.cast_pow]
    simpa [hA] using h
  -- Then conjugate by `φ^m`.
  have hv' := sub_one_pow_apply_padicPhi_zpow_eq_zero ρ hw (j := -m) (N := N) (by omega)
  rwa [← mul_apply_eq_comp (ρ _), ← map_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    map_one, one_apply_eq_self] at hv'

/-- The space `Π_c^{P-fin}` of `P`-finite vectors of infinite slope. -/
def compactMirabolicFinite : Submodule L V :=
  ρ.mirabolicFinite ⊓ ρ.infiniteSlope

/-- `Π_c^{P-fin}` is the intersection of `Π^{P-fin}` with the vectors of infinite slope. -/
theorem compactMirabolicFinite_eq_inf :
    ρ.compactMirabolicFinite = ρ.mirabolicFinite ⊓ ρ.infiniteSlope :=
  (rfl)

/-- `Π_c^{P-fin}` is the space of vectors of infinite slope whose orbit under the diagonal units
`diag(ℤ_p^×, 1)` spans a finite-dimensional space. -/
theorem mem_compactMirabolicFinite_iff {v : V} :
    v ∈ ρ.compactMirabolicFinite ↔ v ∈ ρ.infiniteSlope ∧
      IsGFinite (ρ.comp ((AffineGroup.map PadicInt.Coe.ringHom).comp inr)) v := by
  rw [compactMirabolicFinite_eq_inf, Submodule.mem_inf, mem_mirabolicFinite_iff]
  refine ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun ⟨h, hfin⟩ ↦ ⟨⟨?_, hfin⟩, h⟩⟩
  obtain ⟨n, k, m, hv⟩ := h
  exact ⟨(n - m).toNat, k,
    sub_one_pow_apply_eq_zero_of_sum_pow_apply_eq_zero ρ hv (by omega)⟩

/-- `Π_c^{P-fin}` is the space of vectors of infinite slope whose orbit under the `diag(a, 1)` with
`‖a‖ = 1` spans a finite-dimensional space. -/
theorem mem_compactMirabolicFinite_iff_finiteDimensional_span {v : V} :
    v ∈ ρ.compactMirabolicFinite ↔ v ∈ ρ.infiniteSlope ∧
      FiniteDimensional L
        (span L ((fun a : ℚ_[p]ˣ ↦ ρ (inr a) v) '' {a | ‖(a : ℚ_[p])‖ = 1})) := by
  rw [mem_compactMirabolicFinite_iff, isGFinite_comp_map_comp_inr_iff]

/-! ### Stability -/

/-- The infinite-slope condition is stable under the unipotent elements. -/
private lemma map_inl_apply_mem_infiniteSlope (b : ℚ_[p]) {v : V} (hv : v ∈ ρ.infiniteSlope) :
    ρ (inl (ofAdd b)) v ∈ ρ.infiniteSlope := by
  obtain ⟨n, k, m, hv⟩ := hv
  refine ⟨n, k, m, ?_⟩
  have hc : Commute (ρ (inl (ofAdd ((p : ℚ_[p]) ^ m * b))))
      ((∑ i ∈ range (p ^ n), ρ (inl (ofAdd (i : ℚ_[p])))) ^ k) :=
    (Commute.sum_right _ _ _ fun i _ ↦ commute_map_inl ρ _ _).pow_right k
  rw [← mul_apply_eq_comp (ρ _), (semiconjBy_map_padicPhi_zpow ρ m b).eq,
    mul_apply_eq_comp, ← mul_apply_eq_comp _ (ρ (inl _)), ← hc.eq, mul_apply_eq_comp,
    hv, map_zero]

/-- The infinite-slope condition is stable under the powers of `φ`. -/
private lemma map_padicPhi_zpow_apply_mem_infiniteSlope (j : ℤ) {v : V}
    (hv : v ∈ ρ.infiniteSlope) : ρ (AffineGroup.padicPhi p ^ j) v ∈ ρ.infiniteSlope := by
  obtain ⟨n, k, m, hv⟩ := hv
  refine ⟨n, k, m - j, ?_⟩
  rwa [← mul_apply_eq_comp (ρ _), ← map_mul, ← zpow_add, sub_add_cancel]

/-- `P`-finiteness is stable under the powers of `φ`. -/
private lemma map_padicPhi_zpow_apply_mem_mirabolicFinite (j : ℤ) {v : V}
    (hv : v ∈ ρ.mirabolicFinite) : ρ (AffineGroup.padicPhi p ^ j) v ∈ ρ.mirabolicFinite := by
  obtain ⟨⟨n, k, hv⟩, hfin⟩ := hv
  refine ⟨⟨(n + j).toNat, k, sub_one_pow_apply_padicPhi_zpow_eq_zero ρ hv (by omega)⟩, ?_⟩
  rw [isGFinite_iff] at hfin
  refine IsGFinite.of_apply_eq (ρ (AffineGroup.padicPhi p ^ j))
    (u := fun a ↦ ρ.comp ((AffineGroup.map PadicInt.Coe.ringHom).comp inr) a v) fun a ↦ ?_
  simp only [MonoidHom.comp_apply, AffineGroup.map_inr]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (commute_map_padicPhi_zpow_map_inr ρ j _).eq]

/-- Every element of `P` is `u(b) diag(a, 1) φ^j` with `‖a‖ = 1`; so a subspace stable under the
three kinds of elements is `P`-stable. -/
private lemma apply_mem_of_forall {N : Submodule L V}
    (hinl : ∀ b : ℚ_[p], ∀ v ∈ N, ρ (inl (ofAdd b)) v ∈ N)
    (hinr : ∀ a : ℚ_[p]ˣ, ‖(a : ℚ_[p])‖ = 1 → ∀ v ∈ N, ρ (inr a) v ∈ N)
    (hphi : ∀ j : ℤ, ∀ v ∈ N, ρ (AffineGroup.padicPhi p ^ j) v ∈ N) (g : AffineGroup ℚ_[p])
    {v : V} (hv : v ∈ N) : ρ g v ∈ N := by
  set j := Padic.valuation (g.right : ℚ_[p])
  set a := g.right * (AffineGroup.padicPhi p ^ j).right⁻¹
  have ha : ‖(a : ℚ_[p])‖ = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, AffineGroup.coe_padicPhi_zpow_right,
      norm_inv, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation g.right.ne_zero, ← zpow_neg,
      neg_neg, ← zpow_add₀ hp, neg_add_cancel, zpow_zero]
  have hg : g = inl (ofAdd g.left.toAdd) * inr a * AffineGroup.padicPhi p ^ j := by
    ext <;> simp [a]
  rw [hg, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  exact hinl _ _ (hinr a ha _ (hphi j v hv))

/-! ### Equivariant maps -/

section Intertwining

variable {ρ} {W : Type*} [AddCommGroup W] [Module L W]
  {σ : Representation L (AffineGroup ℚ_[p]) W}

/-- A `P`-equivariant map carries `P`-finite vectors to `P`-finite vectors. -/
theorem IntertwiningMap.apply_mem_mirabolicFinite (f : IntertwiningMap ρ σ) {v : V}
    (hv : v ∈ ρ.mirabolicFinite) : f v ∈ σ.mirabolicFinite := by
  obtain ⟨⟨n, k, hv⟩, hfin⟩ := hv
  refine ⟨⟨n, k, ?_⟩, ?_⟩
  · exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute (f := f.toLinearMap)
      (g := ρ (SemidirectProduct.inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1)
      (LinearMap.ext fun v ↦ by simp [f.isIntertwining]) k) v).trans (by simp [hv])
  · exact hfin.map (σ := σ.comp _) ⟨f.toLinearMap, fun _ ↦ f.isIntertwining' _⟩

/-- A `P`-equivariant map carries vectors of infinite slope to vectors of infinite slope. -/
theorem IntertwiningMap.apply_mem_infiniteSlope (f : IntertwiningMap ρ σ) {v : V}
    (hv : v ∈ ρ.infiniteSlope) : f v ∈ σ.infiniteSlope := by
  obtain ⟨n, k, m, hv⟩ := hv
  refine ⟨n, k, m, ?_⟩
  rw [← f.isIntertwining]
  exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute (f := f.toLinearMap)
    (g := ∑ i ∈ Finset.range (p ^ n), ρ (SemidirectProduct.inl (ofAdd (i : ℚ_[p]))))
    (LinearMap.ext fun v ↦ by simp [map_sum, f.isIntertwining]) k) _).trans (by simp [hv])

/-- A `P`-equivariant map carries `Π_c^{P-fin}` to `Π_c^{P-fin}`. -/
theorem IntertwiningMap.apply_mem_compactMirabolicFinite (f : IntertwiningMap ρ σ) {v : V}
    (hv : v ∈ ρ.compactMirabolicFinite) : f v ∈ σ.compactMirabolicFinite :=
  ⟨f.apply_mem_mirabolicFinite hv.1, f.apply_mem_infiniteSlope hv.2⟩

end Intertwining

/-! ### The trivial representation -/

/-- In the trivial representation of `P` every vector is `P`-finite. -/
@[simp]
theorem mirabolicFinite_trivial :
    (trivial L (AffineGroup ℚ_[p]) V).mirabolicFinite = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ ⟨⟨0, 1, by simp⟩,
    IsGFinite.of_forall_apply_mem (W := span L {v}) fun _ ↦ by simp [mem_span_singleton_self]⟩

/-- In the trivial representation of `P` over a field of characteristic different from `p`, only
zero has infinite slope: `∑_{i < p^n} u(i)` acts by `p^n`. -/
@[simp]
theorem infiniteSlope_trivial (hp : (p : L) ≠ 0) :
    (trivial L (AffineGroup ℚ_[p]) V).infiniteSlope = ⊥ := by
  refine eq_bot_iff.mpr fun v ⟨n, k, m, hv⟩ ↦ ?_
  have h : (∑ i ∈ range (p ^ n), trivial L (AffineGroup ℚ_[p]) V (inl (ofAdd (i : ℚ_[p])))) =
      ((p ^ n : ℕ) : Module.End L V) := by
    simp [trivial]
  rw [h, ← Nat.cast_pow, natCast_apply_eq_smul, trivial_apply, ← Nat.cast_smul_eq_nsmul L,
    smul_eq_zero] at hv
  exact (mem_bot L).mpr (hv.resolve_left (by push_cast; exact pow_ne_zero _ (pow_ne_zero _ hp)))

end Algebraic

/-! ### Stability under `P` -/

section Topological

variable {p : ℕ} [Fact p.Prime] {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul L V] [T1Space V]
  (ρ : Representation L (AffineGroup ℚ_[p]) V)

omit [T1Space V] in
private lemma continuous_aeval_map_inl_apply {v : V}
    (hv : Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) (b : ℚ_[p]) (q : L[X]) :
    Continuous fun y : ℤ_[p] ↦ aeval (ρ (inl (ofAdd (b * y)))) q v := by
  have h (y : ℤ_[p]) : aeval (ρ (inl (ofAdd (b * y)))) q v =
      ∑ i ∈ range (q.natDegree + 1), q.coeff i • ρ (inl (ofAdd ((i : ℚ_[p]) * (b * y)))) v := by
    rw [aeval_eq_sum_range, LinearMap.sum_apply]
    simp [map_inl_natCast_mul]
  simp only [h]
  exact continuous_finsetSum _ fun i _ ↦ ((hv.comp (continuous_const.mul
    (continuous_const.mul continuous_subtypeVal))).const_smul _)

/-- A polynomial expression in `u(b y)` that vanishes on `v` for the natural numbers `y` of an
open subset of `ℤ_p` vanishes for all `y` in that subset. -/
private lemma aeval_map_inl_mul_apply_eq_zero {v : V}
    (hv : Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) (b : ℚ_[p]) (q : L[X])
    {s : Set ℤ_[p]} (hs : IsOpen s)
    (h : ∀ c : ℕ, (c : ℤ_[p]) ∈ s → aeval (ρ (inl (ofAdd b)) ^ c) q v = 0) {y : ℤ_[p]}
    (hy : y ∈ s) : aeval (ρ (inl (ofAdd (b * y)))) q v = 0 := by
  have hclosed : IsClosed {y : ℤ_[p] | aeval (ρ (inl (ofAdd (b * y)))) q v = 0} :=
    isClosed_singleton.preimage (continuous_aeval_map_inl_apply ρ hv b q)
  refine hclosed.closure_subset_iff.mpr ?_
    (Dense.open_subset_closure_inter PadicInt.denseRange_natCast hs hy)
  rintro _ ⟨hcs, c, rfl⟩
  simpa [mul_comm b, map_inl_natCast_mul] using h c hcs

/-- If `(u(b) - 1)^k v = 0` and `x ↦ u(x) v` is continuous, then `(u(b y) - 1)^k v = 0` for every
`y ∈ ℤ_p`. -/
theorem sub_one_pow_map_inl_mul_apply_eq_zero {v : V}
    (hv : Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) {b : ℚ_[p]} {k : ℕ}
    (hb : ((ρ (inl (ofAdd b)) - 1) ^ k) v = 0) (y : ℤ_[p]) :
    ((ρ (inl (ofAdd (b * y))) - 1) ^ k) v = 0 := by
  have := aeval_map_inl_mul_apply_eq_zero ρ hv b ((X - 1) ^ k) isOpen_univ (fun c _ ↦ ?_)
    (Set.mem_univ y)
  · simpa using this
  · simpa [← map_inl_natCast_mul] using
      sub_one_pow_map_inl_natCast_mul_apply_eq_zero ρ hb c le_rfl

/-- `diag(a, 1)` with `‖a‖ = 1` preserves the condition `(u(p^n) - 1)^k v = 0`. -/
private lemma sub_one_pow_map_inr_apply_eq_zero {v : V}
    (hv : Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) {a : ℚ_[p]ˣ} (ha : ‖(a : ℚ_[p])‖ = 1)
    {n k : ℕ} (hn : ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) v = 0) :
    ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) (ρ (inr a) v) = 0 := by
  have h := ((semiconjBy_map_inr_map_inl ρ a ((p : ℚ_[p]) ^ n * (a : ℚ_[p])⁻¹)).sub_right
    (SemiconjBy.one_right _)).pow_right k
  have hx : (a : ℚ_[p]) * ((p : ℚ_[p]) ^ n * (a : ℚ_[p])⁻¹) = (p : ℚ_[p]) ^ n := by
    field_simp [a.ne_zero]
  rw [hx] at h
  have hy := sub_one_pow_map_inl_mul_apply_eq_zero ρ hv hn
    (Padic.lift (a : ℚ_[p])⁻¹ (by simp [ha]))
  rw [PadicInt.coe_lift] at hy
  rw [← mul_apply_eq_comp, ← h.eq, mul_apply_eq_comp, hy, map_zero]

/-- `P`-finiteness is stable under `diag(a, 1)` with `‖a‖ = 1`. -/
private lemma map_inr_apply_mem_mirabolicFinite
    (hρ : ∀ v : V, Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) {a : ℚ_[p]ˣ}
    (ha : ‖(a : ℚ_[p])‖ = 1) {v : V} (hv : v ∈ ρ.mirabolicFinite) :
    ρ (inr a) v ∈ ρ.mirabolicFinite := by
  obtain ⟨⟨n, k, hn⟩, hfin⟩ := hv
  refine ⟨⟨n, k, sub_one_pow_map_inr_apply_eq_zero ρ (hρ v) ha hn⟩, ?_⟩
  have h := hfin.apply (PadicInt.mkUnits ha)
  simpa only [MonoidHom.comp_apply, AffineGroup.map_inr, units_map_mkUnits] using h

/-- The infinite-slope condition is stable under `diag(a, 1)` with `‖a‖ = 1`: the sum
`∑_{i < p^n} u(i a⁻¹)` is a multiple of `∑_{i < p^n} u(i)` when `a⁻¹` is a natural number prime
to `p`, and such numbers are dense in `ℤ_p^×`. -/
private lemma map_inr_apply_mem_infiniteSlope
    (hρ : ∀ v : V, Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) {a : ℚ_[p]ˣ}
    (ha : ‖(a : ℚ_[p])‖ = 1) {v : V} (hv : v ∈ ρ.infiniteSlope) :
    ρ (inr a) v ∈ ρ.infiniteSlope := by
  obtain ⟨n, k, m, hv⟩ := hv
  refine ⟨n, k, m, ?_⟩
  set A := ρ (inl (ofAdd (1 : ℚ_[p])))
  set w := ρ (AffineGroup.padicPhi p ^ m) v
  set P : L[X] := (∑ i ∈ range (p ^ n), X ^ i) ^ k
  rw [sum_pow_eq_aeval] at hv ⊢
  have hs : SemiconjBy (ρ (inr a)) (ρ (inl (ofAdd (a : ℚ_[p])⁻¹))) A := by
    simpa [mul_inv_cancel₀ a.ne_zero] using semiconjBy_map_inr_map_inl ρ a (a : ℚ_[p])⁻¹
  have hs' : SemiconjBy (ρ (inr a)) (aeval (ρ (inl (ofAdd (a : ℚ_[p])⁻¹))) P) (aeval A P) := by
    simpa only [aeval_eq_smeval] using hs.smeval_right P
  rw [← mul_apply_eq_comp (ρ _), (commute_map_padicPhi_zpow_map_inr ρ m a).eq,
    mul_apply_eq_comp, ← mul_apply_eq_comp _ (ρ (inr a)), ← hs'.eq, mul_apply_eq_comp]
  refine (map_eq_zero_iff _ (ρ.apply_bijective _).injective).mpr ?_
  have hc := aeval_map_inl_mul_apply_eq_zero ρ (hρ w) 1 P
    (IsUltrametricDist.isOpen_sphere (0 : ℤ_[p]) one_ne_zero) (fun c hc ↦ ?_)
    (y := Padic.lift (a : ℚ_[p])⁻¹ (by simp [ha])) (by simp [PadicInt.norm_def, ha])
  · simpa [PadicInt.coe_lift] using hc
  · have hcop : c.Coprime (p ^ n) := (PadicInt.norm_natCast_eq_one_iff.mp
      (by simpa using hc)).symm.pow_right n
    have h := Module.End.aeval_apply_eq_zero_of_dvd (f := A) (pow_dvd_pow_of_dvd
      (geom_sum_dvd_geom_sum_pow_of_coprime (X : L[X]) hcop) k) hv
    simpa [P, ← pow_mul] using h

/-- The space of vectors of infinite slope is `P`-stable when the orbit maps `x ↦ u(x) v` on
`ℚ_p` are continuous. -/
theorem apply_mem_infiniteSlope
    (hρ : ∀ v : V, Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) (g : AffineGroup ℚ_[p])
    {v : V} (hv : v ∈ ρ.infiniteSlope) : ρ g v ∈ ρ.infiniteSlope :=
  apply_mem_of_forall ρ (fun b _ ↦ map_inl_apply_mem_infiniteSlope ρ b)
    (fun _ ha _ ↦ map_inr_apply_mem_infiniteSlope ρ hρ ha)
    (fun j _ ↦ map_padicPhi_zpow_apply_mem_infiniteSlope ρ j) g hv

/-- **Infinite slope from `P`-finiteness** (Dospinescu–Le Bras, Remarque 7.5). If
`(u(p^n) - 1)^k v = 0`, `b ∈ ℚ_p` and `p^m b ∈ ℤ_p`, then
`(∑_{i < p^N} u(i))^k diag(p^m, 1) (1 - u(b))^k v = 0` for every `N ≥ m + n`. -/
theorem sum_pow_apply_padicPhi_zpow_one_sub_pow_eq_zero
    (hρ : ∀ v : V, Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) {n k : ℕ} {v : V}
    (hv : ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) v = 0) (b : ℚ_[p]) {m : ℤ}
    (hm : ‖(p : ℚ_[p]) ^ m * b‖ ≤ 1) {N : ℕ} (hN : m + n ≤ N) :
    ((∑ i ∈ range (p ^ N), ρ (inl (ofAdd (i : ℚ_[p])))) ^ k)
      (ρ (AffineGroup.padicPhi p ^ m) (((1 - ρ (inl (ofAdd b))) ^ k) v)) = 0 := by
  set A := ρ (inl (ofAdd (1 : ℚ_[p])))
  set w := ρ (AffineGroup.padicPhi p ^ m) v
  set c := (p : ℚ_[p]) ^ m * b
  set S := ∑ i ∈ range (p ^ N), ρ (inl (ofAdd (i : ℚ_[p])))
  set P : L[X] := ∑ i ∈ range (p ^ N), X ^ i
  have hw : ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ N))) - 1) ^ k) w =  0 :=
    sub_one_pow_apply_padicPhi_zpow_eq_zero ρ hv (by omega)
  -- `φ^m (1 - u(b))^k = (1 - u(c))^k φ^m` and `(1 - u(c))^k` commutes with `S^k`.
  have h₁ := ((SemiconjBy.one_right (ρ (AffineGroup.padicPhi p ^ m))).sub_right
    (semiconjBy_map_padicPhi_zpow ρ m b)).pow_right k
  have h₂ : Commute (S ^ k) ((1 - ρ (inl (ofAdd c))) ^ k) :=
    (((Commute.one_right _).sub_right (Commute.sum_left _ _ _ fun i _ ↦
      commute_map_inl ρ _ _)).pow_pow k k)
  rw [← mul_apply_eq_comp (ρ _), h₁.eq, mul_apply_eq_comp, ← mul_apply_eq_comp,
    h₂.eq, mul_apply_eq_comp]
  -- The vector `(1 - u(y))^k S^k w` vanishes for natural `y`, hence for all `y ∈ ℤ_p`.
  have h := aeval_map_inl_mul_apply_eq_zero ρ (hρ ((S ^ k) w)) 1 ((1 - X) ^ k) isOpen_univ
    (fun y _ ↦ ?_) (Set.mem_univ (Padic.lift c hm))
  · simpa [PadicInt.coe_lift] using h
  · have hA : A ^ p ^ N = ρ (inl (ofAdd ((p : ℚ_[p]) ^ N))) := by
      rw [← map_inl_natCast_mul, mul_one, Nat.cast_pow]
    have hdvd : ((X : L[X]) ^ p ^ N - 1) ^ k ∣ (1 - X ^ y) ^ k * P ^ k := by
      rw [← mul_pow]
      refine pow_dvd_pow_of_dvd ?_ k
      rw [← mul_geom_sum]
      refine mul_dvd_mul ?_ (dvd_refl _)
      rw [← neg_sub ((X : L[X]) ^ y) 1]
      exact (sub_one_dvd_pow_sub_one (X : L[X]) y).neg_right
    have h := Module.End.aeval_apply_eq_zero_of_dvd (f := A) hdvd (by simpa [hA] using hw)
    rw [show S = aeval A P from sum_map_inl_natCast_eq_aeval ρ _]
    simpa [aeval_mul] using h

/-- If `(u(p^n) - 1)^k v = 0`, then `(1 - u(b))^k v` has infinite slope for every `b ∈ ℚ_p`. -/
theorem one_sub_pow_apply_mem_infiniteSlope
    (hρ : ∀ v : V, Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) {n k : ℕ} {v : V}
    (hv : ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) v = 0) (b : ℚ_[p]) :
    ((1 - ρ (inl (ofAdd b))) ^ k) v ∈ ρ.infiniteSlope := by
  obtain ⟨m, hm⟩ := Padic.exists_forall_norm_pow_mul_le_one fun _ : Unit ↦ b
  exact ⟨m + n, k, m, sum_pow_apply_padicPhi_zpow_one_sub_pow_eq_zero ρ hρ hv b
    (by simpa using hm ()) (by simp)⟩

end Topological

section Complete

variable {p : ℕ} [Fact p.Prime] {L V : Type*} [NontriviallyNormedField L] [CompleteSpace L]
  [AddCommGroup V] [Module L V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul L V] [T2Space V] (ρ : Representation L (AffineGroup ℚ_[p]) V)

/-- If `(u(b) - 1)^k v = 0` and `x ↦ u(x) v` is continuous, then every `u(b y)` with `y ∈ ℤ_p`
sends `v` into the span of the `u(b)^i v` with `i < k`. -/
private lemma map_inl_mul_apply_mem_span {v : V}
    (hv : Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) {b : ℚ_[p]} {k : ℕ}
    (hb : ((ρ (inl (ofAdd b)) - 1) ^ k) v = 0) (y : ℤ_[p]) :
    ρ (inl (ofAdd (b * y))) v ∈
      span L (Set.range fun i : Fin k ↦ (ρ (inl (ofAdd b)) ^ (i : ℕ)) v) := by
  set A := ρ (inl (ofAdd b))
  set F := span L (Set.range fun i : Fin k ↦ (A ^ (i : ℕ)) v)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : v = 0 := by simpa using hb
    simp
  have : FiniteDimensional L F := FiniteDimensional.span_of_finite L (Set.finite_range _)
  set q : L[X] := (X - 1) ^ k
  have hq : q.Monic := by simpa [q] using (monic_X_sub_C (1 : L)).pow k
  have hqdeg : q.natDegree = k := by
    have h1 : ((X : L[X]) - 1).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : L)
    simp [q, h1]
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hqdeg; omega
  have hqv : aeval A q v = 0 := by simpa [q] using hb
  -- Every `A^c v` lies in `F`: reduce `X^c` modulo `q`.
  have hnat (c : ℕ) : (A ^ c) v ∈ F := by
    have h : (A ^ c) v = aeval A ((X ^ c : L[X]) %ₘ q) v := by
      conv_lhs => rw [← aeval_X_pow (R := L), ← modByMonic_add_div (X ^ c : L[X]) q]
      rw [map_add, LinearMap.add_apply,
        Module.End.aeval_apply_eq_zero_of_dvd (dvd_mul_right q _) hqv, add_zero]
    rw [h, aeval_eq_sum_range' ((natDegree_modByMonic_lt _ hq hq1).trans_eq hqdeg),
      LinearMap.sum_apply]
    exact sum_mem fun i hi ↦ smul_mem _ _ (subset_span ⟨⟨i, mem_range.mp hi⟩, rfl⟩)
  have hclosed : IsClosed {y : ℤ_[p] | ρ (inl (ofAdd (b * y))) v ∈ F} :=
    F.isClosed_of_finiteDimensional.preimage
      (hv.comp (continuous_const.mul continuous_subtypeVal))
  exact PadicInt.denseRange_natCast.induction_on y hclosed fun c ↦ by
    simpa [mul_comm b, map_inl_natCast_mul] using hnat c

/-- `P`-finiteness is stable under the unipotent elements. Write `W` for the span of the
`diag(ℤ_p^×, 1)`-orbit of `v`; every vector of `W` is killed by `(u(p^n) - 1)^k`, so `u(p^n ℤ_p)`
maps `W` into a finite-dimensional space `F`. For `‖a‖ = 1`, write `a = r + p^e a₁` with
`0 ≤ r < p^e` and `p^e b ∈ p^n ℤ_p`; then `diag(a, 1) u(b) v = u(r b) u(p^n y) diag(a, 1) v`
lies in the finite-dimensional space `∑_{r < p^e} u(r b) F`. -/
private lemma map_inl_apply_mem_mirabolicFinite
    (hρ : ∀ v : V, Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) (b : ℚ_[p]) {v : V}
    (hv : v ∈ ρ.mirabolicFinite) : ρ (inl (ofAdd b)) v ∈ ρ.mirabolicFinite := by
  obtain ⟨⟨n, k, hn⟩, hfin⟩ := hv
  set A := ρ (inl (ofAdd ((p : ℚ_[p]) ^ n)))
  refine ⟨⟨n, k, ?_⟩, ?_⟩
  · rw [← mul_apply_eq_comp,
      (((commute_map_inl ρ _ b).sub_left (Commute.one_left _)).pow_left k).eq,
      mul_apply_eq_comp, hn, map_zero]
  rw [isGFinite_comp_map_comp_inr_iff] at hfin ⊢
  set W := span L ((fun a : ℚ_[p]ˣ ↦ ρ (inr a) v) '' {a | ‖(a : ℚ_[p])‖ = 1})
  have hW : W ≤ LinearMap.ker ((A - 1) ^ k) := span_le.mpr <| by
    rintro _ ⟨a, ha, rfl⟩
    exact sub_one_pow_map_inr_apply_eq_zero ρ (hρ v) ha hn
  set F := ⨆ i : Fin k, W.map (A ^ (i : ℕ))
  have hF {w : V} (hw : w ∈ W) (y : ℤ_[p]) :
      ρ (inl (ofAdd ((p : ℚ_[p]) ^ n * y))) w ∈ F := by
    refine span_le.mpr ?_ (map_inl_mul_apply_mem_span ρ (hρ w) (hW hw) y)
    rintro _ ⟨i, rfl⟩
    exact mem_iSup_of_mem i (mem_map_of_mem hw)
  obtain ⟨e, he⟩ := Padic.exists_forall_norm_pow_mul_le_one fun _ : Unit ↦ b * ((p : ℚ_[p]) ^ n)⁻¹
  replace he := he ()
  set H := ⨆ r : Fin (p ^ e), F.map (ρ (inl (ofAdd ((r : ℚ_[p]) * b))))
  refine Submodule.finiteDimensional_of_le (span_le.mpr ?_ : span L _ ≤ H)
  rintro _ ⟨a, ha, rfl⟩
  set α : ℤ_[p] := Padic.lift a (show ‖(a : ℚ_[p])‖ = 1 from ha).le
  obtain ⟨α₁, hα₁⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec e α)
  set y : ℤ_[p] := α₁ * Padic.lift ((p : ℚ_[p]) ^ e * (b * ((p : ℚ_[p]) ^ n)⁻¹)) he
  have hab : (a : ℚ_[p]) * b = (α.appr e : ℚ_[p]) * b + (p : ℚ_[p]) ^ n * y := by
    have h := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hα₁
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub, α,
      PadicInt.coe_lift] at h
    have hpn : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ p_ne_zero
    have hy : (p : ℚ_[p]) ^ n * y = (α₁ : ℚ_[p]) * (p : ℚ_[p]) ^ e * b := by
      simp only [y, PadicInt.coe_mul, PadicInt.coe_lift]
      field_simp
    rw [hy, h]
    ring
  simp only [SetLike.mem_coe]
  rw [← mul_apply_eq_comp, (semiconjBy_map_inr_map_inl ρ a b).eq, mul_apply_eq_comp, hab,
    map_inl_add, mul_apply_eq_comp]
  exact mem_iSup_of_mem ⟨α.appr e, PadicInt.appr_lt α e⟩
    (mem_map_of_mem (hF (subset_span ⟨a, ha, rfl⟩) y))

/-- The space `Π^{P-fin}` of `P`-finite vectors is `P`-stable when the orbit maps `x ↦ u(x) v` on
`ℚ_p` are continuous, over a complete nontrivially normed field `L` acting continuously on the
Hausdorff topological vector space `V`. -/
theorem apply_mem_mirabolicFinite
    (hρ : ∀ v : V, Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) (g : AffineGroup ℚ_[p])
    {v : V} (hv : v ∈ ρ.mirabolicFinite) : ρ g v ∈ ρ.mirabolicFinite :=
  apply_mem_of_forall ρ (fun b _ ↦ map_inl_apply_mem_mirabolicFinite ρ hρ b)
    (fun _ ha _ ↦ map_inr_apply_mem_mirabolicFinite ρ hρ ha)
    (fun j _ ↦ map_padicPhi_zpow_apply_mem_mirabolicFinite ρ j) g hv

/-- The space `Π_c^{P-fin}` is `P`-stable when the orbit maps `x ↦ u(x) v` on `ℚ_p` are
continuous, over a complete nontrivially normed field `L` acting continuously on the Hausdorff
topological vector space `V`. -/
theorem apply_mem_compactMirabolicFinite
    (hρ : ∀ v : V, Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) (g : AffineGroup ℚ_[p])
    {v : V} (hv : v ∈ ρ.compactMirabolicFinite) : ρ g v ∈ ρ.compactMirabolicFinite :=
  ⟨apply_mem_mirabolicFinite ρ hρ g hv.1, apply_mem_infiniteSlope ρ hρ g hv.2⟩

/-- **Compactly supported `P`-finite vectors** (Dospinescu–Le Bras, Remarque 7.5). Let `L` be a
complete nontrivially normed field acting continuously on the Hausdorff topological vector space
`V`, and let the orbit maps `x ↦ u(x) v` be continuous. If `v` is `P`-finite and
`(u(p^n) - 1)^k v = 0`, then `(1 - u(b))^k v` lies in `Π_c^{P-fin}` for every `b ∈ ℚ_p`. -/
theorem one_sub_pow_apply_mem_compactMirabolicFinite
    (hρ : ∀ v : V, Continuous fun x : ℚ_[p] ↦ ρ (inl (ofAdd x)) v) {n k : ℕ} {v : V}
    (hv : v ∈ ρ.mirabolicFinite) (hn : ((ρ (inl (ofAdd ((p : ℚ_[p]) ^ n))) - 1) ^ k) v = 0)
    (b : ℚ_[p]) : ((1 - ρ (inl (ofAdd b))) ^ k) v ∈ ρ.compactMirabolicFinite := by
  refine ⟨?_, one_sub_pow_apply_mem_infiniteSlope ρ hρ hn b⟩
  clear hn
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
    exact sub_mem ih (apply_mem_mirabolicFinite ρ hρ _ ih)

end Complete

end Representation
