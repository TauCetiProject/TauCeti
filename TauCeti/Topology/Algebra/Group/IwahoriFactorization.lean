/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character

/-!
# Strictly positive elements and the modulus

Let `N` and `N'` be subgroups of a topological group `G` and `φ : M → G` a homomorphism, for
instance the unipotent radicals of two opposite parabolic subgroups with common Levi subgroup `M`.
Let `K` be a subgroup of `G` with an Iwahori factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`, where
`K_M = φ⁻¹(K)` (`Subgroup.HasIwahoriFactorization`).

An element `a` of `M` is *strictly positive* if it is positive (`Subgroup.positiveSubmonoid`), some
power of `a` carries any given element of `N` into `K ∩ N`, and the powers of `a⁻¹` shrink `K ∩ N'`
to `1`. For `GL₂(ℚ_p)` with `N` upper and `N'` lower unitriangular and `K` the Iwahori subgroup,
`diag(p, 1)` is strictly positive.

Let `N` be nonarchimedean and `K ∩ N` compact and open in `N`, for instance `K` compact and open and
`N` closed, and let `a` be a positive element such that `φ a` normalizes `N` and `a⁻¹ K_M a ⊆ K_M`.
Then the index `[K : K ∩ a K a⁻¹]` is the inverse of the modulus of conjugation by `φ a` on `N`. For
this no Iwahori factorization is needed: it is enough that `K ⊆ (K ∩ N) (a K a⁻¹)` and that
conjugation by `a` maps `K ∩ N` into itself.

## Main definitions

* `Subgroup.IsStrictlyPositive`: strictly positive elements.

## Main results

* `Subgroup.IsStrictlyPositive.mul_left`, `Subgroup.IsStrictlyPositive.pow`: products with positive
  elements whose images commute, and powers.
* `Subgroup.IsStrictlyPositive.exists_pow_mul_mem_positiveSubmonoid`: every `m ∈ M` becomes positive
  after multiplication by a power of a strictly positive element.
* `Subgroup.conjModulus_mul_relIndex_eq_one_of_subset_mul`,
  `Subgroup.modulusChar_mul_relIndex_eq_one_of_subset_mul`: for `K ∩ N` compact open in `N`, the
  index `[K : K ∩ g K g⁻¹]` is the inverse of the modulus of `g` if `K ⊆ (K ∩ N) (g K g⁻¹)`, and `g`
  normalizes `N` and conjugates `K ∩ N` into itself. If `K` has an Iwahori factorization and `a` is
  positive with `a⁻¹ K_M a ⊆ K_M`, then `g = φ a` satisfies these conditions on `K`, by
  `Subgroup.HasIwahoriFactorization.subset_mul_conjAct_smul` and
  `Subgroup.conjAct_smul_inf_le_of_mem_positiveSubmonoid`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4 and Lemma 1.5.1.
-/

public section

open Topology
open scoped Pointwise

namespace Subgroup

variable {G M : Type*} [Group G] [Group M] {K N N' : Subgroup G} {φ : M →* G} {a : M}
  [TopologicalSpace G]

variable (K N N' φ a) in
/-- An element `a` of `M` is **strictly positive** if it is positive, every element of `N` is
carried into `K ∩ N` by conjugation by some power of `φ a`, and conjugation by the powers of
`(φ a)⁻¹` carries `K ∩ N'` into every neighbourhood of `1`. -/
structure IsStrictlyPositive : Prop where
  mem_positiveSubmonoid : a ∈ K.positiveSubmonoid N N' φ
  exists_pow_mul_mul_inv_mem : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N
  exists_inv_pow_mul_mul_mem :
    ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ n ∈ K ⊓ N', (φ a ^ k)⁻¹ * n * φ a ^ k ∈ U

/-- The product of a strictly positive element and a positive element is strictly positive if their
images in `G` commute. -/
theorem IsStrictlyPositive.mul_left {b : M} (ha : K.IsStrictlyPositive N N' φ a)
    (hb : b ∈ K.positiveSubmonoid N N' φ) (hab : Commute (φ a) (φ b)) :
    K.IsStrictlyPositive N N' φ (b * a) where
  mem_positiveSubmonoid := mul_mem hb ha.mem_positiveSubmonoid
  exists_pow_mul_mul_inv_mem n hn := by
    obtain ⟨k, hk⟩ := ha.exists_pow_mul_mul_inv_mem n hn
    refine ⟨k, ?_⟩
    have h := (mem_positiveSubmonoid_iff.1 (pow_mem hb k)).1 _ hk
    rw [map_mul, hab.symm.mul_pow]
    simpa [mul_assoc] using h
  exists_inv_pow_mul_mul_mem U hU := by
    obtain ⟨k, hk⟩ := ha.exists_inv_pow_mul_mul_mem U hU
    refine ⟨k, fun n hn ↦ ?_⟩
    have h := hk _ ((mem_positiveSubmonoid_iff.1 (pow_mem hb k)).2 n hn)
    rw [map_mul, hab.symm.mul_pow]
    simpa [mul_assoc] using h

/-- The positive powers of a strictly positive element are strictly positive. -/
theorem IsStrictlyPositive.pow (ha : K.IsStrictlyPositive N N' φ a) {n : ℕ} (hn : n ≠ 0) :
    K.IsStrictlyPositive N N' φ (a ^ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, pow_succ]
  exact ha.mul_left (pow_mem ha.mem_positiveSubmonoid n) ((Commute.self_pow a n).map φ)

/-- **Powers of a strictly positive element move every element into the positive ones.** Let `K` be
open with `K ∩ N` compact, and let `a` be strictly positive. If `φ a` normalizes `N` and `φ m`
normalizes `N` and `N'`, then `a ^ k * m` is positive for some `k`. For the common Levi subgroup `M`
of two opposite parabolic subgroups with unipotent radicals `N` and `N'`, this applies to every
`m ∈ M`. -/
theorem IsStrictlyPositive.exists_pow_mul_mem_positiveSubmonoid [SeparatelyContinuousMul G]
    (ha : K.IsStrictlyPositive N N' φ a) (hK : IsOpen (K : Set G))
    (hKN : IsCompact ((K ⊓ N : Subgroup G) : Set G)) (haN : φ a ∈ normalizer (N : Set G)) {m : M}
    (hmN : φ m ∈ normalizer (N : Set G)) (hmN' : φ m ∈ normalizer (N' : Set G)) :
    ∃ k : ℕ, a ^ k * m ∈ K.positiveSubmonoid N N' φ := by
  have hconj (g h : G) : Continuous fun x ↦ g * x * h :=
    (continuous_mul_const h).comp (continuous_const_mul g)
  have hpos (k : ℕ) := mem_positiveSubmonoid_iff.1 (pow_mem ha.mem_positiveSubmonoid k)
  simp only [map_pow] at hpos
  -- Some power of `a` carries the compact subset `m (K ∩ N) m⁻¹` of `N` into `K ∩ N`.
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, ∀ n ∈ K ⊓ N,
      φ a ^ k₁ * (φ m * n * (φ m)⁻¹) * (φ a ^ k₁)⁻¹ ∈ K ⊓ N := by
    have hmn {n : G} (hn : n ∈ K ⊓ N) := (mem_normalizer_iff.1 hmN n).1 hn.2
    obtain ⟨t, ht⟩ := (hKN.image (hconj (φ m) (φ m)⁻¹)).elim_finite_subcover
      (fun k : ℕ ↦ {x | φ a ^ k * x * (φ a ^ k)⁻¹ ∈ K}) (fun k ↦ hK.preimage (hconj _ _)) (by
        rintro _ ⟨n, hn, rfl⟩
        obtain ⟨k, hk⟩ := ha.exists_pow_mul_mul_inv_mem _ (hmn hn)
        exact Set.mem_iUnion.2 ⟨k, hk.1⟩)
    refine ⟨t.sup id, fun n hn ↦ ?_⟩
    obtain ⟨k, hkt, hk⟩ := Set.mem_iUnion₂.1 (ht ⟨n, hn, rfl⟩)
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := id) hkt)
    have h := (hpos l).1 _ ⟨hk, (mem_normalizer_iff.1 (pow_mem haN k) _).1 (hmn hn)⟩
    rw [hl, id, pow_add]
    simpa only [mul_assoc, mul_inv_rev] using h
  -- Some power of `a⁻¹` carries `K ∩ N'` into the neighbourhood `m K m⁻¹` of `1`.
  obtain ⟨k₂, hk₂⟩ := ha.exists_inv_pow_mul_mul_mem {x | (φ m)⁻¹ * x * φ m ∈ K}
    ((hK.preimage (hconj (φ m)⁻¹ (φ m))).mem_nhds (by simp [one_mem]))
  refine ⟨k₂ + k₁, mem_positiveSubmonoid_iff.2 ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩⟩
  · have h := (hpos k₂).1 _ (hk₁ n hn)
    simpa only [map_mul, map_pow, pow_add, mul_assoc, mul_inv_rev] using h
  · have hn := (hpos k₁).2 n hn
    have h : (φ m)⁻¹ * ((φ a ^ k₂)⁻¹ * ((φ a ^ k₁)⁻¹ * n * φ a ^ k₁) * φ a ^ k₂) * φ m ∈ K ⊓ N' :=
      ⟨hk₂ _ hn, (mem_normalizer_iff''.1 hmN' _).1 ((hpos k₂).2 _ hn).2⟩
    simpa only [map_mul, map_pow, add_comm k₂, pow_add, mul_assoc, mul_inv_rev] using h

section Modulus

variable [SeparatelyContinuousMul G] [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]

/-- **The index is the inverse of the modulus**: if `N` is nonarchimedean, `K ∩ N` is compact and
open in `N`, and `g` normalizes `N`, conjugates `K ∩ N` into itself and satisfies
`K ⊆ (K ∩ N) (g K g⁻¹)`, then `mod_N(g) [K : K ∩ g K g⁻¹] = 1`. -/
theorem conjModulus_mul_relIndex_eq_one_of_subset_mul {g : G}
    (hKo : IsOpen ((K ⊓ N).subgroupOf N : Set N)) (hKc : IsCompact ((K ⊓ N : Subgroup G) : Set G))
    (hg : (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct g • K : Subgroup G))
    (hgK : ConjAct.toConjAct g • (K ⊓ N) ≤ K ⊓ N) (hgN : g ∈ normalizer (N : Set G)) :
    N.conjModulus ⟨g, hgN⟩ * (ConjAct.toConjAct g • K).relIndex K = 1 := by
  rw [mul_eq_one_iff_inv_eq₀ (N.conjModulus_apply_pos ⟨g, hgN⟩).ne',
    conjModulus_apply_eq_indexRatio ⟨g, hgN⟩ inf_le_right hKo hKc, ← conjAct_smul_eq_map,
    inv_indexRatio, indexRatio_eq_relIndex_of_le hgK,
    relIndex_conjAct_smul_eq_of_subset_mul hg fun n hn ↦ (mem_normalizer_iff''.1 hgN n).1 hn]

/-- The coefficient form of `Subgroup.conjModulus_mul_relIndex_eq_one_of_subset_mul`, under the same
hypotheses on `K`, `N` and `g`: if the modulus of conjugation on `N` takes values in the powers of
`q` on a subgroup `P`, and `u` is a unit of `A` equal to `q`, then `δ(g) [K : K ∩ g K g⁻¹] = 1` in
`A` for the modulus character `δ` of `P` with coefficients in `A`. -/
theorem modulusChar_mul_relIndex_eq_one_of_subset_mul {g : G}
    (hKo : IsOpen ((K ⊓ N).subgroupOf N : Set N)) (hKc : IsCompact ((K ⊓ N : Subgroup G) : Set G))
    (hg : (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct g • K : Subgroup G))
    (hgK : ConjAct.toConjAct g • (K ⊓ N) ≤ K ⊓ N)
    {P : Subgroup G} (hP : P ≤ normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (hPq : ∀ p : P, ∃ k : ℤ, N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ k)
    {A : Type*} [Semiring A] {u : Aˣ} (hu : (u : A) = q) (hgP : g ∈ P) :
    (N.modulusChar hP hq hPq u ⟨g, hgP⟩ : A) * (ConjAct.toConjAct g • K).relIndex K = 1 :=
  N.modulusChar_mul_natCast_eq_one hP hq hPq hu
    (conjModulus_mul_relIndex_eq_one_of_subset_mul hKo hKc hg hgK (hP hgP))

end Modulus

end Subgroup
