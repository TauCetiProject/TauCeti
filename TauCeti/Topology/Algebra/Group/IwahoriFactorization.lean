/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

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
* `Subgroup.IsStrictlyPositive.eventually_forall_inv_pow_mul_mul_mem`: a neighbourhood of `1`
  contains the conjugates of `K ∩ N'` by all high powers of `(φ a)⁻¹`.
* `Subgroup.IsStrictlyPositive.eventually_pow_mul_mul_inv_mem`,
  `Subgroup.IsStrictlyPositive.eventually_forall_pow_mul_mul_inv_mem`: all high powers of `φ a`
  conjugate a given element of `N` into `K ∩ N`, and all of `C ∩ N` if `C` is compact and `K` open.
* `Subgroup.IsStrictlyPositive.comap`: strictly positive elements for preimages of subgroups.
* `Subgroup.conjModulus_mul_positiveIndex`, `Subgroup.modulusChar_mul_positiveIndex`: for `K ∩ N`
  compact open in `N`, the index character `a ↦ [K ∩ N : a (K ∩ N) a⁻¹]` of the positive elements is
  the inverse of the modulus.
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

open Filter Topology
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

/-- For a strictly positive element `a`, every neighbourhood of the identity contains the conjugates
by `(φ a ^ k)⁻¹` of all elements of `K ∩ N'`, for all large `k`. -/
theorem IsStrictlyPositive.eventually_forall_inv_pow_mul_mul_mem
    (ha : K.IsStrictlyPositive N N' φ a) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ k : ℕ in atTop, ∀ n' ∈ K ⊓ N', (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ U := by
  obtain ⟨j, hj⟩ := ha.exists_inv_pow_mul_mul_mem U hU
  filter_upwards [eventually_ge_atTop j] with k hk n' hn'
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [pow_add, mul_inv_rev, mul_assoc] using
    hj _ (inv_pow_mul_mul_mem_of_mem_positiveSubmonoid ha.mem_positiveSubmonoid i hn')

/-- For a strictly positive element `a` and `n ∈ N`, the conjugates of `n` by `φ a ^ k` lie in
`K ∩ N` for all large `k` (depending on `n`). -/
theorem IsStrictlyPositive.eventually_pow_mul_mul_inv_mem (ha : K.IsStrictlyPositive N N' φ a)
    {n : G} (hn : n ∈ N) : ∀ᶠ k : ℕ in atTop, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N :=
  let ⟨j, hj⟩ := ha.exists_pow_mul_mul_inv_mem n hn
  (eventually_ge_atTop j).mono fun _ hk ↦ Set.pow_mul_mul_inv_mem_of_le
    (mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).1 hk hj

/-- **Uniform contraction on compact sets.** Let `a` be strictly positive for the open subgroup `K`.
For every compact set `C`, the conjugates by `φ a ^ k` of all elements of `C ∩ N` lie in `K ∩ N` for
all large `k` (depending on `C`). -/
theorem IsStrictlyPositive.eventually_forall_pow_mul_mul_inv_mem [SeparatelyContinuousMul G]
    (ha : K.IsStrictlyPositive N N' φ a) (hK : IsOpen (K : Set G)) {C : Set G} (hC : IsCompact C) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ C ∩ N, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N := by
  simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply,
    mem_toSubmonoid] using
    hC.eventually_forall_apply_mem (H := N) (W := ⟨K, hK⟩) (L := (K ⊓ N).toSubmonoid)
      (f := fun k : ℕ ↦ (MulAut.conj (φ a ^ k)).toMonoidHom) (l := atTop)
      (.of_forall fun k _ hn ↦
        pow_mul_mul_inv_mem_of_mem_positiveSubmonoid ha.mem_positiveSubmonoid k hn)
      fun _ hn ↦ ha.eventually_pow_mul_mul_inv_mem hn.2

/-- **Pulling back strictly positive elements.** Let the topology of `G'` be induced by
`ψ : G' → G`, and let `ψ (φ' a') = φ a`. If `a` is strictly positive for `K`, `N` and `N'`, then
`a'` is strictly positive for their preimages in `G'`. -/
theorem IsStrictlyPositive.comap (ha : K.IsStrictlyPositive N N' φ a) {G' M' : Type*} [Group G']
    [TopologicalSpace G'] [Group M'] {ψ : G' →* G} (hψ : IsInducing ψ) {φ' : M' →* G'} {a' : M'}
    (haψ : ψ (φ' a') = φ a) :
    (K.comap ψ).IsStrictlyPositive (N.comap ψ) (N'.comap ψ) φ' a' where
  mem_positiveSubmonoid := by
    have h := mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid
    simp only [mem_positiveSubmonoid_iff, ← comap_inf, mem_comap, map_mul, map_inv, haψ]
    exact ⟨fun n hn ↦ h.1 _ hn, fun n hn ↦ h.2 _ hn⟩
  exists_pow_mul_mul_inv_mem n hn := by
    simpa only [← comap_inf, mem_comap, map_mul, map_inv, map_pow, haψ] using
      ha.exists_pow_mul_mul_inv_mem _ hn
  exists_inv_pow_mul_mul_mem U hU := by
    rw [hψ.nhds_eq_comap, map_one] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨k, hk⟩ := ha.exists_inv_pow_mul_mul_mem V hV
    exact ⟨k, fun n hn ↦ hVU <| by
      simpa only [Set.mem_preimage, map_mul, map_inv, map_pow, haψ] using hk _ hn⟩

section Modulus

variable [SeparatelyContinuousMul G] [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]

/-- **The index of a conjugate in `N` is the inverse of the modulus**: if `L` is a compact open
subgroup of `N`, and `g` normalizes `N` and conjugates `L` into itself, then
`mod_N(g) [L : g L g⁻¹] = 1`. -/
theorem conjModulus_mul_relIndex_conjAct_smul {L : Subgroup G} (hLN : L ≤ N)
    (hLo : IsOpen (L.subgroupOf N : Set N)) (hLc : IsCompact (L : Set G)) {g : G}
    (hg : ConjAct.toConjAct g • L ≤ L) (hgN : g ∈ normalizer (N : Set G)) :
    N.conjModulus ⟨g, hgN⟩ * (ConjAct.toConjAct g • L).relIndex L = 1 := by
  rw [mul_eq_one_iff_inv_eq₀ (N.conjModulus_apply_pos ⟨g, hgN⟩).ne',
    conjModulus_apply_eq_indexRatio ⟨g, hgN⟩ hLN hLo hLc, ← conjAct_smul_eq_map,
    inv_indexRatio, indexRatio_eq_relIndex_of_le hg]

/-- **The index character is the inverse of the modulus**: if `K ∩ N` is compact and open in `N`,
then `mod_N(φ a) [K ∩ N : a (K ∩ N) a⁻¹] = 1` for every positive `a` such that `φ a` normalizes
`N`. -/
theorem conjModulus_mul_positiveIndex (hKo : IsOpen ((K ⊓ N).subgroupOf N : Set N))
    (hKc : IsCompact ((K ⊓ N : Subgroup G) : Set G)) (a : K.positiveSubmonoid N N' φ)
    (haN : φ a ∈ normalizer (N : Set G)) :
    N.conjModulus ⟨φ a, haN⟩ * K.positiveIndex N N' φ a = 1 := by
  rw [positiveIndex_apply]
  exact conjModulus_mul_relIndex_conjAct_smul inf_le_right hKo hKc
    (conjAct_smul_inf_le_of_mem_positiveSubmonoid a.property) haN

/-- The coefficient form of `Subgroup.conjModulus_mul_positiveIndex`: if the modulus of conjugation
on `N` takes values in the powers of `q` on a subgroup `P` that contains `φ a`, and `u` is a unit of
`A` equal to `q`, then `δ(φ a) [K ∩ N : a (K ∩ N) a⁻¹] = 1` in `A` for the modulus character `δ` of
`P` with coefficients in `A`. -/
theorem modulusChar_mul_positiveIndex (hKo : IsOpen ((K ⊓ N).subgroupOf N : Set N))
    (hKc : IsCompact ((K ⊓ N : Subgroup G) : Set G)) (a : K.positiveSubmonoid N N' φ)
    {P : Subgroup G} (hP : P ≤ normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (hPq : ∀ p : P, ∃ k : ℤ, N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ k)
    {A : Type*} [Semiring A] {u : Aˣ} (hu : (u : A) = q) (haP : φ a ∈ P) :
    (N.modulusChar hP hq hPq u ⟨φ a, haP⟩ : A) * K.positiveIndex N N' φ a = 1 :=
  N.modulusChar_mul_natCast_eq_one hP hq hPq hu (conjModulus_mul_positiveIndex hKo hKc a (hP haP))

/-- **The index is the inverse of the modulus**: if `N` is nonarchimedean, `K ∩ N` is compact and
open in `N`, and `g` normalizes `N`, conjugates `K ∩ N` into itself and satisfies
`K ⊆ (K ∩ N) (g K g⁻¹)`, then `mod_N(g) [K : K ∩ g K g⁻¹] = 1`. -/
theorem conjModulus_mul_relIndex_eq_one_of_subset_mul {g : G}
    (hKo : IsOpen ((K ⊓ N).subgroupOf N : Set N)) (hKc : IsCompact ((K ⊓ N : Subgroup G) : Set G))
    (hg : (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct g • K : Subgroup G))
    (hgK : ConjAct.toConjAct g • (K ⊓ N) ≤ K ⊓ N) (hgN : g ∈ normalizer (N : Set G)) :
    N.conjModulus ⟨g, hgN⟩ * (ConjAct.toConjAct g • K).relIndex K = 1 := by
  rw [relIndex_conjAct_smul_eq_of_subset_mul hg fun n hn ↦ (mem_normalizer_iff''.1 hgN n).1 hn]
  exact conjModulus_mul_relIndex_conjAct_smul inf_le_right hKo hKc hgK hgN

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
