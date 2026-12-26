/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Jacobson.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# Associated elements congruent modulo the Jacobson radical

If `z` lies in the Jacobson radical of a ring and `y ≡ x` modulo `x z`, then `x` and
`y` are associated: `y = x (1 + z c)`, and `1 + z c` is a unit. A typical use is an element `x`
of the Jacobson radical and `y ≡ x` modulo `x ^ n` with `n ≥ 2`, taking `z = x ^ (n - 1)`.

## Main results

* `TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson`: `x * z ∣ y - x` with `z` in the Jacobson
  radical makes `x` and `y` associated.
* `TauCeti.associated_map_pow_iff`: for `π` in the Jacobson radical and `N < h`, being `π ^ N` times
  a unit is detected modulo `π ^ h`.
-/

public section

namespace TauCeti

/-- If `z` lies in the Jacobson radical and `x * z ∣ y - x`, then `x` and `y` are associated:
`y = x (1 + z c)`, and `1 + z c` is a unit. -/
theorem associated_of_mul_dvd_sub_of_mem_jacobson {R : Type*} [Ring R] {x y z : R}
    (hz : z ∈ Ring.jacobson R) (h : x * z ∣ y - x) : Associated x y := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hz c).unit, ?_⟩
  rw [IsUnit.unit_spec, mul_add, mul_one, ← mul_assoc, ← hc, add_sub_cancel]

/-- Let `π` lie in the Jacobson radical and `N < h`, and let `f` be a surjective ring homomorphism
with kernel contained in `(π ^ h)`, such as the reduction modulo `π ^ h`. Then `a` is `π ^ N` times
a unit exactly when `f a` is `f π ^ N` times a unit. -/
theorem associated_map_pow_iff {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) {π : R} {N h : ℕ} (hker : RingHom.ker f ≤ Ideal.span {π ^ h})
    (hπ : π ∈ Ring.jacobson R) (hNh : N < h) {a : R} :
    Associated (f π ^ N) (f a) ↔ Associated (π ^ N) a := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ha ↦ by simpa using ha.map f⟩
  have hpow {k : ℕ} (hk : 0 < k) : π ^ k ∈ Ring.jacobson R := Ideal.pow_mem_of_mem _ hπ k hk
  have : IsLocalHom f := (RingHom.isLocalHom_iff_ker_le_jacobson hf).mpr <| hker.trans <|
    (Ideal.span_singleton_le_iff_mem _).mpr (hpow (by omega))
  obtain ⟨v, hv⟩ := hf u
  obtain ⟨w, rfl⟩ := (isUnit_map_iff f v).mp (hv ▸ u.isUnit)
  -- Now `a ≡ π ^ N * w` modulo `π ^ h = π ^ N * π ^ (h - N)`.
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp <| hker <|
    (RingHom.sub_mem_ker_iff f (x := a) (y := π ^ N * w)).mpr (by simp [hv, hu])
  refine (associated_mul_unit_right _ _ w.isUnit).trans
    (associated_of_mul_dvd_sub_of_mem_jacobson (hpow (Nat.sub_pos_of_lt hNh)) ⟨↑w⁻¹ * c, ?_⟩)
  rw [hc, ← pow_mul_pow_sub π hNh.le]
  linear_combination (-(π ^ N * π ^ (h - N) * c)) * w.mul_inv

end TauCeti

/-- In a commutative ring, if a finitely generated ideal `I` is contained in the radical of
`(a)` and in the Jacobson radical, then sufficiently high `I`-adic perturbations of `a` are
associated to `a`. Generalizes `exists_unit_of_sub_mem` from GromovWitten,
`GromovWitten/Algebra/SemilocalMoving.lean` (Apache 2.0), the local input to approximation of
rational sections needed for first Chern class descent. -/
theorem Ideal.exists_pow_associated_of_le_radical_span_singleton {R : Type*} [CommRing R]
    (I : Ideal R) (hfg : I.FG) (hI : I ≤ Ring.jacobson R) (a : R)
    (ha : I ≤ (Ideal.span {a}).radical) :
    ∃ n : ℕ, ∀ c : R, c - a ∈ I ^ n → Associated a c := by
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ha hfg
  refine ⟨n + 1, fun c hc ↦ ?_⟩
  have hpow : I ^ (n + 1) ≤ Ideal.span {a} * I := by
    rw [pow_succ]
    exact Ideal.mul_mono_left hn
  obtain ⟨z, hz, hza⟩ := Ideal.mem_span_singleton_mul.mp (hpow hc)
  exact TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson (hI hz) (dvd_of_eq hza)

/-- Simultaneous approximation up to associates. For ideals in the Jacobson radicals lying in the
radicals of the prescribed principal ideals, if the contractions are
pairwise coprime, one element of the source ring can realize all the prescribed images up
to units. For the moving step in first Chern class descent the maps are localizations of a
semilocal ring at distinct maximal ideals. Adapted from the Chinese remainder step of
`GromovWitten.Algebra.exists_unit_mul_isUnit_atPrime` in
`GromovWitten/Algebra/SemilocalMoving.lean` (Apache 2.0). -/
theorem TauCeti.exists_forall_associated_map_of_pairwise_isCoprime
    {R : Type*} {ι : Type*} [CommRing R] [Finite ι] {S : ι → Type*} [∀ i, CommRing (S i)]
    (f : ∀ i, R →+* S i) (J : ∀ i, Ideal (S i))
    (hcop : Pairwise fun i j ↦ IsCoprime ((J i).comap (f i)) ((J j).comap (f j)))
    (hjac : ∀ i, J i ≤ Ring.jacobson (S i))
    (a : ι → R) (ha : ∀ i, J i ≤ (Ideal.span {f i (a i)}).radical) :
    ∃ c : R, ∀ i, Associated (f i (a i)) (f i c) := by
  let I := fun i ↦ (Ideal.span {f i (a i)} * J i).comap (f i)
  have hle (i) : (J i).comap (f i) ≤ (I i).radical := by
    unfold I
    rw [← Ideal.comap_radical, Ideal.radical_mul]
    exact Ideal.comap_mono (le_inf (ha i) Ideal.le_radical)
  have hI : Pairwise fun i j ↦ IsCoprime (I i) (I j) := by
    intro i j hij
    rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.radical_eq_top, Ideal.radical_sup,
      Ideal.radical_eq_top]
    exact top_unique ((hcop hij).sup_eq.ge.trans (sup_le_sup (hle i) (hle j)))
  obtain ⟨c, hc⟩ := Ideal.exists_forall_sub_mem_ideal (I := I) hI a
  refine ⟨c, fun i ↦ ?_⟩
  have h := Ideal.mem_comap.mp (hc i : c - a i ∈ (Ideal.span {f i (a i)} * J i).comap (f i))
  rw [map_sub] at h
  obtain ⟨z, hz, he⟩ := Ideal.mem_span_singleton_mul.mp h
  exact TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson (hjac i hz) (dvd_of_eq he)
