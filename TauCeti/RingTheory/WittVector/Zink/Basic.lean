/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.WittVector.AdicLift
public import TauCeti.RingTheory.WittVector.Ideal.Decaying
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Zink's coefficient ring

Let `k` be a perfect ring of characteristic `p`, and let `π : R →+* k` be a surjection along whose
kernel `𝔞` the ring `R` is complete; the main example is a complete local ring with perfect
residue field `k`. Zink's coefficient ring `W^(R)` (Zink writes `W` with a hat) is the subring of
`W(R)` which is the sum of a canonical copy of `W(k)` and of Zink's ideal `W^(𝔞)` of the Witt
vectors with coordinates in `𝔞` tending to zero `𝔞`-adically (`WittVector.decayingIdeal`). It is the
coefficient ring of Dieudonné displays over `R`.

The canonical copy of `W(k)` is the image of a ring homomorphism

  `s : W(k) →+* W(R)`

(`TauCeti.WittVector.residueSection π hπ`) which is a section of the reduction
`W(π) : W(R) → W(k)` (`TauCeti.WittVector.map_residueSection`). No ring section `k → R` is needed;
for `R = W(k)` and `k ≠ 0` there is none, as `W(k)` does not have characteristic `p`. The
construction composes two canonical maps:

* the coefficient diagonal `Δ : W(k) → W(W(k))`, the unit of the cofree `δ`-ring on the `δ`-ring
  `W(k)` (`TauCeti.DeltaRing.toWittVector`), whose ghost components are the iterates of the
  Frobenius;
* `W(λ)`, for the unique ring homomorphism `λ : W(k) → R` over `k`
  (`TauCeti.WittVector.residueLift`).

So the `n`-th ghost component of `s x` is `λ (F^n x)`
(`TauCeti.WittVector.ghostComponent_residueSection`), `s` commutes with the Frobenius
(`TauCeti.WittVector.frobenius_residueSection`) and sends `[a]` to the Teichmüller representative
of `λ [a]` (`TauCeti.WittVector.residueSection_teichmuller`). That `W(π) ∘ s` is the identity is
the counit law `W(w₀) ∘ Δ = id` of the coefficient diagonal
(`WittVector.map_constantCoeff_toWittVector`).

Since `W^(𝔞)` is an ideal of `W(R)` and `s` is a ring homomorphism, the Witt vectors `x` with
`x - s (W(π) x) ∈ W^(𝔞)` form a subring `TauCeti.WittVector.zinkRing π hπ`, stable under the
Frobenius (`TauCeti.WittVector.frobenius_mem_zinkRing`, `TauCeti.WittVector.zinkRingFrobenius`).
Its elements are exactly the sums `s y + z` with `z ∈ W^(𝔞)`
(`TauCeti.WittVector.mem_zinkRing_iff_exists`). The reduction
`W^(R) → W(k)` (`TauCeti.WittVector.zinkRingReduction`) is surjective with kernel `W^(𝔞)`, and
`x ↦ (W(π) x, x - s (W(π) x))` is the canonical additive splitting `W^(R) ≃ W(k) × W^(𝔞)`
(`TauCeti.WittVector.zinkRingAddEquiv`).

For odd `p`, Zink's ring is also stable under the Verschiebung
(`TauCeti.WittVector.verschiebung_mem_zinkRing`). Since `V (F w) = V 1 * w` and the Frobenius of
`W(k)` is bijective, this reduces to `V 1 ∈ W^(R)`, that is to `p - V 1 ∈ W^(𝔞)`. The ghost
components of `p - V 1` are `(p, 0, 0, …)`, and for `p ≥ 3` the ghost equations force its `n`-th
coordinate to be divisible by `p ^ (n + 1)`
(`TauCeti.WittVector.pow_dvd_coeff_natCast_sub_verschiebung_one`). For `p = 2` the coordinates of
`2 - V 1` all have `2`-adic valuation one and the statement fails.

A ring homomorphism over `k` maps Zink's ring into Zink's ring
(`TauCeti.WittVector.map_mem_zinkRing`), and for `R = k` Zink's ring is all of `W(k)`
(`TauCeti.WittVector.zinkRing_eq_top`).

## Main definitions

* `TauCeti.WittVector.residueSection π hπ`: the canonical section `W(k) →+* W(R)` of `W(π)`.
* `TauCeti.WittVector.zinkRing π hπ`: Zink's coefficient ring `W^(R)`, a subring of `W(R)`.
* `TauCeti.WittVector.zinkRingReduction π hπ`: the reduction `W^(R) →+* W(k)`.
* `TauCeti.WittVector.zinkRingFrobenius π hπ`: the Frobenius endomorphism of `W^(R)`.
* `TauCeti.WittVector.zinkRingAddEquiv π hπ`: the additive splitting `W^(R) ≃+ W(k) × W^(𝔞)`.

## Main results

* `TauCeti.WittVector.map_residueSection`: `s` is a section of the reduction `W(R) → W(k)`.
* `TauCeti.WittVector.mem_zinkRing_iff_exists`: `W^(R) = s(W(k)) + W^(𝔞)`.
* `TauCeti.WittVector.frobenius_mem_zinkRing`: `W^(R)` is stable under the Frobenius, and the
  reduction `W^(R) → W(k)` commutes with it
  (`TauCeti.WittVector.zinkRingReduction_zinkRingFrobenius`).
* `TauCeti.WittVector.verschiebung_mem_zinkRing`: for odd `p`, `W^(R)` is stable under the
  Verschiebung.
* `TauCeti.WittVector.zinkRingReduction_surjective`,
  `TauCeti.WittVector.zinkRingReduction_eq_zero_iff`: the reduction `W^(R) → W(k)` is surjective
  with kernel `W^(𝔞)`.

## References

* T. Zink, *The display of a formal p-divisible group*, Astérisque 278 (2002), §1.
* E. Lau, *Relations between Dieudonné displays and crystalline Dieudonné theory*, Algebra Number
  Theory 8 (2014), §1B.
-/

public section

noncomputable section

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k R R' : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  [CommRing R] [CommRing R']

local notation "𝕎" => _root_.WittVector p

/-! ### The coordinates of `p - V(1)` for odd `p` -/

/-- For `q ≥ 3`, the exponent `i + (i + 1) q ^ j` is at least `2 (i + j) + 1`. -/
private theorem two_mul_add_le_of_three_le {q : ℕ} (hq : 3 ≤ q) (i j : ℕ) :
    2 * (i + j) + 1 ≤ i + (i + 1) * q ^ j := by
  have h₁ : 2 * j + 1 ≤ q ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; nlinarith [Nat.one_le_pow j q (by omega)]
  nlinarith [Nat.one_le_pow j q (by omega)]

/-- For odd `p`, the `n`-th Witt coordinate of `p - V 1 ∈ W(ℤ)` is divisible by `p ^ (n + 1)`. -/
private theorem pow_dvd_coeff_natCast_sub_verschiebung_one_int (hp2 : p ≠ 2) (n : ℕ) :
    (p : ℤ) ^ (n + 1) ∣ ((p : 𝕎 ℤ) - verschiebung 1).coeff n := by
  -- The ghost components of `c = p - V 1` are `(p, 0, 0, …)`, so for `n ≥ 1`
  -- `p ^ n c_n = - ∑_(i < n) p ^ i c_i ^ p ^ (n - i)`, and by strong induction each term on the
  -- right is divisible by `p ^ (2 n + 1)` once `p ≥ 3`.
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  set c := (p : 𝕎 ℤ) - verschiebung 1
  have hgh (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (p : ℤ) ^ i * c.coeff i ^ p ^ (n - i) =
      ghostComponent n c := by
    rw [ghostComponent_apply, aeval_wittPolynomial]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | m
  · have h := hgh 0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one,
      Nat.sub_zero, c, map_sub, map_natCast, ghostComponent_zero_verschiebung, sub_zero] at h
    rw [h, zero_add, pow_one]
  · have h := hgh (m + 1)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one, map_sub, map_natCast,
      ghostComponent_verschiebung, map_one, mul_one, sub_self, add_eq_zero_iff_eq_neg] at h
    -- Every earlier term is divisible by `p ^ (m + 1) * p ^ (m + 2)`.
    have hsum : (p : ℤ) ^ (m + 1) * (p : ℤ) ^ (m + 2) ∣
        ∑ i ∈ Finset.range (m + 1), (p : ℤ) ^ i * c.coeff i ^ p ^ (m + 1 - i) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hi : i < m + 1 := Finset.mem_range.1 hi
      have hd := mul_dvd_mul_left ((p : ℤ) ^ i) (pow_dvd_pow_of_dvd (ih i hi) (p ^ (m + 1 - i)))
      rw [← pow_mul, ← pow_add] at hd
      rw [← pow_add]
      refine dvd_trans (pow_dvd_pow _ ?_) hd
      have := two_mul_add_le_of_three_le hp3 i (m + 1 - i)
      rw [Nat.add_sub_cancel' hi.le] at this
      omega
    rw [h, dvd_neg] at hsum
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))).1 hsum

/-- For odd `p` and every commutative ring `A`, the `n`-th Witt coordinate of `p - V 1 ∈ W(A)` is
divisible by `p ^ (n + 1)`. For `p = 2` this fails: over `ℤ` the coordinates of `2 - V 1` are
`2, -2, -6, -54, …`, each twice an odd number. -/
theorem pow_dvd_coeff_natCast_sub_verschiebung_one {A : Type*} [CommRing A] (hp2 : p ≠ 2)
    (n : ℕ) : (p : A) ^ (n + 1) ∣ ((p : 𝕎 A) - verschiebung 1).coeff n := by
  have h := map_dvd (Int.castRingHom A) (pow_dvd_coeff_natCast_sub_verschiebung_one_int hp2 n)
  rwa [map_pow, map_natCast, ← map_coeff, map_sub, map_natCast, map_verschiebung, map_one] at h

/-- For odd `p` and an ideal `𝔞` containing `p`, the Witt vector `p - V 1` lies in Zink's ideal
`W^(𝔞)`: its `n`-th coordinate lies in `𝔞 ^ (n + 1)`. -/
theorem natCast_sub_verschiebung_one_mem_decayingIdeal (hp2 : p ≠ 2) {𝔞 : Ideal R}
    (hp𝔞 : (p : R) ∈ 𝔞) : (p : 𝕎 R) - verschiebung 1 ∈ decayingIdeal p 𝔞 := by
  have hmem (n : ℕ) : ((p : 𝕎 R) - verschiebung 1).coeff n ∈ 𝔞 ^ (n + 1) := by
    obtain ⟨a, ha⟩ := pow_dvd_coeff_natCast_sub_verschiebung_one (A := R) hp2 n
    rw [ha]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp𝔞 _)
  refine mem_decayingIdeal_iff.2 ⟨fun n ↦ Ideal.pow_le_self n.succ_ne_zero (hmem n), fun m ↦ ?_⟩
  exact Filter.eventually_atTop.2 ⟨m, fun n hn ↦ Ideal.pow_le_pow_right (by omega) (hmem n)⟩

/-! ### The canonical section `W(k) → W(R)` -/

variable (π : R →+* k) (hπ : Function.Surjective π) [IsAdicComplete (RingHom.ker π) R]

/-- **The canonical section** `s : W(k) →+* W(R)` of the reduction `W(π) : W(R) → W(k)`, for a
surjection `π : R →+* k` onto a perfect ring of characteristic `p` along whose kernel `R` is
complete. It is `W(λ) ∘ Δ`, for the unique ring homomorphism `λ : W(k) →+* R` over `k`
(`TauCeti.WittVector.residueLift`) and the coefficient diagonal `Δ : W(k) →+* W(W(k))`, the unit
`TauCeti.DeltaRing.toWittVector` of the cofree `δ`-ring `W(W(k))`; its `n`-th ghost component is
`λ ∘ F^n` (`ghostComponent_residueSection`). -/
def residueSection : 𝕎 k →+* 𝕎 R :=
  (map (residueLift π hπ)).comp (DeltaRing.toWittVector p (𝕎 k))

/-- The defining formula of `residueSection π hπ`: `s x = W(λ) (Δ x)`. -/
theorem residueSection_apply (x : 𝕎 k) :
    residueSection π hπ x = map (residueLift π hπ) (DeltaRing.toWittVector p (𝕎 k) x) :=
  (rfl)

/-- The `n`-th ghost component of `s x` is `λ (F^n x)`. -/
@[simp]
theorem ghostComponent_residueSection (n : ℕ) (x : 𝕎 k) :
    ghostComponent n (residueSection π hπ x) = residueLift π hπ (frobenius^[n] x) := by
  rw [residueSection_apply, ghostComponent_map, DeltaRing.ghostComponent_toWittVector,
    frobenius_wittVector]

/-- The zeroth coordinate of `s x` is `λ x`. -/
@[simp]
theorem coeff_zero_residueSection (x : 𝕎 k) :
    (residueSection π hπ x).coeff 0 = residueLift π hπ x := by
  rw [residueSection_apply, map_coeff, DeltaRing.coeff_zero_toWittVector]

/-- `s` is a section of the reduction `W(π) : W(R) → W(k)`: by the counit law
`W(w₀) ∘ Δ = id` of the coefficient diagonal. -/
@[simp]
theorem map_residueSection (x : 𝕎 k) : map π (residueSection π hπ x) = x := by
  rw [residueSection_apply, ← RingHom.comp_apply (map π), ← map_comp, comp_residueLift,
    map_constantCoeff_toWittVector]

/-- `s` is a section of the reduction `W(π) : W(R) → W(k)`; the bundled form of
`map_residueSection`. -/
theorem map_comp_residueSection : (map π).comp (residueSection π hπ) = RingHom.id (𝕎 k) :=
  RingHom.ext (map_residueSection π hπ)

/-- `s` is injective, being a section of `W(π)`. -/
theorem residueSection_injective : Function.Injective (residueSection π hπ) :=
  Function.LeftInverse.injective (map_residueSection π hπ)

/-- `s` commutes with the Frobenius. -/
@[simp]
theorem frobenius_residueSection (x : 𝕎 k) :
    frobenius (residueSection π hπ x) = residueSection π hπ (frobenius x) := by
  have h := (DeltaRing.isDeltaMap_toWittVector p (𝕎 k)).map_frobenius x
  rw [frobenius_wittVector, frobenius_wittVector] at h
  rw [residueSection_apply, ← map_frobenius, ← h, residueSection_apply]

/-- `s` sends the Teichmüller representative `[a]` to the Teichmüller representative of
`λ [a] ∈ R`, the multiplicative lift of `a`. -/
@[simp]
theorem residueSection_teichmuller (a : k) :
    residueSection π hπ (teichmuller p a) = teichmuller p (residueLift π hπ (teichmuller p a)) := by
  rw [residueSection_apply,
    DeltaRing.toWittVector_eq_teichmuller (delta_teichmuller_wittVector a), map_teichmuller]

variable {π hπ} in
/-- `s` is natural: a ring homomorphism `f : R →+* R'` over `k` carries the section for `R` to the
section for `R'`. -/
theorem map_residueSection_of_comp_eq {π' : R' →+* k} (hπ' : Function.Surjective π')
    [IsAdicComplete (RingHom.ker π') R'] {f : R →+* R'} (hf : π'.comp f = π) (x : 𝕎 k) :
    map f (residueSection π hπ x) = residueSection π' hπ' x := by
  rw [residueSection_apply, residueSection_apply, ← RingHom.comp_apply (map f), ← map_comp,
    comp_residueLift_of_comp_eq hπ hπ' hf]

/-! ### Zink's ring -/

/-- **Zink's coefficient ring** `W^(R)`: the subring of `W(R)` of the Witt vectors `x` whose
difference `x - s (W(π) x)` with the canonical lift of their reduction lies in Zink's ideal
`W^(𝔞)` of Witt vectors with coordinates in `𝔞 = ker π` tending to zero `𝔞`-adically. Its elements
are the sums `s y + z` with `y ∈ W(k)` and `z ∈ W^(𝔞)` (`mem_zinkRing_iff_exists`). -/
def zinkRing : Subring (𝕎 R) where
  carrier := {x | x - residueSection π hπ (map π x) ∈ decayingIdeal p (RingHom.ker π)}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢
    have : x * y - residueSection π hπ (map π x) * residueSection π hπ (map π y) =
        y * (x - residueSection π hπ (map π x)) +
          residueSection π hπ (map π x) * (y - residueSection π hπ (map π y)) := by ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hy)
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
    convert add_mem hx hy using 1
    ring
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, map_neg] at hx ⊢
    convert neg_mem hx using 1
    ring

variable {π hπ}

/-- A Witt vector lies in Zink's ring exactly when it differs from the canonical lift of its
reduction by an element of `W^(𝔞)`. -/
theorem mem_zinkRing_iff {x : 𝕎 R} :
    x ∈ zinkRing π hπ ↔ x - residueSection π hπ (map π x) ∈ decayingIdeal p (RingHom.ker π) :=
  Iff.rfl

variable (π hπ) in
/-- The canonical lift `s y` of `y ∈ W(k)` lies in Zink's ring. -/
@[simp]
theorem residueSection_mem_zinkRing (y : 𝕎 k) : residueSection π hπ y ∈ zinkRing π hπ := by
  simp [mem_zinkRing_iff]

/-- Zink's ideal `W^(𝔞)` is contained in Zink's ring. -/
theorem mem_zinkRing_of_mem_decayingIdeal {x : 𝕎 R} (hx : x ∈ decayingIdeal p (RingHom.ker π)) :
    x ∈ zinkRing π hπ := by
  rwa [mem_zinkRing_iff, map_eq_zero_of_mem_decayingIdeal π hx, map_zero, sub_zero]

/-- **`W^(R) = s(W(k)) + W^(𝔞)`**: the elements of Zink's ring are the sums `s y + z` of a
canonical lift and an element of Zink's ideal. -/
theorem mem_zinkRing_iff_exists {x : 𝕎 R} :
    x ∈ zinkRing π hπ ↔
      ∃ y, ∃ z ∈ decayingIdeal p (RingHom.ker π), residueSection π hπ y + z = x := by
  refine ⟨fun hx ↦ ⟨map π x, _, hx, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨y, z, hz, rfl⟩
  exact add_mem (residueSection_mem_zinkRing π hπ y) (mem_zinkRing_of_mem_decayingIdeal hz)

/-- A Witt vector of Zink's ring that reduces to zero in `W(k)` lies in Zink's ideal `W^(𝔞)`. -/
theorem mem_decayingIdeal_of_mem_zinkRing {x : 𝕎 R} (hx : x ∈ zinkRing π hπ) (h : map π x = 0) :
    x ∈ decayingIdeal p (RingHom.ker π) := by
  simpa [mem_zinkRing_iff, h] using hx

/-- Zink's ring is stable under the Witt vector Frobenius. -/
theorem frobenius_mem_zinkRing {x : 𝕎 R} (hx : x ∈ zinkRing π hπ) :
    frobenius x ∈ zinkRing π hπ := by
  rw [mem_zinkRing_iff, map_frobenius, ← frobenius_residueSection, ← map_sub]
  exact frobenius_mem_decayingIdeal hx

omit hp [PerfectRing k p] [IsAdicComplete (RingHom.ker π) R] in
/-- The prime `p` lies in the kernel of `π`, since `k` has characteristic `p`. -/
private theorem natCast_mem_ker : (p : R) ∈ RingHom.ker π := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

variable (π hπ) in
/-- For odd `p`, the Verschiebung `V 1` lies in Zink's ring: it differs from `p` by an element of
`W^(𝔞)`. For `p = 2` this fails in general, for instance over `ℤ₂`, which is why Lau modifies
the Verschiebung of Zink's ring at `p = 2`. -/
theorem verschiebung_one_mem_zinkRing (hp2 : p ≠ 2) : verschiebung 1 ∈ zinkRing π hπ := by
  have h := mem_zinkRing_of_mem_decayingIdeal (hπ := hπ)
    (natCast_sub_verschiebung_one_mem_decayingIdeal hp2 (natCast_mem_ker (π := π)))
  simpa using sub_mem (natCast_mem (zinkRing π hπ) p) h

/-- For odd `p`, Zink's ring is stable under the Verschiebung. On `s(W(k))` this is
`V (s (F y)) = V (F (s y)) = V 1 * s y`, and `V` preserves `W^(𝔞)`. -/
theorem verschiebung_mem_zinkRing (hp2 : p ≠ 2) {x : 𝕎 R} (hx : x ∈ zinkRing π hπ) :
    verschiebung x ∈ zinkRing π hπ := by
  obtain ⟨y, z, hz, rfl⟩ := mem_zinkRing_iff_exists.1 hx
  rw [map_add]
  refine add_mem ?_ (mem_zinkRing_of_mem_decayingIdeal (verschiebung_mem_decayingIdeal_iff.2 hz))
  obtain ⟨y, rfl⟩ := (frobenius_bijective p k).surjective y
  rw [← frobenius_residueSection, ← one_mul (WittVector.frobenius _), verschiebung_mul_frobenius]
  exact mul_mem (verschiebung_one_mem_zinkRing π hπ hp2) (residueSection_mem_zinkRing π hπ y)

/-- A ring homomorphism `f : R →+* R'` over `k` maps Zink's ring of `R` into Zink's ring of
`R'`. -/
theorem map_mem_zinkRing {x : 𝕎 R} {π' : R' →+* k} (hπ' : Function.Surjective π')
    [IsAdicComplete (RingHom.ker π') R'] {f : R →+* R'} (hf : π'.comp f = π)
    (hx : x ∈ zinkRing π hπ) : map f x ∈ zinkRing π' hπ' := by
  have hmap : map π' (map f x) = map π x := by
    rw [← RingHom.comp_apply (map π'), ← map_comp, hf]
  rw [mem_zinkRing_iff, hmap, ← map_residueSection_of_comp_eq (hπ := hπ) hπ' hf, ← map_sub]
  refine map_mem_decayingIdeal f (fun a ha ↦ ?_) hx
  rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hf]
  exact ha

variable (π hπ) in
/-- For an injective `π`, that is for `R = k`, Zink's ring is all of `W(k)`. -/
theorem zinkRing_eq_top (hinj : Function.Injective π) : zinkRing π hπ = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ mem_zinkRing_iff.2 ?_
  have : x - residueSection π hπ (map π x) = 0 :=
    map_injective π hinj (by rw [map_sub, map_residueSection, sub_self, map_zero])
  rw [this]
  exact zero_mem _

/-! ### The reduction to `W(k)` and the additive splitting -/

variable (π hπ) in
/-- The reduction `W^(R) →+* W(k)` of Zink's ring, the restriction of `W(π)`. It is surjective
(`zinkRingReduction_surjective`) with kernel `W^(𝔞)` (`zinkRingReduction_eq_zero_iff`). -/
def zinkRingReduction : zinkRing π hπ →+* 𝕎 k :=
  (map π).comp (zinkRing π hπ).subtype

@[simp]
theorem zinkRingReduction_apply (x : zinkRing π hπ) : zinkRingReduction π hπ x = map π x :=
  (rfl)

variable (π hπ) in
/-- The reduction `W^(R) → W(k)` is surjective, split by the canonical section. -/
theorem zinkRingReduction_surjective : Function.Surjective (zinkRingReduction π hπ) :=
  fun y ↦ ⟨⟨_, residueSection_mem_zinkRing π hπ y⟩, map_residueSection π hπ y⟩

/-- The kernel of the reduction `W^(R) → W(k)` is Zink's ideal `W^(𝔞)`. -/
theorem zinkRingReduction_eq_zero_iff {x : zinkRing π hπ} :
    zinkRingReduction π hπ x = 0 ↔ (x : 𝕎 R) ∈ decayingIdeal p (RingHom.ker π) :=
  ⟨mem_decayingIdeal_of_mem_zinkRing x.property, map_eq_zero_of_mem_decayingIdeal π⟩

variable (π hπ) in
/-- The Frobenius of Zink's ring, the restriction of the Witt vector Frobenius of `W(R)`. -/
def zinkRingFrobenius : zinkRing π hπ →+* zinkRing π hπ :=
  (frobenius.comp (zinkRing π hπ).subtype).codRestrict _ fun x ↦ frobenius_mem_zinkRing x.property

@[simp]
theorem coe_zinkRingFrobenius (x : zinkRing π hπ) :
    (zinkRingFrobenius π hπ x : 𝕎 R) = frobenius (x : 𝕎 R) :=
  (rfl)

/-- The reduction `W^(R) → W(k)` commutes with the Frobenius. -/
theorem zinkRingReduction_zinkRingFrobenius (x : zinkRing π hπ) :
    zinkRingReduction π hπ (zinkRingFrobenius π hπ x) = frobenius (zinkRingReduction π hπ x) := by
  rw [zinkRingReduction_apply, zinkRingReduction_apply, coe_zinkRingFrobenius, map_frobenius]

variable (π hπ) in
/-- **The canonical additive splitting** `W^(R) ≃ W(k) × W^(𝔞)`, sending `x` to its reduction
`W(π) x` and to its difference `x - s (W(π) x)` with the canonical lift of that reduction. The
inverse sends `(y, z)` to `s y + z` (`zinkRingAddEquiv_symm_apply`). -/
def zinkRingAddEquiv : zinkRing π hπ ≃+ 𝕎 k × decayingIdeal p (RingHom.ker π) where
  toFun x := (map π x, ⟨x - residueSection π hπ (map π x), x.property⟩)
  invFun yz := ⟨residueSection π hπ yz.1 + yz.2,
    add_mem (residueSection_mem_zinkRing π hπ _) (mem_zinkRing_of_mem_decayingIdeal yz.2.property)⟩
  left_inv x := Subtype.ext (add_sub_cancel _ _)
  right_inv yz := by
    have hz := map_eq_zero_of_mem_decayingIdeal π yz.2.property
    refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [hz]
  map_add' x y := by
    refine Prod.ext (map_add _ _ _) (Subtype.ext ?_)
    simp only [Prod.snd_add, Submodule.coe_add, Subring.coe_add, map_add]
    ring

@[simp]
theorem zinkRingAddEquiv_apply_fst (x : zinkRing π hπ) :
    (zinkRingAddEquiv π hπ x).1 = map π x :=
  (rfl)

@[simp]
theorem zinkRingAddEquiv_apply_snd (x : zinkRing π hπ) :
    ((zinkRingAddEquiv π hπ x).2 : 𝕎 R) = x - residueSection π hπ (map π x) :=
  (rfl)

@[simp]
theorem zinkRingAddEquiv_symm_apply (yz : 𝕎 k × decayingIdeal p (RingHom.ker π)) :
    ((zinkRingAddEquiv π hπ).symm yz : 𝕎 R) = residueSection π hπ yz.1 + yz.2 :=
  (rfl)

end TauCeti.WittVector
