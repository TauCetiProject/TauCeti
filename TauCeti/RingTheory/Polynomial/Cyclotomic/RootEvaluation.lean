/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Testing polynomial divisibility by roots of unity

If a domain contains a primitive `n`th root, `n > 0`, evaluation at its `n`th roots of unity
detects divisibility by `X ^ n - 1`, even for coefficients in a smaller ring (monicity lets the
divisibility descend along an injective coefficient map). The shifted test generalizes
`New.Selmer.one_add_X_pow_sub_one_dvd` in `New/Congruences/Selmer/StickelbergerLine.lean` of
grh-lean (https://github.com/lsernau/grh-lean, at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
Adapted from [Tau Ceti PR #51607](https://github.com/TauCetiProject/TauCeti/pull/51607) by
@sqrt-of-2, at commit `9173d61ce6ddaa47194a1bc771acc526b96d65d1`.
-/

public section

namespace Polynomial

/-- Over a coefficient ring embedded in a domain containing a primitive `n`th root of unity, with
`n > 0`, vanishing at the `n`th roots of unity is equivalent to divisibility by `X ^ n - 1`.
The quotient has coefficients in the original ring. -/
theorem X_pow_sub_one_dvd_iff_forall_eval₂_eq_zero {R K : Type*}
    [CommRing R] [CommRing K] [IsDomain K] (P : R[X])
    (f : R →+* K) (hf : Function.Injective f) {n : ℕ} (hn : 0 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    X ^ n - 1 ∣ P ↔ ∀ z : K, z ^ n = 1 → P.eval₂ f z = 0 := by
  constructor
  · exact fun h z hz ↦ eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f z h (by simp [hz])
  · intro h
    obtain rfl | hP := eq_or_ne P 0
    · exact dvd_zero _
    have hm : (X ^ n - 1 : R[X]).Monic := by simpa using monic_X_pow_sub_C (1 : R) hn.ne'
    apply (map_dvd_map f hf hm).mp
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
      X_pow_sub_one_eq_prod hn hζ]
    classical
    let s := nthRootsFinset n (1 : K)
    have hmap : P.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hP
    have hs : s.val ≤ (P.map f).roots := by
      refine (Multiset.le_iff_subset s.nodup).mpr fun a ha ↦ ?_
      rw [mem_roots hmap, IsRoot.def, ← eval₂_eq_eval_map]
      exact h a ((mem_nthRootsFinset hn 1).mp (Finset.mem_def.mpr ha))
    exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hmap s.val).mpr hs

/-- Under the hypotheses of `X_pow_sub_one_dvd_iff_forall_eval₂_eq_zero`, divisibility by
`(1 + X) ^ n - 1` is equivalent to vanishing at `z - 1` for every `n`th root of unity `z`. -/
theorem one_add_X_pow_sub_one_dvd_iff_forall_eval₂_sub_one_eq_zero
    {R K : Type*} [CommRing R] [CommRing K] [IsDomain K] (P : R[X])
    (f : R →+* K) (hf : Function.Injective f)
    {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (1 + X) ^ n - 1 ∣ P ↔ ∀ z : K, z ^ n = 1 → P.eval₂ f (z - 1) = 0 := by
  have hshift : (X ^ n - 1 : R[X]).comp (X + C 1) = (1 + X) ^ n - 1 := by
    simp [sub_comp, pow_comp, add_comm]
  rw [← hshift, ← dvd_comp_X_sub_C_iff,
    X_pow_sub_one_dvd_iff_forall_eval₂_eq_zero _ f hf hn hζ]
  simp only [eval₂_comp, eval₂_sub, eval₂_X, C_1, eval₂_one]

end Polynomial
