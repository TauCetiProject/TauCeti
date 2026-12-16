/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Basic

/-!
# Central powers for Weil actions with finite inertia image

A power of any element acts centrally on the finite inertia image. If the degree of
that element generates the entire degree image, the same power centralizes the Weil action.
The argument uses the conjugation action on the finite inertia image. Consequently two elements of
the same degree, such as two Frobenius lifts, act with a common nonzero power.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568.
-/

public section

namespace TauCeti.WeilDeligneParameter

variable {E W V : Type*} [Field E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] {deg : W →* Multiplicative ℤ} {q : ℕ}

/-- **A power of `r(Φ)` commuting with the inertia image.** If the image under `r` of the kernel
of the degree is finite, then for every `Φ` some nonzero power `r(Φ ^ d)` commutes with every
`r(i)`, `i ∈ ker deg`. -/
theorem exists_zpow_commute_of_finite (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) (Φ : W) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ i ∈ deg.ker, Commute (D.r (Φ ^ d)) (D.r i) := by
  have : Finite (D.r '' (deg.ker : Set W)) := hI.to_subtype
  let f : ℤ → D.r '' (deg.ker : Set W) → D.r '' (deg.ker : Set W) := fun n s ↦
    ⟨D.r (Φ ^ n) * s * D.r (Φ ^ n)⁻¹, by
      obtain ⟨i, hi, hs⟩ := s.property
      refine ⟨Φ ^ n * i * (Φ ^ n)⁻¹, (MonoidHom.normal_ker deg).conj_mem i hi (Φ ^ n), ?_⟩
      rw [map_mul, map_mul, hs]⟩
  obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨n₂ - n₁, sub_ne_zero.mpr hne.symm, fun i hi ↦ ?_⟩
  have h := congrArg Subtype.val (congrFun heq ⟨D.r i, i, hi, rfl⟩)
  simp only [f, ← map_mul] at h
  refine (commute_iff_eq _ _).mpr ?_
  calc D.r (Φ ^ (n₂ - n₁)) * D.r i
      = D.r (Φ ^ (-n₁)) * D.r (Φ ^ n₂ * i * (Φ ^ n₂)⁻¹) * D.r (Φ ^ n₂) := by
        simp only [← map_mul]
        congr 1
        group
    _ = D.r (Φ ^ (-n₁)) * D.r (Φ ^ n₁ * i * (Φ ^ n₁)⁻¹) * D.r (Φ ^ n₂) := by rw [h]
    _ = D.r i * D.r (Φ ^ (n₂ - n₁)) := by
        simp only [← map_mul]
        congr 1
        group

/-- If the degree of `Φ` generates the degree image, a nonzero power of `r(Φ)` centralizes
the entire Weil action when the inertia image is finite. -/
theorem exists_zpow_commute_r_of_range_eq_zpowers (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) {Φ : W}
    (hΦ : deg.range = Subgroup.zpowers (deg Φ)) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ w : W, Commute (D.r (Φ ^ d)) (D.r w) := by
  obtain ⟨d, hd, hcomm⟩ := D.exists_zpow_commute_of_finite hI Φ
  refine ⟨d, hd, fun w ↦ ?_⟩
  have hdegree : deg w ∈ Subgroup.zpowers (deg Φ) := by
    rw [← hΦ]
    exact MonoidHom.mem_range.mpr ⟨w, rfl⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hdegree
  have hi : (Φ ^ k)⁻¹ * w ∈ deg.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
  have hw : D.r w = D.r (Φ ^ k) * D.r ((Φ ^ k)⁻¹ * w) := by
    rw [← map_mul, mul_inv_cancel_left]
  rw [hw]
  exact ((Commute.zpow_zpow_self Φ d k).map D.r).mul_right (hcomm _ hi)

/-- **Common powers in one degree.** If the inertia image is finite, two elements `w` and `w'` of
the same degree act with a common nonzero power: `r(w) ^ n = r(w') ^ n` for some `n ≠ 0`. For two
Frobenius lifts this compares their eigenvalues, which agree after raising to the `n`-th power. -/
theorem exists_pow_r_eq_pow_r_of_deg_eq (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) {w w' : W} (h : deg w = deg w') :
    ∃ n : ℕ, n ≠ 0 ∧ D.r w ^ n = D.r w' ^ n := by
  obtain ⟨d, hd, hcomm⟩ := D.exists_zpow_commute_of_finite hI w'
  let u := D.r.asGroupHom
  -- `w ^ d = w' ^ d * i` with `i` in inertia, and `r(i)` has finite order.
  let i := (w' ^ d)⁻¹ * w ^ d
  have hi : i ∈ deg.ker := by simp [i, h]
  have : Finite (D.r '' (deg.ker : Set W)) := hI.to_subtype
  obtain ⟨k₁, k₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    fun k : ℤ ↦ (⟨D.r (i ^ k), i ^ k, deg.ker.zpow_mem hi k, rfl⟩ : D.r '' (deg.ker : Set W))
  have hM : u i ^ (k₂ - k₁) = 1 := by
    have hk : u (i ^ k₁) = u (i ^ k₂) := Units.ext <| by
      simpa only [u, Representation.asGroupHom_apply] using congrArg Subtype.val heq
    rw [zpow_sub, ← map_zpow, ← map_zpow, hk, mul_inv_cancel]
  have hc : Commute (u (w' ^ d)) (u i) :=
    Units.ext <| by
      simpa only [u, Units.val_mul, Representation.asGroupHom_apply] using (hcomm i hi).eq
  -- Hence `u w ^ m = u w' ^ m` for the nonzero integer `m = d (k₂ - k₁)`.
  have hw : w ^ d = w' ^ d * i := by simp [i]
  have hm : u w ^ (d * (k₂ - k₁)) = u w' ^ (d * (k₂ - k₁)) := by
    rw [zpow_mul, zpow_mul, ← map_zpow, ← map_zpow u w', hw, map_mul, hc.mul_zpow, hM, mul_one]
  have hm0 : d * (k₂ - k₁) ≠ 0 := mul_ne_zero hd (sub_ne_zero.mpr hne.symm)
  refine ⟨(d * (k₂ - k₁)).natAbs, Int.natAbs_ne_zero.mpr hm0, ?_⟩
  have hn : u w ^ (d * (k₂ - k₁)).natAbs = u w' ^ (d * (k₂ - k₁)).natAbs := by
    rcases Int.natAbs_eq (d * (k₂ - k₁)) with he | he
    · rwa [he, zpow_natCast, zpow_natCast] at hm
    · rwa [he, zpow_neg, zpow_neg, inv_inj, zpow_natCast, zpow_natCast] at hm
  simpa only [u, Units.val_pow_eq_pow_val, Representation.asGroupHom_apply] using
    congrArg Units.val hn

end TauCeti.WeilDeligneParameter
