/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Basic
import TauCeti.GroupTheory.Subgroup.FiniteImage
import TauCeti.LinearAlgebra.GeneralLinearGroup.FiniteImage

/-!
# Central powers for Weil actions with finite inertia image

A power of any element acts centrally on the finite inertia image. If the degree of
that element generates the entire degree image, the same power centralizes the Weil action.
The argument uses the conjugation action on the finite inertia image. Moreover, two elements of
the same degree, such as two Frobenius lifts, act with a common nonzero power: by the pigeonhole
principle on the finite inertia image.

In characteristic zero this shows that Frobenius semisimplicity can be tested on one lift of
Frobenius (`TauCeti.WeilDeligneParameter.isFrobeniusSemisimple_iff_of_range_eq_zpowers`).

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568.
-/

public section

namespace TauCeti.WeilDeligneParameter

variable {E W V : Type*} [Field E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] {deg : W →* Multiplicative ℤ} {q : ℕ}

omit [TopologicalSpace W] in
/-- If the degree of `Φ` generates the degree image, each element lies in a coset of the kernel of
the degree by a power of `Φ`. -/
private theorem exists_zpow_inv_mul_mem_ker {Φ : W} (hΦ : deg.range = Subgroup.zpowers (deg Φ))
    (w : W) : ∃ k : ℤ, (Φ ^ k)⁻¹ * w ∈ deg.ker := by
  have hdegree : deg w ∈ Subgroup.zpowers (deg Φ) := by
    rw [← hΦ]
    exact MonoidHom.mem_range.mpr ⟨w, rfl⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hdegree
  exact ⟨k, by rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hk, inv_mul_cancel]⟩

/-- If the degree of `Φ` generates the degree image, a nonzero power of `r(Φ)` centralizes
the entire Weil action when the inertia image is finite. -/
theorem exists_zpow_commute_r_of_range_eq_zpowers (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) {Φ : W}
    (hΦ : deg.range = Subgroup.zpowers (deg Φ)) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ w : W, Commute (D.r (Φ ^ d)) (D.r w) := by
  obtain ⟨d, hd, hcomm⟩ := D.r.exists_zpow_commute_of_finite_image deg.ker hI Φ
  refine ⟨d, hd, fun w ↦ ?_⟩
  obtain ⟨k, hi⟩ := exists_zpow_inv_mul_mem_ker hΦ w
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
  -- Every `w ^ k * (w' ^ k)⁻¹` lies in inertia, so two of them, `k₁ < k₂ = k₁ + n`, have the
  -- same image under `r`.
  obtain ⟨k₁, k₂, hlt, heq⟩ := hI.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ ↦ D.r (w ^ k * (w' ^ k)⁻¹)) fun k ↦ Set.mem_image_of_mem D.r (by simp [h])
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  refine ⟨n + 1, n.succ_ne_zero, ?_⟩
  calc D.r w ^ (n + 1)
      = D.r (w ^ k₁)⁻¹ * D.r (w ^ (k₁ + n + 1) * (w' ^ (k₁ + n + 1))⁻¹) *
          D.r (w' ^ (k₁ + n + 1)) := by
        simp only [← map_pow, ← map_mul]
        congr 1
        group
    _ = D.r (w ^ k₁)⁻¹ * D.r (w ^ k₁ * (w' ^ k₁)⁻¹) * D.r (w' ^ (k₁ + n + 1)) := by rw [heq]
    _ = D.r w' ^ (n + 1) := by
        simp only [← map_pow, ← map_mul]
        congr 1
        group

/-- **Frobenius semisimplicity can be tested on one lift.** Let the inertia image be finite, and let
the degree of `Φ` generate the degree image and be nonzero. In characteristic zero, a
finite-dimensional parameter is Frobenius semisimple if and only if `r(Φ)` is semisimple. -/
theorem isFrobeniusSemisimple_iff_of_range_eq_zpowers [CharZero E] [FiniteDimensional E V]
    (D : WeilDeligneParameter E W V deg q) (hI : (D.r '' (deg.ker : Set W)).Finite) {Φ : W}
    (hΦ : deg.range = Subgroup.zpowers (deg Φ)) (h0 : (deg Φ).toAdd ≠ 0) :
    D.IsFrobeniusSemisimple ↔ Module.End.IsSemisimple (D.r Φ) :=
  ⟨fun h ↦ h.isSemisimple h0, fun h ↦ D.isFrobeniusSemisimple_def.mpr fun w _ ↦
    D.r.isSemisimple_apply_of_finite_image deg.ker hI (exists_zpow_inv_mul_mem_ker hΦ) h w⟩

end TauCeti.WeilDeligneParameter
