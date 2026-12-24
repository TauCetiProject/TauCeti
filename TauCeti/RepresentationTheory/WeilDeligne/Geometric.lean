/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Mixed
public import TauCeti.RepresentationTheory.WeilDeligne.Basic

import TauCeti.NumberTheory.WeilNumber.Power
import TauCeti.NumberTheory.WeilNumber.Twist
import TauCeti.RepresentationTheory.Charpoly
import TauCeti.RepresentationTheory.WeilDeligne.FiniteInertia

/-!
# Geometric Weil representations

Let `ρ` be a representation of a group `W` on a finite-dimensional vector space `V` over a field
`E` of characteristic zero, and `q` a real number. Following Ciubotaru and Harris, `ρ` is
*geometric* relative to `q` (`Representation.IsGeometric`) if every eigenvalue of every `ρ(w)` is
a Weil `q`-number of some integer weight, that is if every `ρ(w)` is mixed (`TauCeti.IsMixed`).
For the local Weil group `W_F` of a local field with residue field `𝔽_q`, and a representation
with finite inertia image, this is the condition that the eigenvalues of a Frobenius lift are Weil
`q`-numbers of integer weights: they are algebraic, and each has all its complex conjugates of the
same absolute value `q ^ (w / 2)` for an integer `w`. The *weights* of `ρ` along an element `w` are
the weight multiset `TauCeti.weightMultiset q (ρ w)`.

Geometricity is stable under the linear operations, with the expected weights: it passes to
subrepresentations and quotients and holds for an extension exactly when it holds for both ends;
the weights of a direct sum are the union of the weights, those of a tensor product the sums, and
those of the contragredient the negatives.

For a raw Weil–Deligne parameter `D` (`TauCeti.WeilDeligneParameter`) with finite inertia image,
two elements of the same degree have a common nonzero power on `V`
(`TauCeti.WeilDeligneParameter.exists_pow_r_eq_pow_r_of_deg_eq`). Hence they are mixed together
and have the same weights, so neither the geometricity of the Weil action nor its weights depend
on the choice of the Frobenius lift, and geometricity may be tested on a single element whose
degree generates the degrees, such as one Frobenius lift
(`TauCeti.WeilDeligneParameter.isGeometric_r_iff_isMixed`). For the same reason the weight
decomposition of `V` under a Frobenius lift does not depend on the lift, and it is stable under `W`.

## Main definitions

* `Representation.IsGeometric ρ q`: every `ρ(w)` is mixed relative to `q`.

## Main results

* `Representation.isGeometric_trivial`: the trivial representation is geometric relative to every
  `q > 1`.
* `Representation.isMixed_apply_inv_iff`, `TauCeti.IsMixed.apply_zpow`: if `ρ(w)` is mixed, so are
  `ρ(w⁻¹)` and every `ρ(w ^ k)`.
* `Representation.isGeometric_iff_of_exact`, `Representation.isGeometric_prod_iff`,
  `Representation.IsGeometric.tprod`, `Representation.isGeometric_dual_iff`: the linear
  operations.
* `Representation.weightMultiset_prod_apply`, `Representation.weightMultiset_tprod_apply`,
  `Representation.weightMultiset_dual_apply`: their weights.
* `TauCeti.WeilDeligneParameter.isMixed_r_iff_of_deg_eq`,
  `TauCeti.WeilDeligneParameter.weightMultiset_r_eq_of_deg_eq`: with finite inertia image,
  elements of the same degree are mixed together and have the same weights.
* `TauCeti.WeilDeligneParameter.isGeometric_r_iff_isMixed`: with finite inertia image, the Weil
  action is geometric exactly when one element whose degree generates the degrees is mixed.
* `TauCeti.WeilDeligneParameter.weightPart_r_eq_of_deg_eq`,
  `TauCeti.WeilDeligneParameter.weightPart_r_le_comap`: with finite inertia image, elements of the
  same degree have the same weight parts, and these are stable under the Weil action.
* `TauCeti.WeilDeligneParameter.map_N_weightPart_r_le`: the monodromy operator carries the part of
  weight `k` of `r(x)` into the part of weight `k + 2 deg x`.

## References

* D. Ciubotaru, M. Harris, *Geometric local parameters and the purity of discrete series*,
  §2.3, Definition 2.5.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.1)–(1.2.2) and
  Stabilités (1.2.5).
-/

public section

open Module TauCeti

namespace Representation

section Monoid

variable {E W V V₁ V₂ : Type*} [Field E] [Algebra ℚ E] [Monoid W]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
  [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
  {ρ : Representation E W V} {σ : Representation E W V₁} {τ : Representation E W V₂} {q : ℝ}

/-- A representation `ρ` on a finite-dimensional vector space over a field of characteristic zero
is *geometric* relative to `q` if every `ρ(w)` is mixed relative to `q`: every eigenvalue of every
`ρ(w)` is a Weil `q`-number of some integer weight. -/
def IsGeometric (ρ : Representation E W V) (q : ℝ) : Prop :=
  ∀ w, IsMixed q (ρ w)

theorem isGeometric_iff : ρ.IsGeometric q ↔ ∀ w, IsMixed q (ρ w) :=
  (Iff.rfl)

/-- Every element acts by a mixed endomorphism on a geometric representation. -/
theorem IsGeometric.isMixed (h : ρ.IsGeometric q) (w : W) : IsMixed q (ρ w) :=
  isGeometric_iff.mp h w

/-- Every representation on the zero space is geometric. -/
@[simp]
theorem isGeometric_of_subsingleton [Subsingleton V] : ρ.IsGeometric q :=
  isGeometric_iff.mpr fun _ ↦ isMixed_of_subsingleton

variable (V) in
/-- The trivial representation is geometric relative to every `q > 1`: every eigenvalue is `1`. -/
theorem isGeometric_trivial (hq : 1 < q) : (trivial E W V).IsGeometric q :=
  isGeometric_iff.mpr fun _ ↦ (isMixed_iff_forall_mem_aroots (AlgebraicClosure E)).mpr
    fun _ hα ↦ ⟨0, by rw [eq_one_of_mem_roots_map_charpoly_trivial hα]; exact isWeilNumber_one hq⟩

/-- The restriction of a geometric representation along a monoid homomorphism is geometric. -/
theorem IsGeometric.comp {W' : Type*} [Monoid W'] (h : ρ.IsGeometric q) (f : W' →* W) :
    IsGeometric (ρ.comp f) q :=
  isGeometric_iff.mpr fun w ↦ h.isMixed (f w)

/-- A representation mapping injectively into a geometric one, such as a subrepresentation, is
geometric. -/
theorem IsGeometric.of_injective (h : ρ.IsGeometric q) (i : IntertwiningMap σ ρ)
    (hi : Function.Injective i) : σ.IsGeometric q :=
  isGeometric_iff.mpr fun w ↦
    (h.isMixed w).of_injective (i := i.toLinearMap) hi (i.isIntertwining' w).symm

/-- A representation onto which a geometric one maps surjectively, such as a quotient, is
geometric. -/
theorem IsGeometric.of_surjective (h : ρ.IsGeometric q) (π : IntertwiningMap ρ τ)
    (hπ : Function.Surjective π) : τ.IsGeometric q :=
  isGeometric_iff.mpr fun w ↦
    (h.isMixed w).of_surjective (π := π.toLinearMap) hπ (π.isIntertwining' w)

/-- **Geometricity along a short exact sequence.** If `0 → σ --i--> ρ --π--> τ → 0` is an exact
sequence of representations, which need not split, then `ρ` is geometric exactly when `σ` and `τ`
both are. -/
theorem isGeometric_iff_of_exact (i : IntertwiningMap σ ρ) (π : IntertwiningMap ρ τ)
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π) :
    ρ.IsGeometric q ↔ σ.IsGeometric q ∧ τ.IsGeometric q := by
  simp only [isGeometric_iff,
    isMixed_iff_of_charpoly_eq_mul (i.charpoly_apply_eq_mul_of_exact π hi hπ hex _), forall_and]

/-- A direct sum of representations is geometric exactly when both summands are. -/
@[simp]
theorem isGeometric_prod_iff : (σ.prod τ).IsGeometric q ↔ σ.IsGeometric q ∧ τ.IsGeometric q := by
  simp only [isGeometric_iff, prod_apply, isMixed_prodMap_iff, forall_and]

/-- A tensor product of geometric representations is geometric. -/
theorem IsGeometric.tprod (hσ : σ.IsGeometric q) (hτ : τ.IsGeometric q) :
    (σ.tprod τ).IsGeometric q :=
  isGeometric_iff.mpr fun w ↦ by
    rw [tprod_apply]
    exact (hσ.isMixed w).tensorProduct (hτ.isMixed w)

/-- The weights of a direct sum along `w` are the weights of the summands together. -/
@[simp]
theorem weightMultiset_prod_apply (w : W) :
    weightMultiset q (σ.prod τ w) = weightMultiset q (σ w) + weightMultiset q (τ w) := by
  rw [prod_apply, weightMultiset_prodMap]

/-- The weights of a tensor product of geometric representations along `w` are the sums of a
weight of each factor, with multiplicity. -/
theorem weightMultiset_tprod_apply (hσ : σ.IsGeometric q) (hτ : τ.IsGeometric q) (w : W) :
    weightMultiset q (σ.tprod τ w) =
      (weightMultiset q (σ w) ×ˢ weightMultiset q (τ w)).map fun x ↦ x.1 + x.2 := by
  rw [tprod_apply, weightMultiset_tensorProduct (hσ.isMixed w) (hτ.isMixed w)]

end Monoid

section Group

variable {E W V : Type*} [Field E] [Algebra ℚ E] [Group W]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] {ρ : Representation E W V} {q : ℝ}

/-- `ρ(w⁻¹)` is mixed exactly when `ρ(w)` is. -/
@[simp]
theorem isMixed_apply_inv_iff (w : W) : IsMixed q (ρ w⁻¹) ↔ IsMixed q (ρ w) :=
  isMixed_iff_of_mul_eq_one (by rw [← map_mul, inv_mul_cancel, map_one])

/-- If `ρ(w)` is mixed, then so is `ρ(w ^ k)` for every integer `k`. -/
theorem _root_.TauCeti.IsMixed.apply_zpow {w : W} (h : IsMixed q (ρ w)) (k : ℤ) :
    IsMixed q (ρ (w ^ k)) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, map_pow]
    exact h.pow n
  · rw [zpow_neg, isMixed_apply_inv_iff, zpow_natCast, map_pow]
    exact h.pow n

/-- The weights of `ρ` along `w⁻¹` are the negatives of its weights along `w`. -/
@[simp]
theorem weightMultiset_apply_inv (w : W) :
    weightMultiset q (ρ w⁻¹) = (weightMultiset q (ρ w)).map Neg.neg :=
  weightMultiset_of_mul_eq_one (by rw [← map_mul, inv_mul_cancel, map_one])

/-- The weights of the contragredient representation along `w` are the negatives of those of `ρ`.
No geometricity is needed. -/
theorem weightMultiset_dual_apply (w : W) :
    weightMultiset q (ρ.dual w) = (weightMultiset q (ρ w)).map Neg.neg := by
  rw [weightMultiset_def, charpoly_dual_apply, ← weightMultiset_def, weightMultiset_apply_inv]

/-- The contragredient of a representation is geometric exactly when the representation is. -/
@[simp]
theorem isGeometric_dual_iff : ρ.dual.IsGeometric q ↔ ρ.IsGeometric q := by
  simp only [isGeometric_iff]
  refine forall_congr' fun w ↦ ?_
  rw [isMixed_iff_forall_mem_aroots (AlgebraicClosure E), charpoly_dual_apply,
    ← isMixed_iff_forall_mem_aroots (AlgebraicClosure E), isMixed_apply_inv_iff]

end Group

end Representation

/-! ### Independence of the Frobenius lift -/

namespace TauCeti.WeilDeligneParameter

variable {E W V : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] {deg : W →* Multiplicative ℤ} {q : ℕ}
  {q' : ℝ}

/-- If the inertia image is finite, two elements of the same degree, such as two Frobenius lifts,
act by endomorphisms that are mixed together. -/
theorem isMixed_r_iff_of_deg_eq (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) {w w' : W} (h : deg w = deg w') :
    IsMixed q' (D.r w) ↔ IsMixed q' (D.r w') := by
  obtain ⟨n, hn, hpow⟩ := D.exists_pow_r_eq_pow_r_of_deg_eq hI h
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp only [isMixed_of_subsingleton]
  by_cases hq : 0 ≤ q'
  · rw [← isMixed_pow_iff hn hq, hpow, isMixed_pow_iff hn hq]
  · exact iff_of_false (fun h' ↦ hq (zero_le_one.trans h'.one_lt.le))
      (fun h' ↦ hq (zero_le_one.trans h'.one_lt.le))

/-- If the inertia image is finite, two elements of the same degree, such as two Frobenius lifts,
have the same weights. -/
theorem weightMultiset_r_eq_of_deg_eq (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) {w w' : W} (h : deg w = deg w') :
    weightMultiset q' (D.r w) = weightMultiset q' (D.r w') := by
  obtain ⟨n, hn, hpow⟩ := D.exists_pow_r_eq_pow_r_of_deg_eq hI h
  by_cases hq : 0 ≤ q'
  · rw [← weightMultiset_pow hn hq, hpow, weightMultiset_pow hn hq]
  · rw [weightMultiset_of_le_one (by linarith), weightMultiset_of_le_one (by linarith)]

/-- **Geometricity is tested on one Frobenius lift.** If the inertia image is finite and the
degree of `Φ` generates the image of the degree, as for a Frobenius lift of a local Weil group,
then the Weil action is geometric exactly when `r(Φ)` is mixed. -/
theorem isGeometric_r_iff_isMixed (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) {Φ : W}
    (hΦ : deg.range = Subgroup.zpowers (deg Φ)) : D.r.IsGeometric q' ↔ IsMixed q' (D.r Φ) := by
  refine ⟨fun h ↦ h.isMixed Φ, fun h ↦ Representation.isGeometric_iff.mpr fun w ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, deg Φ ^ k = deg w :=
    Subgroup.mem_zpowers_iff.mp (hΦ ▸ MonoidHom.mem_range.mpr ⟨w, rfl⟩)
  rw [D.isMixed_r_iff_of_deg_eq hI (w' := Φ ^ k) (by rw [map_zpow, hk])]
  exact h.apply_zpow k

/-! ### The weight parts of the Weil action -/

/-- **The weight decomposition depends only on the degree.** If the inertia image is finite, two
elements of the same degree have the same weight parts, because they act on `V` with a common
nonzero power. -/
theorem weightPart_r_eq_of_deg_eq (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) {w w' : W} (h : deg w = deg w') (k : ℤ) :
    weightPart q' k (D.r w) = weightPart q' k (D.r w') := by
  obtain ⟨n, hn, hpow⟩ := D.exists_pow_r_eq_pow_r_of_deg_eq hI h
  by_cases hq : 0 ≤ q'
  · rw [← weightPart_pow hn hq, hpow, weightPart_pow hn hq]
  · -- For `q' < 0` there are no Weil `q'`-numbers, so the weight parts vanish.
    have hbot (F : End E V) : weightPart q' k F = ⊥ :=
      weightPart_eq_bot_iff.2 fun _ _ hα ↦ hq (zero_le_one.trans hα.one_lt.le)
    rw [hbot, hbot]

/-- If the inertia image is finite, the weight parts of every element are stable under the Weil
action. -/
theorem weightPart_r_le_comap (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) (x y : W) (k : ℤ) :
    weightPart q' k (D.r x) ≤ (weightPart q' k (D.r x)).comap (D.r y) := by
  -- `r(y)` carries the weight parts of `r(x)` to those of `r(y x y⁻¹)`, of the same degree.
  rw [← Submodule.map_le_iff_le_comap]
  refine ((D.r y).map_weightPart_le (G := D.r (y * x * y⁻¹)) ?_).trans_eq
    (D.weightPart_r_eq_of_deg_eq hI (by simp [mul_comm]) k)
  simp [← Module.End.mul_eq_comp, ← map_mul]

/-- The monodromy operator carries the weight-`k` part of `r(x)` into the part of weight
`k + 2 deg x`. For a geometric Frobenius lift it lowers the weight by two. -/
theorem map_N_weightPart_r_le (D : WeilDeligneParameter E W V deg q) (x : W) (k : ℤ) :
    (weightPart (q : ℝ) k (D.r x)).map D.N ≤
      weightPart (q : ℝ) (2 * (deg x).toAdd + k) (D.r x) := by
  by_cases hq : 1 < q
  · have hb := isWeilNumber_ratCast_zpow (K := E) (q := (q : ℚ)) (by exact_mod_cast hq)
      (deg x).toAdd
    simp only [Rat.cast_natCast] at hb
    rw [← weightPart_smul hb]
    refine D.N.map_weightPart_le ?_
    rw [← Module.End.mul_eq_comp, D.r_mul_N, LinearMap.comp_smul, Module.End.mul_eq_comp]
  · -- For `q ≤ 1` there are no Weil `q`-numbers, so the weight parts vanish.
    rw [weightPart_eq_bot_iff.2 fun α _ hα ↦ hq (by exact_mod_cast hα.one_lt), Submodule.map_bot]
    exact bot_le

end TauCeti.WeilDeligneParameter
