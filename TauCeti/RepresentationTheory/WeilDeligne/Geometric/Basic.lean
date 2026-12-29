/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Mixed
public import TauCeti.NumberTheory.WeilNumber.Weight.IotaDecomposition
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import TauCeti.Algebra.Group.Hom.Powers
import TauCeti.NumberTheory.WeilNumber.Power
import TauCeti.NumberTheory.WeilNumber.Twist
import TauCeti.RepresentationTheory.Charpoly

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

If `ρ` has finite image on the kernel of a homomorphism `d`, for instance finite inertia image for
`d` the degree of a Weil group, then two elements with the same image under `d` have a common
nonzero power on `V` (`MonoidHom.exists_pow_eq_pow_of_finite_image_ker`). Hence they are mixed
together and have the same weights, so neither the geometricity of `ρ` nor its weights depend on the
choice of the Frobenius lift, and geometricity may be tested on a single element whose degree
generates the degrees, such as one Frobenius lift
(`Representation.isGeometric_iff_isMixed_apply`). This applies to the Weil action of a raw
Weil–Deligne parameter `D` of a local field, whose inertia image is finite because the inertia group
is compact (`TauCeti.ClassFieldTheory.finite_image_ker_weilDegree`). The common
power also shows that the weight decomposition of `V` under a Frobenius lift does not depend on the
lift, so it is stable under `W`.

## Main definitions

* `Representation.IsGeometric ρ q`: every `ρ(w)` is mixed relative to `q`.

## Main results

* `Representation.isGeometric_trivial`: the trivial representation is geometric relative to every
  `q > 1`.
* `Representation.isGeometric_ofLinearCharacter_iff`: a character is geometric exactly when all its
  values are Weil `q`-numbers of integer weights.
* `Representation.isMixed_apply_inv_iff`, `TauCeti.IsMixed.apply_zpow`: if `ρ(w)` is mixed, so are
  `ρ(w⁻¹)` and every `ρ(w ^ k)`.
* `Representation.Equiv.isGeometric_iff`, `Representation.Equiv.weightMultiset_apply`: invariance
  under isomorphism.
* `Representation.isGeometric_iff_of_exact`, `Representation.isGeometric_prod_iff`,
  `Representation.IsGeometric.tprod`, `Representation.isGeometric_dual_iff`: the linear
  operations.
* `Representation.weightMultiset_prod_apply`, `Representation.weightMultiset_tprod_apply`,
  `Representation.weightMultiset_dual_apply`: their weights.
* `Representation.isMixed_apply_iff_of_finite_image_ker`,
  `Representation.weightMultiset_apply_eq_of_finite_image_ker`: if `ρ` has finite image on the
  kernel of a homomorphism `d`, elements with the same image under `d` are mixed together and have
  the same weights.
* `Representation.isGeometric_iff_isMixed_apply`: if `ρ` has finite image on the kernel of `d`, it
  is geometric exactly when `ρ(Φ)` is mixed for one element `Φ` for which `d Φ` generates the image
  of `d`.
* `Representation.weightPart_apply_eq_of_finite_image_ker`,
  `Representation.weightPart_apply_le_comap_of_finite_image_ker`: if `ρ` has finite image on the
  kernel of `d`, elements with the same image under `d` have the same weight parts, and, for `d`
  with commutative target, these are stable under `ρ`.
* `Representation.iotaWeightPart_apply_eq_of_finite_image_ker`,
  `Representation.iotaWeightPart_apply_le_comap_of_finite_image_ker`: the same for the parts of a
  given weight at a field embedding `ι` into `ℂ`, for elements whose characteristic polynomials
  split.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.5.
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

/-- The one-dimensional representation of a character `χ` is mixed at `w` exactly when `χ(w)` is a
Weil `q`-number of some integer weight. -/
@[simp]
theorem isMixed_ofLinearCharacter_apply_iff (χ : W →* Eˣ) (w : W) :
    IsMixed q (ofLinearCharacter χ w) ↔ ∃ n : ℤ, IsWeilNumber q n (χ w : E) := by
  rw [ofLinearCharacter_eq_smul_one, isMixed_smul_one_iff]

/-- The one-dimensional representation of a character `χ` is geometric exactly when every value of
`χ` is a Weil `q`-number of some integer weight. -/
@[simp]
theorem isGeometric_ofLinearCharacter_iff (χ : W →* Eˣ) :
    (ofLinearCharacter χ).IsGeometric q ↔ ∀ w, ∃ n : ℤ, IsWeilNumber q n (χ w : E) := by
  simp only [isGeometric_iff, isMixed_ofLinearCharacter_apply_iff]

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

/-- Isomorphic representations are geometric together. -/
theorem Equiv.isGeometric_iff (e : Equiv σ ρ) : σ.IsGeometric q ↔ ρ.IsGeometric q :=
  ⟨fun h ↦ h.of_injective e.symm.toIntertwiningMap e.symm.injective,
    fun h ↦ h.of_injective e.toIntertwiningMap e.injective⟩

/-- An element acts with the same weights on isomorphic representations. -/
theorem Equiv.weightMultiset_apply (e : Equiv σ ρ) (w : W) :
    weightMultiset q (σ w) = weightMultiset q (ρ w) := by
  rw [← e.conj_apply_self w, weightMultiset_conj]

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
  rw [weightMultiset_eq_of_charpoly_eq (ρ.charpoly_dual_apply w), weightMultiset_apply_inv]

/-- The contragredient of a representation is geometric exactly when the representation is. -/
@[simp]
theorem isGeometric_dual_iff : ρ.dual.IsGeometric q ↔ ρ.IsGeometric q := by
  simp only [isGeometric_iff]
  refine forall_congr' fun w ↦ ?_
  rw [isMixed_iff_of_charpoly_eq (ρ.charpoly_dual_apply w), isMixed_apply_inv_iff]

end Group

/-! ### Independence of the Frobenius lift -/

section Degree

variable {E W V N : Type*} [Field E] [Algebra ℚ E] [Group W]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] {ρ : Representation E W V} {q : ℝ}

/-- If the image under `ρ` of the kernel of a homomorphism `d` is finite, two elements with the same
image under `d`, such as two Frobenius lifts for `d` the degree of a Weil group, act by
endomorphisms that are mixed together. -/
theorem isMixed_apply_iff_of_finite_image_ker [MulOneClass N] {d : W →* N}
    (hd : (ρ '' (d.ker : Set W)).Finite) {w w' : W} (h : d w = d w') :
    IsMixed q (ρ w) ↔ IsMixed q (ρ w') := by
  obtain ⟨n, hn, hpow⟩ := ρ.exists_pow_eq_pow_of_finite_image_ker d hd h
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp only [isMixed_of_subsingleton]
  by_cases hq : 0 ≤ q
  · rw [← isMixed_pow_iff hn hq, hpow, isMixed_pow_iff hn hq]
  · exact iff_of_false (fun h' ↦ hq (zero_le_one.trans h'.one_lt.le))
      (fun h' ↦ hq (zero_le_one.trans h'.one_lt.le))

/-- If the image under `ρ` of the kernel of a homomorphism `d` is finite, two elements with the same
image under `d`, such as two Frobenius lifts, have the same weights. -/
theorem weightMultiset_apply_eq_of_finite_image_ker [MulOneClass N] {d : W →* N}
    (hd : (ρ '' (d.ker : Set W)).Finite) {w w' : W} (h : d w = d w') :
    weightMultiset q (ρ w) = weightMultiset q (ρ w') := by
  obtain ⟨n, hn, hpow⟩ := ρ.exists_pow_eq_pow_of_finite_image_ker d hd h
  by_cases hq : 0 ≤ q
  · rw [← weightMultiset_pow hn hq, hpow, weightMultiset_pow hn hq]
  · rw [weightMultiset_of_le_one (by linarith), weightMultiset_of_le_one (by linarith)]

/-- **Geometricity is tested on one Frobenius lift.** Let `d` be a homomorphism whose kernel has
finite image under `ρ`, and let `Φ` be an element for which `d Φ` generates the image of `d`, as
for the degree of a local Weil group and a Frobenius lift. Then `ρ` is geometric exactly when
`ρ(Φ)` is mixed. -/
theorem isGeometric_iff_isMixed_apply [Group N] {d : W →* N}
    (hd : (ρ '' (d.ker : Set W)).Finite) {Φ : W} (hΦ : d.range = Subgroup.zpowers (d Φ)) :
    ρ.IsGeometric q ↔ IsMixed q (ρ Φ) := by
  refine ⟨fun h ↦ h.isMixed Φ, fun h ↦ isGeometric_iff.mpr fun w ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, d Φ ^ k = d w :=
    Subgroup.mem_zpowers_iff.mp (hΦ ▸ MonoidHom.mem_range.mpr ⟨w, rfl⟩)
  rw [isMixed_apply_iff_of_finite_image_ker hd (w' := Φ ^ k) (by rw [map_zpow, hk])]
  exact h.apply_zpow k

/-- **The weight decomposition is independent of the Frobenius lift.** If the image under `ρ` of the
kernel of a homomorphism `d` is finite, two elements with the same image under `d` have the same
weight parts, because they act on `V` with a common nonzero power. -/
theorem weightPart_apply_eq_of_finite_image_ker [MulOneClass N] {d : W →* N}
    (hd : (ρ '' (d.ker : Set W)).Finite) {w w' : W} (h : d w = d w') (k : ℤ) :
    weightPart q k (ρ w) = weightPart q k (ρ w') := by
  obtain ⟨n, hn, hpow⟩ := ρ.exists_pow_eq_pow_of_finite_image_ker d hd h
  by_cases hq : 0 ≤ q
  · rw [← weightPart_pow hn hq, hpow, weightPart_pow hn hq]
  · -- For `q < 0` there are no Weil `q`-numbers, so the weight parts vanish.
    have hbot (F : End E V) : weightPart q k F = ⊥ :=
      weightPart_eq_bot_iff.2 fun _ _ hα ↦ hq (zero_le_one.trans hα.one_lt.le)
    rw [hbot, hbot]

/-- If the image under `ρ` of the kernel of a homomorphism `d` to a commutative monoid is finite,
as for the degree of a Weil group, the weight parts of every `ρ(x)` are stable under `ρ`. -/
theorem weightPart_apply_le_comap_of_finite_image_ker [CommMonoid N] {d : W →* N}
    (hd : (ρ '' (d.ker : Set W)).Finite) (x y : W) (k : ℤ) :
    weightPart q k (ρ x) ≤ (weightPart q k (ρ x)).comap (ρ y) := by
  -- `ρ(y)` carries the weight parts of `ρ(x)` to those of `ρ(y x y⁻¹)`, and `d (y x y⁻¹) = d x`.
  rw [← Submodule.map_le_iff_le_comap]
  refine ((ρ y).map_weightPart_le (G := ρ (y * x * y⁻¹)) ?_).trans_eq
    (weightPart_apply_eq_of_finite_image_ker hd ?_ k)
  · simp [← Module.End.mul_eq_comp, ← map_mul]
  · rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

end Degree

section DegreeIota

variable {E W V N : Type*} [Field E] [Group W] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] {ρ : Representation E W V} {ι : E →+* ℂ}

/-- **The `ι`-weight decomposition is independent of the Frobenius lift.** If the image under `ρ` of
the kernel of a homomorphism `d` is finite, two elements with the same image under `d`, whose
characteristic polynomials split, have the same `ι`-weight parts. -/
theorem iotaWeightPart_apply_eq_of_finite_image_ker [MulOneClass N] {d : W →* N}
    (hd : (ρ '' (d.ker : Set W)).Finite) {w w' : W} (hw : (ρ w).charpoly.Splits)
    (hw' : (ρ w').charpoly.Splits) (h : d w = d w') (q β : ℝ) :
    iotaWeightPart ι q β (ρ w) = iotaWeightPart ι q β (ρ w') := by
  obtain ⟨n, hn, hpow⟩ := ρ.exists_pow_eq_pow_of_finite_image_ker d hd h
  rw [← iotaWeightPart_pow hw hn, hpow, iotaWeightPart_pow hw' hn]

/-- If the image under `ρ` of the kernel of a homomorphism `d` to a commutative monoid is finite,
as for the degree of a Weil group, the `ι`-weight parts of `ρ(x)` are stable under `ρ` for every `x`
such that the characteristic polynomial of `ρ(x)` splits. -/
theorem iotaWeightPart_apply_le_comap_of_finite_image_ker [CommMonoid N] {d : W →* N}
    (hd : (ρ '' (d.ker : Set W)).Finite) {x : W} (hx : (ρ x).charpoly.Splits) (y : W) (q β : ℝ) :
    iotaWeightPart ι q β (ρ x) ≤ (iotaWeightPart ι q β (ρ x)).comap (ρ y) := by
  -- `ρ(y)` carries the parts of `ρ(x)` to those of `ρ(y x y⁻¹)`, and `d (y x y⁻¹) = d x`.
  rw [← Submodule.map_le_iff_le_comap]
  refine ((ρ y).map_iotaWeightPart_le (G := ρ (y * x * y⁻¹)) ?_).trans_eq
    (iotaWeightPart_apply_eq_of_finite_image_ker hd (by rwa [charpoly_apply_conj]) hx ?_ q β)
  · simp [← Module.End.mul_eq_comp, ← map_mul]
  · rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

end DegreeIota

end Representation
