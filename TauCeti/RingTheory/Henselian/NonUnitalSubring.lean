/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.NonUnitalSubring.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.RootCriterion
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Henselian nonunital subrings

A nonunital subring `B'` of a commutative ring `B` is *henselian* when it satisfies Gabber's
criterion inside `B`:

* every `x ∈ B'` has a quasi-inverse `y ∈ B'`, that is `(1 + x) * (1 + y) = 1`;
* for every `n ≥ 1` and `a₀, …, aₙ ∈ B'`, the polynomial `Xⁿ (X - 1) + aₙ Xⁿ + ⋯ + a₀` has a root
  in `1 + B'`.

This is the hypothesis on the open subring in the algebraization theorems of Gabber, of
Bouthier–Česnavičius and of Česnavičius–Scholze for a topological ring `B` that need not be
adic, such as the comparison of fppf cohomology of `B` with that of its separated completion.

The notion depends only on the nonunital ring `B'`: it holds exactly when, in the Dorroh
unitalization `ℤ ⊕ B'` (Mathlib's `Unitization ℤ B'`), the kernel of the augmentation
`Unitization.fstHom` is a henselian ideal in the sense of `HenselianRing`. For an ideal `I` of a
ring `A`, the condition is exactly henselianity of the pair `(A, I)`. Both facts are instances of
one transfer principle, `TauCeti.isHenselianNonunitalSubring_iff_henselianRing`: a ring map
`φ : U →+* B` that carries an ideal `K` of `U` injectively onto `B'` identifies henselianity of
`(U, K)` with henselianity of `B'`.

## Main definitions

* `TauCeti.IsHenselianNonunitalSubring`: Gabber's criterion for a nonunital subring.

## Main results

* `TauCeti.isHenselianNonunitalSubring_iff_henselianRing`: the transfer principle, and
  `TauCeti.IsHenselianNonunitalSubring.of_henselianRing`, its direction that needs no
  injectivity.
* `TauCeti.isHenselianNonunitalSubring_iff_henselianRing_unitization`: the criterion holds exactly
  when the augmentation ideal of `Unitization ℤ B'` is henselian.
* `TauCeti.isHenselianNonunitalSubring_map_iff`: the criterion is unchanged along an injective
  ring map of the ambient ring.
* `TauCeti.isHenselianNonunitalSubring_ofClass_iff`: for an ideal `I` of `A`, the criterion holds
  exactly when `(A, I)` is a henselian pair.
* `TauCeti.IsHenselianNonunitalSubring.of_le`: an ideal of a henselian nonunital subring is
  henselian.
* `TauCeti.not_isHenselianNonunitalSubring_top`: a nonzero ring is not a henselian nonunital
  subring of itself.

## References

* [Stacks Project, Lemma 15.11.6](https://stacks.math.columbia.edu/tag/09XI), condition (5).
* Alexis Bouthier and Kęstutis Česnavičius, *Torsors on loop groups and the Hitchin fibration*,
  §2.1.1.
* Kęstutis Česnavičius and Peter Scholze, *Purity for flat cohomology*, Corollary 5.6.10.
-/

public section

open Polynomial

namespace TauCeti

variable {B : Type*} [CommRing B]

/-- **Henselian nonunital subrings.** A nonunital subring `B'` of a commutative ring `B` is
henselian when every element of `B'` has a quasi-inverse in `B'`, and for every `n ≥ 1` every
polynomial `Xⁿ (X - 1) + aₙ Xⁿ + ⋯ + a₀` with all `aᵢ ∈ B'` has a root in `1 + B'`. This is
Gabber's criterion; it depends only on the nonunital ring `B'`
(`TauCeti.isHenselianNonunitalSubring_iff_henselianRing_unitization`), and for an ideal it is
henselianity of the pair (`TauCeti.isHenselianNonunitalSubring_ofClass_iff`). -/
@[mk_iff]
structure IsHenselianNonunitalSubring (B' : NonUnitalSubring B) : Prop where
  /-- Every element `x` of `B'` has a quasi-inverse `y` in `B'`. -/
  exists_one_add_mul_one_add_eq_one : ∀ x ∈ B', ∃ y ∈ B', (1 + x) * (1 + y) = 1
  /-- The polynomials `Xⁿ (X - 1) + p` with `n ≥ 1`, `deg p ≤ n` and all coefficients of `p` in
  `B'` have a root in `1 + B'`. -/
  exists_isRoot_X_pow_mul_X_sub_one_add : ∀ n : ℕ, 1 ≤ n → ∀ p : B[X], p.natDegree ≤ n →
    (∀ i, p.coeff i ∈ B') → ∃ a : B, (X ^ n * (X - 1) + p).IsRoot a ∧ a - 1 ∈ B'

section Transfer

variable {U : Type*} [CommRing U] {K : Ideal U}

/-- A polynomial `Xⁿ (X - 1) + p` whose other coefficients lie in an ideal `K` takes values in `K`
on `1 + K`, since modulo `K` it is `Xⁿ (X - 1)` evaluated at `1`. -/
private theorem eval_X_pow_mul_X_sub_one_add_mem {n : ℕ} {p : U[X]} (hp : ∀ i, p.coeff i ∈ K)
    {a : U} (ha : a - 1 ∈ K) : (X ^ n * (X - 1) + p).eval a ∈ K := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply]
  have hp₀ : p.map (Ideal.Quotient.mk K) = 0 := map_mk_eq_zero_iff.mpr hp
  have ha₁ : Ideal.Quotient.mk K a = 1 := by
    rw [← map_one (Ideal.Quotient.mk K), Ideal.Quotient.eq]
    exact ha
  simp [Polynomial.map_add, hp₀, ha₁]

/-- **Henselian pairs give henselian nonunital subrings.** If `(U, K)` is a henselian pair and a
ring map `φ : U →+* B` carries `K` onto a nonunital subring `B'` of `B`, then `B'` is henselian.
Injectivity of `φ` on `K` is not needed. -/
theorem IsHenselianNonunitalSubring.of_henselianRing [HenselianRing U K] (φ : U →+* B)
    {B' : NonUnitalSubring B} (himage : φ '' (K : Set U) = B') :
    IsHenselianNonunitalSubring B' := by
  have hmem : ∀ k ∈ K, φ k ∈ B' := fun k hk ↦ by
    rw [← SetLike.mem_coe, ← himage]
    exact Set.mem_image_of_mem φ hk
  refine ⟨fun x hx ↦ ?_, fun n _ p _ hpB' ↦ ?_⟩
  · -- `1 + k` is a unit with inverse `1 - k u`, and `-k u ∈ K`.
    rw [← SetLike.mem_coe, ← himage] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨u, hu⟩ := (Ideal.isUnit_of_sub_one_mem_jacobson (1 + k)
      (by simpa using HenselianRing.jac hk)).exists_right_inv
    refine ⟨φ (-(k * u)), hmem _ (K.neg_mem (K.mul_mem_right u hk)), ?_⟩
    have : (1 + k) * (1 + -(k * u)) = 1 := by linear_combination (-k) * hu
    simpa using congrArg φ this
  · -- Lift the polynomial to `U`, take a root there and push it to `B`.
    obtain ⟨q, rfl, hqK⟩ := exists_map_eq_of_coeff_mem_image (f := φ) K.zero_mem fun i ↦ by
      rw [himage]; exact hpB' i
    obtain ⟨a, ha, ha₁⟩ :=
      HenselianRing.exists_isRoot_X_pow_mul_X_sub_one_add n hqK (R := U) (I := K)
    refine ⟨φ a, ?_, by simpa using hmem _ ha₁⟩
    have := congrArg φ ha.eq_zero
    rw [map_zero, ← eval_map_apply] at this
    simpa [IsRoot, Polynomial.map_add] using this

/-- If `φ : U →+* B` carries `K` injectively onto a henselian nonunital subring `B'`, then
`(U, K)` is a henselian pair. -/
private theorem henselianRing_of_isHenselianNonunitalSubring (φ : U →+* B)
    {B' : NonUnitalSubring B} (himage : φ '' (K : Set U) = B')
    (hdisj : Disjoint (RingHom.ker φ) K) (hB' : IsHenselianNonunitalSubring B') :
    HenselianRing U K := by
  have hmem : ∀ k ∈ K, φ k ∈ B' := fun k hk ↦ by
    rw [← SetLike.mem_coe, ← himage]
    exact Set.mem_image_of_mem φ hk
  have hlift : ∀ x ∈ B', ∃ k ∈ K, φ k = x := fun x hx ↦ by
    rw [← SetLike.mem_coe, ← himage] at hx
    exact hx
  -- An element of `K` killed by `φ` is zero.
  have hzero : ∀ k ∈ K, φ k = 0 → k = 0 := fun k hk hφ ↦
    (Submodule.disjoint_def.mp hdisj) k (RingHom.mem_ker.mpr hφ) hk
  rw [henselianRing_iff_forall_exists_isRoot_X_pow_mul_X_sub_one_add]
  refine ⟨fun k hk ↦ ?_, fun n hn q hq hqK ↦ ?_⟩
  · -- `1 + r k` has the inverse `1 + k'`, where `φ k'` is a quasi-inverse of `φ (r k)`.
    refine Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun r ↦ ?_
    have hrk : r * k ∈ K := K.mul_mem_left r hk
    obtain ⟨y, hy, hyinv⟩ := hB'.exists_one_add_mul_one_add_eq_one _ (hmem _ hrk)
    obtain ⟨k', hk', rfl⟩ := hlift y hy
    refine IsUnit.of_mul_eq_one (1 + k') (sub_eq_zero.mp (hzero _ ?_ ?_))
    · have : (1 + r * k) * (1 + k') - 1 = r * k + k' + r * k * k' := by ring
      rw [this]
      exact K.add_mem (K.add_mem hrk hk') (K.mul_mem_right _ hrk)
    · simpa using sub_eq_zero.mpr hyinv
  · -- Push the polynomial to `B`, take a root `1 + φ k` there, and pull it back to `1 + k`.
    obtain ⟨b, hb, hb₁⟩ := hB'.exists_isRoot_X_pow_mul_X_sub_one_add n hn (q.map φ)
      (natDegree_map_le.trans hq) fun i ↦ by rw [coeff_map]; exact hmem _ (hqK i)
    obtain ⟨k, hk, hkb⟩ := hlift _ hb₁
    refine ⟨1 + k, hzero _ (eval_X_pow_mul_X_sub_one_add_mem hqK (by simpa using hk)) ?_, by
      simpa using hk⟩
    have hφ : φ (1 + k) = b := by rw [map_add, map_one, hkb, add_sub_cancel]
    rw [← eval_map_apply, hφ]
    simpa [Polynomial.map_add] using hb.eq_zero

/-- **Transfer of henselianity.** Let `φ : U →+* B` carry an ideal `K` of `U` injectively onto a
nonunital subring `B'` of `B`. Then `B'` is a henselian nonunital subring of `B` exactly when
`(U, K)` is a henselian pair. -/
theorem isHenselianNonunitalSubring_iff_henselianRing (φ : U →+* B) {B' : NonUnitalSubring B}
    (himage : φ '' (K : Set U) = B') (hdisj : Disjoint (RingHom.ker φ) K) :
    IsHenselianNonunitalSubring B' ↔ HenselianRing U K :=
  ⟨henselianRing_of_isHenselianNonunitalSubring φ himage hdisj,
    fun _ ↦ .of_henselianRing φ himage⟩

end Transfer

section Unitization

variable (B' : NonUnitalSubring B)

/-- The ring map `ℤ ⊕ B' → B`, `(n, x) ↦ n + x`, from the Dorroh unitalization of `B'`. -/
private def unitizationLift : Unitization ℤ B' →+* B :=
  (Unitization.lift (R := ℤ)
    { toFun := (↑)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).toRingHom

/-- The augmentation ideal of `Unitization ℤ B'`, the kernel of `Unitization.fstHom`. -/
private abbrev augmentationIdeal : Ideal (Unitization ℤ B') :=
  RingHom.ker (Unitization.fstHom ℤ B').toRingHom

private theorem unitizationLift_inr (x : B') :
    unitizationLift B' (x : Unitization ℤ B') = x := by
  simp [unitizationLift]

private theorem eq_inr_of_mem_ker_fstHom {k : Unitization ℤ B'}
    (hk : k ∈ augmentationIdeal B') : k = (k.snd : Unitization ℤ B') := by
  ext
  · simpa using hk
  · simp

/-- The image of the augmentation ideal of `Unitization ℤ B'` in `B` is `B'`. -/
private theorem image_unitizationLift_ker_fstHom :
    unitizationLift B' '' (augmentationIdeal B' : Set (Unitization ℤ B')) =
      B' := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨((⟨x, hx⟩ : B') : Unitization ℤ B'), by simp, unitizationLift_inr B' _⟩⟩
  rintro ⟨k, hk, rfl⟩
  rw [eq_inr_of_mem_ker_fstHom B' hk, unitizationLift_inr]
  exact k.snd.property

private theorem disjoint_ker_unitizationLift :
    Disjoint (RingHom.ker (unitizationLift B')) (augmentationIdeal B') := by
  refine Submodule.disjoint_def.mpr fun k hk hk' ↦ ?_
  rw [eq_inr_of_mem_ker_fstHom B' hk', RingHom.mem_ker, unitizationLift_inr] at hk
  have hk₀ : k.snd = 0 := Subtype.ext hk
  rw [eq_inr_of_mem_ker_fstHom B' hk', hk₀, Unitization.inr_zero]

/-- **Henselian nonunital subrings via the Dorroh unitalization.** A nonunital subring `B'` is
henselian exactly when the augmentation ideal of `ℤ ⊕ B'`, the kernel of
`Unitization.fstHom : Unitization ℤ B' → ℤ`, is a henselian ideal. -/
theorem isHenselianNonunitalSubring_iff_henselianRing_unitization :
    IsHenselianNonunitalSubring B' ↔
      HenselianRing (Unitization ℤ B') (RingHom.ker (Unitization.fstHom ℤ B').toRingHom) :=
  isHenselianNonunitalSubring_iff_henselianRing (unitizationLift B')
    (image_unitizationLift_ker_fstHom B') (disjoint_ker_unitizationLift B')

/-- **Henselianity is intrinsic to the nonunital ring.** Along an injective ring map `f : B →+* C`,
the image of `B'` is a henselian nonunital subring of `C` exactly when `B'` is one of `B`. -/
theorem isHenselianNonunitalSubring_map_iff {C : Type*} [CommRing C] {f : B →+* C}
    (hf : Function.Injective f) :
    IsHenselianNonunitalSubring (B'.map (f : B →ₙ+* C)) ↔ IsHenselianNonunitalSubring B' := by
  rw [isHenselianNonunitalSubring_iff_henselianRing_unitization B',
    isHenselianNonunitalSubring_iff_henselianRing (U := Unitization ℤ B')
      (f.comp (unitizationLift B'))]
  · rw [RingHom.coe_comp, Set.image_comp, image_unitizationLift_ker_fstHom,
      NonUnitalSubring.coe_map]
    rfl
  · rw [RingHom.ker_comp_of_injective _ hf]
    exact disjoint_ker_unitizationLift B'

/-- **Ideals of henselian nonunital subrings.** If `B'` is a henselian nonunital subring and
`J ≤ B'` is an ideal of the nonunital ring `B'`, then `J` is again henselian. -/
theorem IsHenselianNonunitalSubring.of_le {B' J : NonUnitalSubring B}
    (hB' : IsHenselianNonunitalSubring B') (hJB' : J ≤ B')
    (hJ : ∀ b ∈ B', ∀ x ∈ J, b * x ∈ J) : IsHenselianNonunitalSubring J := by
  -- The elements of the augmentation ideal whose `B'`-component lies in `J` form an ideal.
  let KJ : Ideal (Unitization ℤ B') :=
    { carrier := {k | k.fst = 0 ∧ (k.snd : B) ∈ J}
      add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simpa using J.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨rfl, J.zero_mem⟩
      smul_mem' := fun r k hk ↦ ⟨by simp [hk.1], by
        simpa [hk.1, zsmul_eq_mul] using J.add_mem (J.zsmul_mem hk.2 r.fst)
          (hJ _ r.snd.property _ hk.2)⟩ }
  have hKJ : KJ ≤ augmentationIdeal B' := fun k hk ↦ RingHom.mem_ker.mpr hk.1
  have : HenselianRing (Unitization ℤ B') (augmentationIdeal B') :=
    (isHenselianNonunitalSubring_iff_henselianRing_unitization B').mp hB'
  have : HenselianRing (Unitization ℤ B') KJ := Ideal.henselianRing_of_le hKJ
  refine .of_henselianRing (U := Unitization ℤ B') (K := KJ) (unitizationLift B') ?_
  ext x
  refine ⟨?_, fun hx ↦ ⟨((⟨x, hJB' hx⟩ : B') : Unitization ℤ B'), ⟨by simp, hx⟩,
    unitizationLift_inr B' _⟩⟩
  rintro ⟨k, hk, rfl⟩
  rw [eq_inr_of_mem_ker_fstHom B' (hKJ hk), unitizationLift_inr]
  exact hk.2

end Unitization

section Ideal

variable {A : Type*} [CommRing A]

/-- **Henselian pairs as henselian nonunital subrings.** For an ideal `I` of `A`, the pair
`(A, I)` is henselian exactly when `I` is a henselian nonunital subring of `A`. -/
theorem isHenselianNonunitalSubring_ofClass_iff {I : Ideal A} :
    IsHenselianNonunitalSubring (NonUnitalSubring.ofClass I) ↔ HenselianRing A I :=
  isHenselianNonunitalSubring_iff_henselianRing (RingHom.id A) (by simp)
    (Submodule.disjoint_def.mpr fun _ hk _ ↦ by simpa using hk)

end Ideal

/-- The zero nonunital subring is henselian. -/
@[simp]
theorem isHenselianNonunitalSubring_bot : IsHenselianNonunitalSubring (⊥ : NonUnitalSubring B) := by
  refine ⟨fun x hx ↦ ⟨0, zero_mem _, by simp [NonUnitalSubring.mem_bot.mp hx]⟩,
    fun n _ p _ hp ↦ ⟨1, ?_, by simp⟩⟩
  have : p = 0 := by
    ext i
    exact NonUnitalSubring.mem_bot.mp (hp i)
  simp [this]

/-- A nonzero ring is not a henselian nonunital subring of itself: `-1` has no quasi-inverse. -/
theorem not_isHenselianNonunitalSubring_top [Nontrivial B] :
    ¬ IsHenselianNonunitalSubring (⊤ : NonUnitalSubring B) := fun h ↦ by
  obtain ⟨y, -, hy⟩ := h.exists_one_add_mul_one_add_eq_one (-1) (NonUnitalSubring.mem_top _)
  simp at hy

end TauCeti
