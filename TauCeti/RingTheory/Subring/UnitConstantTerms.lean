/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Subring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Tactic.NoncommRing

/-!
# Unit constant terms in an embedded skew polynomial ring

Let `C` be a subring of a ring and write `P = Subring.closure (insert z C)`.
If coefficients can be moved past `z` to the right, the elements `c * (1 + z * w)`,
with `c` a unit of `C` and `w ∈ P`, form a multiplicative set. Ring maps preserving
`C` and sending `z` into `z * P` preserve this set. In particular, this applies to
conjugations that preserve the coefficient ring and the positive direction.
Every such element has a right inverse modulo `z ^ n * P`, for every natural `n`.

These statements concern the generated subring inside the ambient ring: neither
algebraic independence nor the existence of a division ring is needed. They supply
the finite denominator corrections used when patching skew Laurent charts.
The normalizing-variable argument is the unit-constant-term step of
Berenstein–Zelevinsky, *Quantum cluster algebras*, §5.
-/

public section

namespace Subring

variable {R S : Type*} [Ring R] [Ring S]

private theorem conj_mul_one_add_mul_eq_one_add_mul (C : Subring R) {z w : R}
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b)
    (hw : w ∈ closure (insert z (C : Set R))) (c : Cˣ) :
    ∃ t ∈ closure (insert z (C : Set R)),
      (c : C) * (1 + z * w) * ((c⁻¹ : Cˣ) : C) = 1 + z * t := by
  obtain ⟨b, hb, he⟩ := hz (c : C) (c : C).property
  let P := closure (insert z (C : Set R))
  have hcP {x : R} (hx : x ∈ C) : x ∈ P := subset_closure (Set.mem_insert_of_mem _ hx)
  let t : R := b * w * ((c⁻¹ : Cˣ) : C)
  refine ⟨t, P.mul_mem (P.mul_mem (hcP hb) hw) (hcP ((c⁻¹ : Cˣ) : C).property), ?_⟩
  simp only [mul_add, mul_one, add_mul, t]
  rw [← mul_assoc (((c : Cˣ) : C) : R) z w, he]
  simp only [← mul_assoc, ← C.coe_mul, Units.mul_inv, C.coe_one]

private theorem mul_unitConstantTerms (C : Subring R) {z : R}
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b)
    {a b : R}
    (ha : ∃ c : Cˣ, ∃ w ∈ closure (insert z (C : Set R)),
      a = (c : C) * (1 + z * w))
    (hb : ∃ c : Cˣ, ∃ w ∈ closure (insert z (C : Set R)),
      b = (c : C) * (1 + z * w)) :
    ∃ c : Cˣ, ∃ w ∈ closure (insert z (C : Set R)),
      a * b = (c : C) * (1 + z * w) := by
  obtain ⟨c, w, hw, rfl⟩ := ha
  obtain ⟨d, v, hv, rfl⟩ := hb
  obtain ⟨t, ht, hd⟩ := conj_mul_one_add_mul_eq_one_add_mul C hz hw d⁻¹
  simp only [inv_inv] at hd
  let P := closure (insert z (C : Set R))
  refine ⟨c * d, t + v + t * z * v,
    P.add_mem (P.add_mem ht hv)
      (P.mul_mem (P.mul_mem ht (subset_closure (Set.mem_insert _ _))) hv), ?_⟩
  calc
    (c : C) * (1 + z * w) * ((d : C) * (1 + z * v)) =
        ((c * d : Cˣ) : C) *
          (((d⁻¹ : Cˣ) : C) * (1 + z * w) * (d : C)) * (1 + z * v) := by
      simp only [← mul_assoc, ← C.coe_mul, Units.val_mul, Units.mul_inv_cancel_right]
    _ = ((c * d : Cˣ) : C) * (1 + z * (t + v + t * z * v)) := by
      rw [hd]
      noncomm_ring

/-- The submonoid of elements `(c : C) * (1 + z * w)` with `c : Cˣ` and
`w ∈ closure (insert z C)`: the elements with a unit constant term in the subring generated
by `C` and `z`. The normalization hypothesis expresses `C * z ⊆ z * C`; a variable normalizing
`C` satisfies it. When right-coefficient expansions `∑ z ^ i * c_i` with `c_i ∈ C` are
unique, `c` is the constant coefficient; the definition itself requires no independence
hypothesis. -/
def unitConstantTerms (C : Subring R) (z : R)
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b) : Submonoid R where
  carrier := {a | ∃ c : Cˣ, ∃ w ∈ closure (insert z (C : Set R)),
    a = (c : C) * (1 + z * w)}
  one_mem' := ⟨1, 0, zero_mem _, by simp⟩
  mul_mem' := mul_unitConstantTerms C hz

/-- Membership records the unit coefficient and the finite positive correction. -/
theorem mem_unitConstantTerms (C : Subring R) {z a : R}
    {hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b} :
    a ∈ C.unitConstantTerms z hz ↔
      ∃ c : Cˣ, ∃ w ∈ closure (insert z (C : Set R)),
        a = (c : C) * (1 + z * w) := Iff.rfl

/-- Membership in additive form: an element has a unit constant term exactly when it is
`(c : C) + z * w` with `c : Cˣ` and `w ∈ closure (insert z C)`. -/
theorem mem_unitConstantTerms_iff_exists_add (C : Subring R) {z a : R}
    {hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b} :
    a ∈ C.unitConstantTerms z hz ↔
      ∃ c : Cˣ, ∃ w ∈ closure (insert z (C : Set R)),
        a = (c : C) + z * w := by
  let P := closure (insert z (C : Set R))
  have hcP {x : R} (hx : x ∈ C) : x ∈ P := subset_closure (Set.mem_insert_of_mem _ hx)
  constructor
  · rintro ⟨c, w, hw, rfl⟩
    obtain ⟨b, hb, he⟩ := hz (c : C) (c : C).property
    refine ⟨c, b * w, P.mul_mem (hcP hb) hw, ?_⟩
    rw [mul_add, mul_one, ← mul_assoc, he, mul_assoc]
  · rintro ⟨c, w, hw, rfl⟩
    obtain ⟨b, hb, he⟩ := hz ((c⁻¹ : Cˣ) : C) ((c⁻¹ : Cˣ) : C).property
    refine ⟨c, b * w, P.mul_mem (hcP hb) hw, ?_⟩
    rw [mul_add, mul_one, ← mul_assoc z, ← he, ← mul_assoc, ← mul_assoc, ← C.coe_mul,
      Units.mul_inv, C.coe_one, one_mul]

/-- An element `(c : C) + z * w`, with `c : Cˣ` and `w ∈ closure (insert z C)`, has a unit
constant term. -/
theorem coe_unit_add_mul_mem_unitConstantTerms (C : Subring R) {z w : R}
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b) (c : Cˣ)
    (hw : w ∈ closure (insert z (C : Set R))) :
    ((c : C) : R) + z * w ∈ C.unitConstantTerms z hz :=
  C.mem_unitConstantTerms_iff_exists_add.mpr ⟨c, w, hw, rfl⟩

/-- A unit of the coefficient ring has a unit constant term. -/
@[simp]
theorem coe_unit_mem_unitConstantTerms (C : Subring R) (z : R)
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b) (c : Cˣ) :
    ((c : C) : R) ∈ C.unitConstantTerms z hz :=
  ⟨c, 0, zero_mem _, by simp⟩

/-- The positive correction `1 + z * w` has a unit constant term. -/
theorem one_add_mul_mem_unitConstantTerms (C : Subring R) {z w : R}
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b)
    (hw : w ∈ closure (insert z (C : Set R))) :
    1 + z * w ∈ C.unitConstantTerms z hz :=
  ⟨1, w, hw, by simp⟩

/-- The linear skew polynomial `1 + z` has a unit constant term. -/
@[simp]
theorem one_add_mem_unitConstantTerms (C : Subring R) (z : R)
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b) :
    1 + z ∈ C.unitConstantTerms z hz := by
  simpa using C.one_add_mul_mem_unitConstantTerms (w := 1) hz
    ((closure (insert z (C : Set R))).one_mem)

/-- Unit-constant-term elements belong to the generated skew polynomial subring. -/
theorem unitConstantTerms_le_closure (C : Subring R) (z : R)
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b) :
    C.unitConstantTerms z hz ≤ (closure (insert z (C : Set R))).toSubmonoid := by
  rintro a ⟨c, w, hw, rfl⟩
  exact (closure _).mul_mem (subset_closure (Set.mem_insert_of_mem _ (c : C).property))
    ((closure _).add_mem (one_mem _)
      ((closure _).mul_mem (subset_closure (Set.mem_insert _ _)) hw))

/-- Maps preserving coefficients and sending `z` into `z' * P'` preserve unit
constant terms, where `P'` is generated by `C'` and `z'`. -/
theorem map_unitConstantTerms_le {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (C : Subring R) (C' : Subring S) (f : F) {z : R} {z' : S}
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b)
    (hz' : ∀ a ∈ C', ∃ b ∈ C', a * z' = z' * b)
    (hf : ∀ a ∈ C, f a ∈ C')
    (h : ∃ b ∈ closure (insert z' (C' : Set S)), f z = z' * b) :
    (C.unitConstantTerms z hz).map f ≤ C'.unitConstantTerms z' hz' := by
  obtain ⟨b, hb, he⟩ := h
  let f' : R →+* S := f
  let P' := closure (insert z' (C' : Set S))
  have hP : closure (insert z (C : Set R)) ≤ P'.comap f' := by
    rw [closure_le]
    rintro a (rfl | ha)
    · exact mem_comap.mpr (he.symm ▸ P'.mul_mem
        (subset_closure (Set.mem_insert _ _)) hb)
    · exact mem_comap.mpr (subset_closure (Set.mem_insert_of_mem _ (hf a ha)))
  rintro _ ⟨a, ⟨c, w, hw, rfl⟩, rfl⟩
  refine ⟨Units.map (f'.restrict C C' hf) c, b * f w,
    P'.mul_mem hb (mem_comap.mp (hP hw)), ?_⟩
  have hc : (((Units.map (f'.restrict C C' hf) c : C'ˣ) : C') : S) = f (c : C) := by
    rw [Units.coe_map]
    exact RingHom.coe_restrict_apply f' C C' hf c
  simp only [map_mul, map_add, map_one, he, hc, mul_assoc]

/-- Conjugations preserving the coefficient subring and sending `z` into `z * P`,
where `P` is generated by `C` and `z`, preserve the multiplicative set of unit constant terms.
One-sided preservation suffices. -/
theorem conj_mem_unitConstantTerms (C : Subring R) {z a : R}
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b) (g : Rˣ)
    (hg : ∀ c ∈ C, (g : R) * c * (↑g⁻¹ : R) ∈ C)
    (hgz : ∃ b ∈ closure (insert z (C : Set R)), (g : R) * z * (↑g⁻¹ : R) = z * b)
    (ha : a ∈ C.unitConstantTerms z hz) :
    (g : R) * a * (↑g⁻¹ : R) ∈ C.unitConstantTerms z hz := by
  let f := MulSemiringAction.toRingHom (ConjAct Rˣ) R (ConjAct.toConjAct g)
  have hf (x : R) : f x = (g : R) * x * (↑g⁻¹ : R) := by
    simp [f, ConjAct.units_smul_def]
  have hm := C.map_unitConstantTerms_le C f hz hz (by simpa only [hf] using hg)
    (by simpa only [hf] using hgz)
  exact hm (Submonoid.mem_map.mpr ⟨a, ha, hf a⟩)

/-- Every unit-constant-term element has a right inverse modulo `z ^ n * P`, where `P` is
generated by `C` and `z`.
The inverse and its error coefficient both belong to the generated subring. -/
theorem exists_mul_eq_one_add_pow_mul_of_mem_unitConstantTerms (C : Subring R)
    {z a : R} (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b)
    (ha : a ∈ C.unitConstantTerms z hz) (n : ℕ) :
    ∃ q ∈ closure (insert z (C : Set R)),
      ∃ r ∈ closure (insert z (C : Set R)), a * q = 1 + z ^ n * r := by
  classical
  obtain ⟨c, w, hw, rfl⟩ := ha
  obtain ⟨t, ht, hct⟩ := conj_mul_one_add_mul_eq_one_add_mul C hz hw c
  let P := closure (insert z (C : Set R))
  have hcP {x : R} (hx : x ∈ C) : x ∈ P := subset_closure (Set.mem_insert_of_mem _ hx)
  obtain ⟨v, hv, hpow⟩ :=
    TauCeti.Subring.exists_mul_pow_eq_pow_mul_of_mem_closure_insert hz (P.neg_mem ht) n
  refine ⟨((c⁻¹ : Cˣ) : C) * ∑ i ∈ Finset.range n, (-(z * t)) ^ i,
    P.mul_mem (hcP ((c⁻¹ : Cˣ) : C).property)
      (P.sum_mem fun i _ ↦ P.pow_mem (P.neg_mem
        (P.mul_mem (subset_closure (Set.mem_insert _ _)) ht)) i),
    -v, P.neg_mem hv, ?_⟩
  calc
    (c : C) * (1 + z * w) *
        (((c⁻¹ : Cˣ) : C) * ∑ i ∈ Finset.range n, (-(z * t)) ^ i) =
        (1 + z * t) * ∑ i ∈ Finset.range n, (-(z * t)) ^ i := by
      rw [← mul_assoc, hct]
    _ = 1 - (-(z * t)) ^ n := by
      simpa using mul_neg_geom_sum (-(z * t)) n
    _ = 1 + z ^ n * -v := by rw [← mul_neg, hpow, sub_eq_add_neg, mul_neg]

/-- If the exchange product `x * y` has a unit constant term, so does `x ^ n * y ^ n`,
provided conjugation by `x` preserves the coefficient ring and the positive direction. -/
theorem pow_mul_pow_mem_unitConstantTerms (C : Subring R) {z y : R}
    (hz : ∀ a ∈ C, ∃ b ∈ C, a * z = z * b) (x : Rˣ)
    (hx : ∀ c ∈ C, (x : R) * c * (↑x⁻¹ : R) ∈ C)
    (hxz : ∃ b ∈ closure (insert z (C : Set R)), (x : R) * z * (↑x⁻¹ : R) = z * b)
    (hxy : (x : R) * y ∈ C.unitConstantTerms z hz) (n : ℕ) :
    (x : R) ^ n * y ^ n ∈ C.unitConstantTerms z hz := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (C.unitConstantTerms z hz).mul_mem
      (C.conj_mem_unitConstantTerms hz x hx hxz ih) hxy
    rw [pow_succ' (x : R), pow_succ]
    simpa only [mul_assoc, Units.inv_mul_cancel_left] using h

/-- Right multiplication by a unit-constant-term element and by a power of `z` detects
membership in any subring containing the coefficient ring and `z`. -/
theorem mem_of_mul_pow_mem_of_mul_mem_of_mem_unitConstantTerms (C H : Subring R) (hCH : C ≤ H)
    {z a f : R} (hzH : z ∈ H) (hz : ∀ c ∈ C, ∃ d ∈ C, c * z = z * d)
    (ha : a ∈ C.unitConstantTerms z hz) {n : ℕ} (hpow : f * z ^ n ∈ H)
    (hmul : f * a ∈ H) : f ∈ H := by
  have hP : closure (insert z (C : Set R)) ≤ H :=
    closure_le.mpr (Set.insert_subset_iff.mpr ⟨hzH, hCH⟩)
  obtain ⟨q, hq, r, hr, h⟩ := C.exists_mul_eq_one_add_pow_mul_of_mem_unitConstantTerms hz ha n
  have he : f = f * a * q - (f * z ^ n) * r := by
    rw [mul_assoc f a, h, mul_add, mul_one, ← mul_assoc, add_sub_cancel_right]
  rw [he]
  exact H.sub_mem (H.mul_mem hmul (hP hq)) (H.mul_mem hpow (hP hr))

end Subring
