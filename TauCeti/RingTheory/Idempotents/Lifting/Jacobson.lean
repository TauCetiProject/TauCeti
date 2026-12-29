/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Jacobson.Radical
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Lifting orthogonal idempotents modulo an ideal in the Jacobson radical

Let `f : R →+* S` be a ring homomorphism, not necessarily between commutative rings, whose kernel
lies in the Jacobson radical of `R`, and along which idempotents lift: every idempotent of `S` is
the image of an idempotent of `R`. This file shows that orthogonal families of idempotents then
lift too, even orthogonally to a prescribed idempotent of `R`, and that complete families of
orthogonal idempotents lift to complete families. Over a nil ideal, idempotents always lift, and
this is Mathlib's `OrthogonalIdempotents.lift_of_isNilpotent_ker`; in general, lifting single
idempotents is a hypothesis, which holds for instance for integral algebras over a Henselian local
ring.

The lifts of single idempotents need not be orthogonal, and the proof corrects them by
conjugation. Let `e` be an idempotent of `R` and `a` an idempotent of `S` orthogonal to `f e`.
Lift `f e + a` to an idempotent `k`. The element `e k e` of the corner `eRe` is congruent to `e`,
so it is invertible in the corner, and this produces an idempotent `e'' = k e t e k` below `k`,
where `t (e k e) = e`, with `f e'' = f e`. Then `k - e''` is an idempotent lifting `a` and
orthogonal to `e''`. Finally `e''` and `e` are congruent modulo the radical, so they are conjugate
by the unit `v = e e'' + (1 - e) (1 - e'')`, which is congruent to `1`; conjugating `k - e''` by
`v` gives a lift of `a` orthogonal to `e`. Families are then lifted one idempotent at a time, as in
Mathlib's proof over nil ideals.

## Main results

* `TauCeti.exists_mul_eq_of_map_eq_of_ker_le_jacobson`: an element `w` of a corner `eRe` with
  `f w = f e` is invertible in the corner.
* `IsIdempotentElem.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson`: idempotents with the
  same image are conjugate by a unit mapping to `1`.
* `TauCeti.exists_isIdempotentElem_mul_eq_zero_of_ker_le_jacobson_of_surjOn`: an idempotent of
  `S` orthogonal to the image of an idempotent `e` lifts to an idempotent orthogonal to `e`.
* `OrthogonalIdempotents.lift_of_ker_le_jacobson_of_surjOn`: a finite family of orthogonal
  idempotents of `S`, orthogonal to the image of an idempotent `e`, lifts to a family of orthogonal
  idempotents orthogonal to `e`.
* `OrthogonalIdempotents.lift_sum_eq_of_ker_le_jacobson_of_surjOn`: a finite family of orthogonal
  idempotents of `S` summing to the image of an idempotent `e` lifts to a family of orthogonal
  idempotents summing to `e`.
* `CompleteOrthogonalIdempotents.lift_of_ker_le_jacobson_of_surjOn`: a finite complete family of
  orthogonal idempotents of `S` lifts to a complete family of orthogonal idempotents.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM 131, Springer (2001),
  Proposition (21.25), for lifting orthogonal idempotents modulo an ideal in the radical.
-/

public section

open TauCeti.Ring

variable {R S : Type*} [Ring R] [Ring S] {f : R →+* S}

namespace TauCeti

/-- An element mapping to `1` along a ring homomorphism whose kernel lies in the Jacobson radical
has a two-sided inverse, which also maps to `1`. -/
private theorem exists_mul_eq_one_of_map_eq_one (hJ : RingHom.ker f ≤ Ring.jacobson R) {x : R}
    (hx : f x = 1) : ∃ t : R, x * t = 1 ∧ t * x = 1 ∧ f t = 1 := by
  have hmem : x - 1 ∈ Ring.jacobson R := hJ (by simp [RingHom.mem_ker, hx])
  obtain ⟨u, hu⟩ : IsUnit x := by
    simpa using (isUnit_add_iff_of_mem_jacobson hmem).2 (isUnit_one (M := R))
  refine ⟨↑u⁻¹, by rw [← hu, Units.mul_inv], by rw [← hu, Units.inv_mul], ?_⟩
  calc f ↑u⁻¹ = f x * f ↑u⁻¹ := by rw [hx, one_mul]
    _ = 1 := by rw [← map_mul, ← hu, Units.mul_inv, map_one]

/-- **Units of a corner lift modulo the Jacobson radical.** Let `f : R →+* S` be a ring
homomorphism whose kernel lies in the Jacobson radical. An element `w` of the corner `eRe` of an
idempotent `e` with `f w = f e` is invertible in the corner: some `t` with `f t = 1` satisfies
`w t = e = t w`. -/
theorem exists_mul_eq_of_map_eq_of_ker_le_jacobson (hJ : RingHom.ker f ≤ Ring.jacobson R)
    {e w : R} (he : IsIdempotentElem e) (hew : e * w = w) (hwe : w * e = w) (hw : f w = f e) :
    ∃ t : R, w * t = e ∧ t * w = e ∧ f t = 1 := by
  -- `1 - e + w` maps to `1`, and multiplying it by `e` on either side gives `w`.
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_mul_eq_one_of_map_eq_one hJ (x := 1 - e + w)
    (by rw [map_add, map_sub, map_one, hw, sub_add_cancel])
  have hl : e * (1 - e + w) = w := by rw [mul_add, mul_sub, mul_one, he.eq, sub_self, zero_add, hew]
  have hr : (1 - e + w) * e = w := by rw [add_mul, sub_mul, one_mul, he.eq, sub_self, zero_add, hwe]
  refine ⟨t, ?_, ?_, h₃⟩
  · rw [← hl, mul_assoc, h₁, mul_one]
  · rw [← hr, ← mul_assoc, h₂, one_mul]

/-- **Idempotents congruent modulo the Jacobson radical are conjugate.** Let `f : R →+* S` be a
ring homomorphism whose kernel lies in the Jacobson radical. Idempotents `e` and `e'` of `R` with
`f e = f e'` are conjugate, `u⁻¹ e u = e'`, by a unit `u` with `f u = 1` and `f u⁻¹ = 1`, namely
`u = e e' + (1 - e) (1 - e')`. -/
theorem _root_.IsIdempotentElem.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson
    (hJ : RingHom.ker f ≤ Ring.jacobson R) {e e' : R} (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e') (h : f e = f e') :
    ∃ u : Rˣ, f u = 1 ∧ f ↑u⁻¹ = 1 ∧ ↑u⁻¹ * e * u = e' := by
  have hfv : f (e * e' + (1 - e) * (1 - e')) = 1 := by
    simp only [map_add, map_mul, map_sub, map_one, ← h]
    rw [(he.map f).eq, (he.map f).one_sub.eq, add_sub_cancel]
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_mul_eq_one_of_map_eq_one hJ hfv
  refine ⟨⟨_, t, h₁, h₂⟩, hfv, h₃, ?_⟩
  -- `e v = e e' = v e'` for `v = e e' + (1 - e) (1 - e')`.
  have hl : e * (e * e' + (1 - e) * (1 - e')) = e * e' := by
    simp [mul_add, ← mul_assoc, he.eq, he.mul_one_sub_self]
  have hr : (e * e' + (1 - e) * (1 - e')) * e' = e * e' := by
    simp [add_mul, mul_assoc, he'.eq, he'.one_sub_mul_self]
  rw [Units.inv_mk, Units.val_mk, Units.val_mk, mul_assoc, hl, ← hr, ← mul_assoc, h₂, one_mul]

/-- If `f e` lies below `f k` for idempotents `e` and `k`, then some idempotent below `k` lifts
`f e`. -/
private theorem exists_isIdempotentElem_mul_eq_of_mul_map_eq (hJ : RingHom.ker f ≤ Ring.jacobson R)
    {e k : R} (he : IsIdempotentElem e) (hk : IsIdempotentElem k) (hek : f e * f k = f e)
    (hke : f k * f e = f e) :
    ∃ e'' : R, IsIdempotentElem e'' ∧ k * e'' = e'' ∧ e'' * k = e'' ∧ f e'' = f e := by
  -- The element `e k e` of the corner of `e` is invertible there, with inverse `t`.
  obtain ⟨t, -, ht, hft⟩ := exists_mul_eq_of_map_eq_of_ker_le_jacobson hJ he (w := e * k * e)
    (by rw [← mul_assoc, ← mul_assoc, he.eq]) (by rw [mul_assoc, he.eq])
    (by rw [map_mul, map_mul, hek, (he.map f).eq])
  -- Then `e'' = k e t e k` works, since `(t e k) (k e) = e`.
  have hgh : t * e * k * (k * e) = e := by
    calc t * e * k * (k * e) = t * (e * (k * k) * e) := by simp only [mul_assoc]
      _ = e := by rw [hk.eq, ht]
  refine ⟨k * e * (t * e * k), ?_, by simp only [← mul_assoc, hk.eq],
    by simp only [mul_assoc, hk.eq], by simp [hft, hek, hke, (he.map f).eq]⟩
  calc k * e * (t * e * k) * (k * e * (t * e * k))
      = k * e * (t * e * k * (k * e)) * (t * e * k) := by simp only [mul_assoc]
    _ = k * e * (t * e * k) := by rw [hgh, mul_assoc k e e, he.eq]

variable (hJ : RingHom.ker f ≤ Ring.jacobson R)
  (hf : Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e})
include hJ hf

/-- **Orthogonal idempotents lift modulo the Jacobson radical.** Let `f : R →+* S` be a ring
homomorphism whose kernel lies in the Jacobson radical, along which idempotents lift. An
idempotent `a` of `S` orthogonal to the image of an idempotent `e` of `R` lifts to an idempotent
of `R` orthogonal to `e`. -/
theorem exists_isIdempotentElem_mul_eq_zero_of_ker_le_jacobson_of_surjOn {a : S}
    (ha : IsIdempotentElem a) {e : R} (he : IsIdempotentElem e) (hae : a * f e = 0)
    (hea : f e * a = 0) :
    ∃ a' : R, IsIdempotentElem a' ∧ f a' = a ∧ a' * e = 0 ∧ e * a' = 0 := by
  have hfe : IsIdempotentElem (f e) := he.map f
  -- Lift the idempotent `f e + a` to an idempotent `k`; then `f e` lies below `f k`.
  obtain ⟨k, hk : IsIdempotentElem k, hfk⟩ := hf (show IsIdempotentElem (f e + a) from
    hfe.add ha (by rw [hea, hae, add_zero]))
  -- Some idempotent `e''` below `k` lifts `f e`, so that `k - e''` lifts `a`.
  obtain ⟨e'', he'', hke'', he''k, hfe''⟩ := exists_isIdempotentElem_mul_eq_of_mul_map_eq hJ he hk
    (by rw [hfk, mul_add, hfe.eq, hea, add_zero]) (by rw [hfk, add_mul, hfe.eq, hae, add_zero])
  have hq : IsIdempotentElem (k - e'') := he''.sub hk he''k hke''
  have hqe : (k - e'') * e'' = 0 := by rw [sub_mul, hke'', he''.eq, sub_self]
  have heq : e'' * (k - e'') = 0 := by rw [mul_sub, he''k, he''.eq, sub_self]
  -- Conjugating `k - e''` by a unit taking `e''` to `e` gives the required lift.
  obtain ⟨u, hfu, hfu', hu⟩ := he.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson hJ he''
    hfe''.symm
  have he_eq : ↑u * e'' * ↑u⁻¹ = e := by rw [← hu]; simp [mul_assoc]
  have hconj (x y : R) : ↑u * x * ↑u⁻¹ * (↑u * y * ↑u⁻¹) = ↑u * (x * y) * ↑u⁻¹ := by
    simp [mul_assoc]
  refine ⟨↑u * (k - e'') * ↑u⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, hconj, hq.eq]
  · simp [hfu, hfu', hfk, hfe'']
  · rw [← he_eq, hconj, hqe, mul_zero, zero_mul]
  · rw [← he_eq, hconj, heq, mul_zero, zero_mul]

/-- Orthogonal families indexed by `Fin n` lift, orthogonally to a prescribed idempotent. -/
private theorem lift_of_ker_le_jacobson_of_surjOn_aux {n : ℕ} {a : Fin n → S}
    (ha : OrthogonalIdempotents a) {e : R} (he : IsIdempotentElem e) (h₁ : ∀ i, a i * f e = 0)
    (h₂ : ∀ i, f e * a i = 0) :
    ∃ a' : Fin n → R, OrthogonalIdempotents a' ∧ f ∘ a' = a ∧ ∀ i, a' i * e = 0 ∧ e * a' i = 0 := by
  induction n with
  | zero => exact ⟨0, ⟨finZeroElim, finZeroElim⟩, funext finZeroElim, finZeroElim⟩
  | succ n IH =>
    obtain ⟨a', h₃, h₄, h₅⟩ := IH (ha.embedding (Fin.succEmb n)) (fun _ ↦ h₁ _) fun _ ↦ h₂ _
    have h₄' (i) : f (a' i) = a i.succ := congr($h₄ i)
    -- Lift `a 0` orthogonally to the idempotent `E = e + ∑ a' i`.
    have hsum := h₃.isIdempotentElem_sum (s := Finset.univ)
    have hE : IsIdempotentElem (e + ∑ i, a' i) := he.add hsum (by
      simp [Finset.mul_sum, Finset.sum_mul, h₅])
    obtain ⟨a₀, h₆, h₇, h₈, h₉⟩ := exists_isIdempotentElem_mul_eq_zero_of_ker_le_jacobson_of_surjOn
      hJ hf (ha.idem 0) hE
      (by simp [mul_add, Finset.mul_sum, h₄', h₁, ha.mul_eq, Fin.succ_ne_zero, eq_comm])
      (by simp [add_mul, Finset.sum_mul, h₄', h₂, ha.mul_eq, Fin.succ_ne_zero])
    -- Multiplying by `E` on the appropriate side gives orthogonality to `e` and to each `a' i`.
    have hEe : (e + ∑ i, a' i) * e = e := by simp [add_mul, Finset.sum_mul, h₅, he.eq]
    have heE : e * (e + ∑ i, a' i) = e := by simp [mul_add, Finset.mul_sum, h₅, he.eq]
    have h₀e : a₀ * e = 0 := by rw [← hEe, ← mul_assoc, h₈, zero_mul]
    have he₀ : e * a₀ = 0 := by rw [← heE, mul_assoc, h₉, mul_zero]
    have h₀s : a₀ * ∑ i, a' i = 0 := by
      rw [← add_sub_cancel_left e (∑ i, a' i), mul_sub, h₈, h₀e, sub_self]
    have hs₀ : (∑ i, a' i) * a₀ = 0 := by
      rw [← add_sub_cancel_left e (∑ i, a' i), sub_mul, h₉, he₀, sub_self]
    refine ⟨_, (h₃.option _ h₆ h₀s hs₀).embedding (finSuccEquiv n).toEmbedding,
      funext fun i ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨_ | i, rfl⟩ := (finSuccEquiv n).symm.surjective i <;> simp [h₇, h₄']
    · obtain ⟨_ | i, rfl⟩ := (finSuccEquiv n).symm.surjective i <;> simp [h₀e, he₀, h₅]

end TauCeti

open TauCeti

variable (hJ : RingHom.ker f ≤ Ring.jacobson R)
  (hf : Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e})
include hJ hf

/-- **Orthogonal families of idempotents lift modulo the Jacobson radical.** Let `f : R →+* S` be
a ring homomorphism whose kernel lies in the Jacobson radical, along which idempotents lift. A
finite family of orthogonal idempotents of `S`, each orthogonal to the image of an idempotent `e`
of `R`, lifts to a family of orthogonal idempotents of `R`, each orthogonal to `e`. For `e = 0`
this lifts arbitrary finite orthogonal families. -/
theorem OrthogonalIdempotents.lift_of_ker_le_jacobson_of_surjOn {I : Type*} [Finite I]
    {a : I → S} (ha : OrthogonalIdempotents a) {e : R} (he : IsIdempotentElem e)
    (h₁ : ∀ i, a i * f e = 0) (h₂ : ∀ i, f e * a i = 0) :
    ∃ a' : I → R, OrthogonalIdempotents a' ∧ f ∘ a' = a ∧ ∀ i, a' i * e = 0 ∧ e * a' i = 0 := by
  cases nonempty_fintype I
  obtain ⟨a', h₃, h₄, h₅⟩ := lift_of_ker_le_jacobson_of_surjOn_aux hJ hf
    (ha.embedding (Fintype.equivFin I).symm.toEmbedding) he (fun _ ↦ h₁ _) fun _ ↦ h₂ _
  exact ⟨_, h₃.embedding (Fintype.equivFin I).toEmbedding,
    by ext x; simpa using congr($h₄ (Fintype.equivFin I x)), fun _ ↦ h₅ _⟩

/-- **Orthogonal families of idempotents lift with a prescribed sum modulo the Jacobson
radical.** Let `f : R →+* S` be a ring homomorphism whose kernel lies in the Jacobson radical, along
which idempotents lift. A finite family of orthogonal idempotents of `S` summing to the image of an
idempotent `e` of `R` lifts to a family of orthogonal idempotents of `R` summing to `e`. -/
theorem OrthogonalIdempotents.lift_sum_eq_of_ker_le_jacobson_of_surjOn {I : Type*} [Fintype I]
    {a : I → S} (ha : OrthogonalIdempotents a) {e : R} (he : IsIdempotentElem e)
    (hsum : ∑ i, a i = f e) :
    ∃ a' : I → R, OrthogonalIdempotents a' ∧ f ∘ a' = a ∧ ∑ i, a' i = e := by
  classical
  -- Lift `a` orthogonally to `1 - e`; then each `a' i` lies below `e`.
  have hae (i : I) : a i * f e = a i := by simp [← hsum, Finset.mul_sum, ha.mul_eq]
  have hea (i : I) : f e * a i = a i := by simp [← hsum, Finset.sum_mul, ha.mul_eq]
  obtain ⟨a', h₁, h₂, h₃⟩ := ha.lift_of_ker_le_jacobson_of_surjOn hJ hf he.one_sub
    (fun i ↦ by rw [map_sub, map_one, mul_sub, mul_one, hae, sub_self])
    (fun i ↦ by rw [map_sub, map_one, sub_mul, one_mul, hea, sub_self])
  have h₂' (i : I) : f (a' i) = a i := congr_fun h₂ i
  have hae' (i : I) : a' i * e = a' i := by
    simpa [mul_sub, sub_eq_zero, eq_comm] using (h₃ i).1
  have hea' (i : I) : e * a' i = a' i := by
    simpa [sub_mul, sub_eq_zero, eq_comm] using (h₃ i).2
  -- `e - ∑ a' i` is an idempotent in the kernel, hence in the radical, hence zero.
  have h := (h₁.isIdempotentElem_sum (s := .univ)).sub he (by simp [Finset.sum_mul, hae'])
    (by simp [Finset.mul_sum, hea'])
  refine ⟨a', h₁, h₂, (sub_eq_zero.1 (h.eq_zero_of_mem_jacobson (hJ ?_))).symm⟩
  simp [RingHom.mem_ker, h₂', hsum]

/-- **Complete families of orthogonal idempotents lift modulo the Jacobson radical.** Let
`f : R →+* S` be a ring homomorphism whose kernel lies in the Jacobson radical, along which
idempotents lift. A finite complete family of orthogonal idempotents of `S` lifts to a complete
family of orthogonal idempotents of `R`. -/
theorem CompleteOrthogonalIdempotents.lift_of_ker_le_jacobson_of_surjOn {I : Type*} [Fintype I]
    {a : I → S} (ha : CompleteOrthogonalIdempotents a) :
    ∃ a' : I → R, CompleteOrthogonalIdempotents a' ∧ f ∘ a' = a := by
  obtain ⟨a', h₁, h₂, h₃⟩ := ha.toOrthogonalIdempotents.lift_sum_eq_of_ker_le_jacobson_of_surjOn
    hJ hf .one (by rw [ha.complete, map_one])
  exact ⟨a', ⟨h₁, h₃⟩, h₂⟩
