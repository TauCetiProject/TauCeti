/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Lift
public import TauCeti.RingTheory.Idempotents.Lifting.Jacobson
import TauCeti.RingTheory.Idempotents.Jacobson

/-!
# Lifting matrix units modulo an ideal in the Jacobson radical

Let `f : R →+* S` be a ring homomorphism, not necessarily between commutative rings, whose kernel
lies in the Jacobson radical of `R`, and along which idempotents lift: every idempotent of `S` is
the image of an idempotent of `R`. This file shows
that systems of matrix units lift along `f`: a family `Ēᵢⱼ` in `S` with `Ēᵢⱼ Ēₖₗ = δⱼₖ Ēᵢₗ`
whose diagonal sums to the image of an idempotent `e` lifts to such a family in `R` whose diagonal
sums to `e`. In particular complete systems of matrix units (`TauCeti.IsMatrixUnits`) lift, and so
do block systems: a complete family of orthogonal idempotents of `S` together with a system of
matrix units in each of their corners, as in a product `∏ᵢ M_{dᵢ}(k)` of matrix algebras.

This is how a ring whose radical quotient is a product of matrix algebras, for instance a
Cayley–Hamilton algebra over a henselian local ring, acquires matrix units of its own, from which
it is recognised as a generalized matrix algebra.

The entries of a system of matrix units are automatically in the range of `f`: off the diagonal,
`Ēᵢⱼ` is the difference of the idempotents `Ēᵢᵢ + Ēᵢⱼ` and `Ēᵢᵢ`. The proof first lifts the
diagonal `Ēᵢᵢ` to orthogonal idempotents `dᵢ` summing to `e`
(`OrthogonalIdempotents.lift_of_ker_le_jacobson_of_surjOn`). Fix an index `b`, and lift `Ē_{bi}`
and `Ē_{ib}` to elements `Xᵢ ∈ d_b R dᵢ` and `Yᵢ ∈ dᵢ R d_b`. Then `Xᵢ Yᵢ` lies in the corner of
`d_b` and is congruent to `d_b`, so it has an inverse `tᵢ` there. With `Fᵢ = Yᵢ tᵢ`, the elements
`Fᵢ Xⱼ` form a system of matrix units: `Xⱼ Fₖ = δⱼₖ d_b`, and `Fᵢ Xᵢ` is an idempotent commuting
with `dᵢ` and congruent to it, hence equal to it.

## Main results

* `IsIdempotentElem.lift_matrixUnits_of_ker_le_jacobson`: matrix units in the corner of the image
  of an idempotent `e` lift to matrix units in the corner of `e`.
* `TauCeti.IsMatrixUnits.lift_of_ker_le_jacobson`: complete systems of matrix units lift.
* `CompleteOrthogonalIdempotents.lift_matrixUnits_of_ker_le_jacobson`: block systems of matrix
  units, one in the corner of each member of a complete family of orthogonal idempotents, lift.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM 131, Springer (2001), §21,
  for lifting idempotents and matrix units modulo an ideal in the radical.
* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415v2, proof of Theorem 2.22, p. 34.
-/

public section

open TauCeti

variable {R S : Type*} [Ring R] [Ring S] {f : R →+* S}

/-- Products `Fᵢ Xⱼ` form matrix units when `Xⱼ ∈ d_b R dⱼ`, `Fᵢ ∈ dᵢ R` and `Xᵢ Fᵢ = d_b`, for
orthogonal idempotents `d`. -/
private theorem mul_mul_mul_eq_ite {n : Type*} [DecidableEq n] {d : n → R}
    (hd : OrthogonalIdempotents d) {b : n} {X F : n → R} (hdX : ∀ i, d b * X i = X i)
    (hXd : ∀ i, X i * d i = X i) (hdF : ∀ i, d i * F i = F i) (hXF : ∀ i, X i * F i = d b)
    (i j k l : n) :
    F i * X j * (F k * X l) = if j = k then F i * X l else 0 := by
  rw [mul_assoc, ← mul_assoc (X j)]
  split_ifs with h
  · rw [h, hXF, ← mul_assoc, mul_assoc (F i), hdX]
  · calc F i * (X j * F k * X l) = F i * (X j * d j) * (d k * F k) * X l := by
          rw [hXd, hdF]; simp only [mul_assoc]
      _ = F i * X j * (d j * d k) * F k * X l := by simp only [mul_assoc]
      _ = 0 := by rw [hd.ortho h]; simp

/-- The entries of a system of matrix units lie in the range of a ring homomorphism along which
idempotents lift: off the diagonal, `Ēᵢⱼ` is the difference of the idempotents `Ēᵢᵢ + Ēᵢⱼ` and
`Ēᵢᵢ`. -/
private theorem exists_eq_of_mul_eq {n : Type*} [DecidableEq n]
    (hf : Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e}) {Ē : n → n → S}
    (hĒ : ∀ i j k l, Ē i j * Ē k l = if j = k then Ē i l else 0) (i j : n) :
    ∃ x, f x = Ē i j := by
  obtain ⟨p, -, hp⟩ := hf (show IsIdempotentElem (Ē i i) by simp [IsIdempotentElem, hĒ])
  by_cases h : i = j
  · exact ⟨p, h ▸ hp⟩
  obtain ⟨q, -, hq⟩ := hf (show IsIdempotentElem (Ē i i + Ē i j) by
    simp [IsIdempotentElem, add_mul, mul_add, hĒ, Ne.symm h])
  exact ⟨q - p, by rw [map_sub, hq, hp, add_sub_cancel_left]⟩

variable (hJ : RingHom.ker f ≤ Ring.jacobson R)
  (hf : Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e})
include hJ hf

/-- The diagonal of a system of matrix units whose diagonal sums to `f e` lifts to orthogonal
idempotents summing to `e`. -/
private theorem exists_orthogonalIdempotents_sum_eq {n : Type*} [Fintype n] [DecidableEq n]
    {e : R} (he : IsIdempotentElem e) {Ē : n → n → S}
    (hĒ : ∀ i j k l, Ē i j * Ē k l = if j = k then Ē i l else 0) (hsum : ∑ i, Ē i i = f e) :
    ∃ d : n → R, OrthogonalIdempotents d ∧ (∀ i, f (d i) = Ē i i) ∧ ∑ i, d i = e := by
  -- Lift the diagonal to orthogonal idempotents `d i`, orthogonal to `1 - e`.
  have hdiag : OrthogonalIdempotents fun i ↦ Ē i i :=
    ⟨fun i ↦ by simp [IsIdempotentElem, hĒ], fun i j h ↦ by simp [hĒ, h]⟩
  have hĒe (i : n) : Ē i i * f e = Ē i i := by simp [← hsum, Finset.mul_sum, hĒ]
  have heĒ (i : n) : f e * Ē i i = Ē i i := by simp [← hsum, Finset.sum_mul, hĒ]
  obtain ⟨d, hd, hfd, hde⟩ := hdiag.lift_of_ker_le_jacobson_of_surjOn hJ hf he.one_sub
    (fun i ↦ by rw [map_sub, map_one, mul_sub, mul_one, hĒe, sub_self])
    (fun i ↦ by rw [map_sub, map_one, sub_mul, one_mul, heĒ, sub_self])
  have hfd' (i : n) : f (d i) = Ē i i := congr_fun hfd i
  have hde' (i : n) : d i * e = d i := by
    have := (hde i).1; rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at this
  have hed' (i : n) : e * d i = d i := by
    have := (hde i).2; rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at this
  -- The `d i` sum to `e`: the difference is an idempotent in the kernel, hence zero.
  refine ⟨d, hd, hfd', ?_⟩
  have h := (hd.isIdempotentElem_sum (s := Finset.univ)).sub he (by simp [Finset.sum_mul, hde'])
    (by simp [Finset.mul_sum, hed'])
  refine (sub_eq_zero.1 (h.eq_zero_of_mem_jacobson (hJ ?_))).symm
  simp [RingHom.mem_ker, map_sub, map_sum, hfd', hsum]

/-- **Matrix units lift modulo the Jacobson radical.** Let `f : R →+* S` be a ring homomorphism
whose kernel lies in the Jacobson radical, along which idempotents lift, and let `e` be an
idempotent of `R`. A family `Ē` of elements of `S` with `Ēᵢⱼ Ēₖₗ = δⱼₖ Ēᵢₗ` whose diagonal sums to
`f e` lifts to a family `E` in `R` with `Eᵢⱼ Eₖₗ = δⱼₖ Eᵢₗ` whose diagonal sums to `e`. -/
theorem IsIdempotentElem.lift_matrixUnits_of_ker_le_jacobson {n : Type*} [Fintype n]
    [DecidableEq n] {e : R} (he : IsIdempotentElem e) {Ē : n → n → S}
    (hĒ : ∀ i j k l, Ē i j * Ē k l = if j = k then Ē i l else 0) (hsum : ∑ i, Ē i i = f e) :
    ∃ E : n → n → R, (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧
      ∑ i, E i i = e ∧ ∀ i j, f (E i j) = Ē i j := by
  have hĒ' (i j l : n) : Ē i j * Ē j l = Ē i l := by simp [hĒ]
  obtain ⟨d, hd, hfd, hdsum⟩ := exists_orthogonalIdempotents_sum_eq hJ hf he hĒ hsum
  cases isEmpty_or_nonempty n
  · exact ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, by rw [← hdsum]; simp,
      fun i ↦ isEmptyElim i⟩
  obtain ⟨b⟩ := ‹Nonempty n›
  -- Lift `Ē b i` and `Ē i b` to `X i ∈ d b R d i` and `Y i ∈ d i R d b`.
  choose x hx using fun i ↦ exists_eq_of_mul_eq hf hĒ b i
  choose y hy using fun i ↦ exists_eq_of_mul_eq hf hĒ i b
  set X : n → R := fun i ↦ d b * x i * d i
  set Y : n → R := fun i ↦ d i * y i * d b
  have hfX (i : n) : f (X i) = Ē b i := by simp [X, hx, hfd, hĒ']
  have hfY (i : n) : f (Y i) = Ē i b := by simp [Y, hy, hfd, hĒ']
  have hdX (i : n) : d b * X i = X i := by simp only [X, ← mul_assoc, (hd.idem b).eq]
  have hXd (i : n) : X i * d i = X i := by simp only [X, mul_assoc, (hd.idem i).eq]
  have hdY (i : n) : d i * Y i = Y i := by simp only [Y, ← mul_assoc, (hd.idem i).eq]
  have hYd (i : n) : Y i * d b = Y i := by simp only [Y, mul_assoc, (hd.idem b).eq]
  -- `X i * Y i` is invertible in the corner of `d b`, with inverse `t i`.
  choose t ht _ hft using fun i ↦ exists_mul_eq_of_map_eq_of_ker_le_jacobson hJ (hd.idem b)
    (w := X i * Y i) (by rw [← mul_assoc, hdX]) (by rw [mul_assoc, hYd])
    (by rw [map_mul, hfX, hfY, hĒ', hfd])
  clear_value X Y
  -- With `F i = Y i * t i`, the products `F i * X j` are matrix units.
  have hdF (i : n) : d i * (Y i * t i) = Y i * t i := by rw [← mul_assoc, hdY]
  have hXF (i : n) : X i * (Y i * t i) = d b := by rw [← mul_assoc, ht]
  have hmul := mul_mul_mul_eq_ite hd hdX hXd hdF hXF
  refine ⟨fun i j ↦ Y i * t i * X j, hmul, ?_, fun i j ↦ by simp [hfX, hfY, hft, hĒ']⟩
  -- Each `F i * X i` is an idempotent commuting with `d i` and congruent to it, so equal to it.
  rw [← hdsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hE : IsIdempotentElem (Y i * t i * X i) := by
    rw [IsIdempotentElem, hmul]; simp
  have hl : d i * (Y i * t i * X i) = Y i * t i * X i := by rw [← mul_assoc, hdF]
  have hr : Y i * t i * X i * d i = Y i * t i * X i := by rw [mul_assoc, hXd]
  refine hE.eq_of_commute_of_sub_mem_jacobson (hd.idem i) (hr.trans hl.symm) (hJ ?_)
  simp [RingHom.mem_ker, map_sub, hfX, hfY, hft, hfd, hĒ']

/-- **Complete systems of matrix units lift modulo the Jacobson radical.** Let `f : R →+* S` be a
ring homomorphism whose kernel lies in the Jacobson radical, along which idempotents lift. A
complete system of matrix units in `S` is the image of a complete system of matrix units in
`R`. -/
theorem TauCeti.IsMatrixUnits.lift_of_ker_le_jacobson {n : Type*} [Fintype n] [DecidableEq n]
    {Ē : n → n → S} (hĒ : IsMatrixUnits Ē) :
    ∃ E : n → n → R, IsMatrixUnits E ∧ ∀ i j, f (E i j) = Ē i j := by
  obtain ⟨E, h₁, h₂, h₃⟩ := IsIdempotentElem.one.lift_matrixUnits_of_ker_le_jacobson hJ hf
    hĒ.mul_eq (by rw [hĒ.sum_eq_one, map_one])
  exact ⟨E, ⟨h₁, h₂⟩, h₃⟩

/-- **Block systems of matrix units lift modulo the Jacobson radical.** Let `f : R →+* S` be a
ring homomorphism whose kernel lies in the Jacobson radical, along which idempotents lift.
Suppose that for each block `b`, the family `Ē b` satisfies `Ēᵢⱼ Ēₖₗ = δⱼₖ Ēᵢₗ`, and that the block
idempotents `∑ᵢ Ē b i i` form a complete family of orthogonal idempotents, as for the
matrix units of the factors of `∏_b M_{n_b}(k)`. Then `Ē` is the image of a family `E` in `R` with
the same properties. -/
theorem CompleteOrthogonalIdempotents.lift_matrixUnits_of_ker_le_jacobson {ι : Type*} [Fintype ι]
    {n : ι → Type*} [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)] {Ē : (b : ι) → n b → n b → S}
    (hc : CompleteOrthogonalIdempotents fun b ↦ ∑ i, Ē b i i)
    (hĒ : ∀ b i j k l, Ē b i j * Ē b k l = if j = k then Ē b i l else 0) :
    ∃ E : (b : ι) → n b → n b → R, CompleteOrthogonalIdempotents (fun b ↦ ∑ i, E b i i) ∧
      (∀ b i j k l, E b i j * E b k l = if j = k then E b i l else 0) ∧
      ∀ b i j, f (E b i j) = Ē b i j := by
  -- Lift the block idempotents, then the matrix units in the corner of each lifted idempotent.
  obtain ⟨e, he, hfe⟩ := hc.lift_of_ker_le_jacobson_of_surjOn hJ hf
  choose E h₁ h₂ h₃ using fun b ↦ (he.idem b).lift_matrixUnits_of_ker_le_jacobson hJ hf
    (hĒ b) (congr_fun hfe b).symm
  refine ⟨E, ?_, h₁, h₃⟩
  simpa only [h₂] using he
