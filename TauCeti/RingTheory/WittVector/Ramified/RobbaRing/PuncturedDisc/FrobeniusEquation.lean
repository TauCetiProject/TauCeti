/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Boundary
public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.Map

import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.Archimedean.Dilation
import TauCeti.LinearAlgebra.Matrix.MulVec.Solution
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Glue
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.PositiveTwist

/-!
# Solutions of Frobenius equations on the punctured disc

Let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in `[r, s]`
(`TauCeti.RamifiedWittVector.IntervalRing`), and let `B_(0,r]` be the ring of functions on the
punctured disc with exponents in `(0, r]` (`TauCeti.RamifiedWittVector.PuncturedPeriodDiscRing`).
The Frobenius divides exponents by the cardinality `q` of the residue field of `O`, so it is a map
`φ : B_(0,q r] → B_(0,r]`. For a square matrix `M` and a vector `y` over `B_(0,r]`, consider the
equation

`M φ(x) - x = y`

on the punctured disc with exponents in `(0, r]`, for a vector `x` over `B_(0,q r]`. This file shows
that its solutions are the same as those on the fundamental annulus: a vector over `B_[r,q r]` that
satisfies the equation on the circle with exponent `r` extends uniquely to a solution on the
punctured disc. The equation itself gives the extension. If `x` is defined for exponents in
`[q v, q r]`, then `M φ(x) - y` is defined for exponents in `[v, r]`. By the identity theorem it
agrees with `x` on the overlap, because it does on the circle with exponent `r`, and so the two
functions glue. The matrix `M` need not be invertible.

Let `V` be a matrix over `B_(0,q r]` that is invertible on the circle with exponent `r`. For
`M = π ^ (-n) V` and large `n` the equation has a solution over the fundamental annulus for every
`y` (`TauCeti.RamifiedWittVector.exists_forall_mulVec_boundaryFrobenius_sub_eq_norm_le`), and hence
also on the punctured disc.

## Main results

* `existsUnique_puncturedDiscToInterval_eq_and_mulVec_puncturedDiscFrobenius_sub_eq`, in the
  namespace `TauCeti.RamifiedWittVector`: existence and uniqueness of the extension;
  `existsUnique_map_puncturedDiscToInterval_eq_and_mul_map_puncturedDiscFrobenius_sub_eq`: the same
  for matrices instead of vectors.
* `TauCeti.RamifiedWittVector.exists_map_puncturedDiscToInterval_eq_of_zpow_smul_eq`: the special
  case of matrices whose columns are invariant under the twisted Frobenius `x ↦ π ^ n V φ(x)`.
* `TauCeti.RamifiedWittVector.puncturedDiscRestrict_det_dvd_puncturedDiscFrobenius_det`: the
  Frobenius maps the determinant of an invariant square matrix to a multiple of itself.
* `TauCeti.RamifiedWittVector.exists_forall_mulVec_puncturedDiscFrobenius_sub_eq`: solutions of
  `π ^ (-n) V φ(x) - x = y` on the punctured disc for all sufficiently large `n`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §6.2, for the use of such equations, and Proposition 6.2.2, for the twist by a large `n`.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing
open scoped Matrix

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} (hr : 0 < r)

local notation "q" => Nat.card (ResidueField O)

/-- The functions on the fundamental annulus with exponents in `[r, q r]`. -/
local notation "B₁" => IntervalRing hpow hπ hc hr
  (mul_pos (Iff.mpr Nat.cast_pos Nat.card_pos) hr : 0 < (q : ℝ) * r)

/-- Restriction of functions on the punctured disc to the boundary circle with exponent `r`. -/
local notation "res" =>
  (puncturedDiscToInterval hr le_rfl le_rfl :
    PuncturedPeriodDiscRing hpow hπ hc r → IntervalRing hpow hπ hc hr hr)

/-- The exponents of the fundamental annulus are in order. -/
local notation "r≤qr" =>
  (le_natCard_mul (le_of_lt hr) : r ≤ (q : ℝ) * r)

/-- The ring of functions on the punctured disc. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc

/-- Restriction from the punctured disc to the boundary circle factors through the fundamental
annulus. -/
theorem boundaryRestrict_puncturedDiscToInterval (x : D (q * r)) :
    boundaryRestrict hpow hπ hc hr (puncturedDiscToInterval hr r≤qr le_rfl x) =
      puncturedDiscToInterval hr le_rfl le_rfl (puncturedDiscRestrict hpow hπ hc r≤qr x) := by
  rw [boundaryRestrict_apply, intervalRingRestrict_puncturedDiscToInterval,
    puncturedDiscToInterval_puncturedDiscRestrict]

/-- On functions on the punctured disc, `boundaryFrobenius` is the Frobenius, followed by
restriction to the boundary circle. -/
theorem boundaryFrobenius_puncturedDiscToInterval (x : D (q * r)) :
    boundaryFrobenius hpow hπ hc hr (puncturedDiscToInterval hr r≤qr le_rfl x) =
      puncturedDiscToInterval hr le_rfl le_rfl (puncturedDiscFrobenius hpow hπ hc r x) := by
  rw [boundaryFrobenius_apply, intervalRingRestrict_puncturedDiscToInterval,
    puncturedDiscToInterval_puncturedDiscFrobenius]

/-- The coefficient matrix `π ^ n V` of a twisted equation on the punctured disc restricts to
`π ^ n ρ(V)` on the boundary circle. -/
private theorem map_zpow_smul_map_puncturedDiscRestrict {m n : Type*} (V : Matrix m n (D (q * r)))
    (k : ℤ) :
    (puncturedDiscUniformizer hpow hπ hc r ^ k •
      V.map (puncturedDiscRestrict hpow hπ hc r≤qr)).map res =
        intervalRingUniformizer hpow hπ hc hr hr ^ k •
          (V.map (puncturedDiscToInterval hr r≤qr le_rfl)).map
            (boundaryRestrict hpow hπ hc hr) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Units.smul_def, smul_eq_mul, map_mul,
    puncturedDiscToInterval_puncturedDiscUniformizer_zpow, boundaryRestrict_puncturedDiscToInterval]

variable {κ : Type*} [Fintype κ]

variable {hr} in
/-- One step of the continuation. Let `X` be a vector over the annulus with exponents in
`[q v, q r]`. If its restriction `x` to the fundamental annulus satisfies the equation on the circle
with exponent `r`, then `X` extends to the exponents in `[v, q r]`. -/
private theorem exists_intervalRingRestrict_eq {M : Matrix κ κ (D r)} {y : κ → D r}
    {v : ℝ} (hv : 0 < v) (hqv : 0 < q * v) (hvr : q * v ≤ r)
    {X : κ → IntervalRing hpow hπ hc hqv (hqv.trans_le (hvr.trans r≤qr))} {x : κ → B₁}
    (hX : ∀ i, intervalRingRestrict hpow hπ hc _ _ hvr r≤qr le_rfl (X i) = x i)
    (hx : M.map res *ᵥ (boundaryFrobenius hpow hπ hc hr ∘ x) -
      boundaryRestrict hpow hπ hc hr ∘ x = res ∘ y) :
    ∃ X' : κ → IntervalRing hpow hπ hc hv (hqv.trans_le (hvr.trans r≤qr)), ∀ i,
      intervalRingRestrict hpow hπ hc _ _
        (le_mul_of_one_le_left hv.le (Nat.one_le_cast.2 Nat.card_pos)) (hvr.trans r≤qr) le_rfl
          (X' i) = X i := by
  have hvqv : v ≤ q * v := le_mul_of_one_le_left hv.le (Nat.one_le_cast.2 Nat.card_pos)
  -- The equation determines the function on `[v, r]`.
  let Z : κ → IntervalRing hpow hπ hc hv hr :=
    M.map (puncturedDiscToInterval hv (hvqv.trans hvr) le_rfl) *ᵥ
      (intervalRingFrobenius hpow hπ hc hv hr ∘ X) -
        puncturedDiscToInterval hv (hvqv.trans hvr) le_rfl ∘ y
  have hM : (M.map (puncturedDiscToInterval hv (hvqv.trans hvr) le_rfl)).map
      (intervalRingRestrict hpow hπ hc hv hr (hvqv.trans hvr) le_rfl le_rfl) = M.map res := by
    ext i j
    simp only [Matrix.map_apply, intervalRingRestrict_puncturedDiscToInterval]
  have hφ : intervalRingRestrict hpow hπ hc hv hr (hvqv.trans hvr) le_rfl le_rfl ∘
      intervalRingFrobenius hpow hπ hc hv hr ∘ X = boundaryFrobenius hpow hπ hc hr ∘ x := by
    ext i
    simp only [Function.comp_apply, ← hX, boundaryFrobenius_apply,
      intervalRingRestrict_intervalRingFrobenius, intervalRingRestrict_intervalRingRestrict]
  have hZ (i : κ) : intervalRingRestrict hpow hπ hc hv hr hvqv hvr le_rfl (Z i) =
      intervalRingRestrict hpow hπ hc _ _ le_rfl hvr r≤qr (X i) := by
    refine intervalRingRestrict_injective hvr le_rfl le_rfl ?_
    have h := RingHom.map_mulVec
      (intervalRingRestrict hpow hπ hc hv hr (hvqv.trans hvr) le_rfl le_rfl).toRingHom
      (M.map (puncturedDiscToInterval hv (hvqv.trans hvr) le_rfl))
      (intervalRingFrobenius hpow hπ hc hv hr ∘ X) i
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hM, hφ] at h
    simp only [Z, Pi.sub_apply, Function.comp_apply, map_sub, h,
      intervalRingRestrict_intervalRingRestrict, intervalRingRestrict_puncturedDiscToInterval]
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
    simpa only [Pi.sub_apply, Function.comp_apply, boundaryRestrict_apply, ← hX,
      intervalRingRestrict_intervalRingRestrict] using congrFun hx i
  choose X' hX' using fun i ↦ (existsUnique_intervalRingRestrict_eq hvqv hvr r≤qr (hZ i)).exists
  exact ⟨X', fun i ↦ (hX' i).2⟩

/-- **Solutions of a Frobenius equation on the fundamental annulus extend to the punctured disc.**
Let `M` be a matrix and `y` a vector over `B_(0,r]`. If a vector `x` over the fundamental annulus
with exponents in `[r, q r]` satisfies `M φ(x) - x = y` on the circle with exponent `r`, then it is
the restriction of a unique vector over `B_(0,q r]` that satisfies this equation on the punctured
disc with exponents in `(0, r]`. -/
theorem existsUnique_puncturedDiscToInterval_eq_and_mulVec_puncturedDiscFrobenius_sub_eq
    {M : Matrix κ κ (D r)} {y : κ → D r} {x : κ → B₁}
    (hx : M.map res *ᵥ (boundaryFrobenius hpow hπ hc hr ∘ x) -
      boundaryRestrict hpow hπ hc hr ∘ x = res ∘ y) :
    ∃! X : κ → D (q * r), puncturedDiscToInterval hr r≤qr le_rfl ∘ X = x ∧
      M *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ X) -
        puncturedDiscRestrict hpow hπ hc r≤qr ∘ X = y := by
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have : (0 : ℝ) < q := one_pos.trans hq
  have hu0 (k : ℕ) : 0 < r / q ^ k := by positivity
  have hur (k : ℕ) : r / q ^ k ≤ r := div_le_self hr.le (one_le_pow₀ hq.le)
  -- Extend `x` step by step to the annuli with exponents in `[v, q r]`.
  have hext : ∀ v ∈ Set.Ioc 0 r, ∀ (hv : 0 < v) (hvr : v ≤ r),
      ∃ X : κ → IntervalRing hpow hπ hc hv (hv.trans_le (hvr.trans r≤qr)), ∀ i,
        intervalRingRestrict hpow hπ hc _ _ hvr r≤qr le_rfl (X i) = x i := by
    refine forall_mem_Ioc_of_mul hq
      (fun _ _ ↦ ⟨x, fun i ↦ by rw [intervalRingRestrict_self, AlgHom.id_apply]⟩) ?_ ?_
    · intro v w hv hvw hwr hX _ _
      obtain ⟨X, hX⟩ := hX hv (hvw.trans hwr)
      exact ⟨fun i ↦ intervalRingRestrict hpow hπ hc _ _ hvw (hwr.trans r≤qr) le_rfl (X i),
        fun i ↦ by rw [intervalRingRestrict_intervalRingRestrict, hX]⟩
    · intro v hv hqv hX _ _
      obtain ⟨X, hX⟩ := hX (by positivity) hqv
      obtain ⟨X', hX'⟩ := exists_intervalRingRestrict_eq hv _ hqv hX hx
      exact ⟨X', fun i ↦ by rw [← hX, ← hX', intervalRingRestrict_intervalRingRestrict]⟩
  choose Y hY using fun k ↦ hext _ ⟨hu0 k, hur k⟩ (hu0 k) (hur k)
  -- The extensions are compatible, because restriction is injective.
  have hcof (s : ℝ) (hs : 0 < s) (_ : s ≤ q * r) : ∃ k : ℕ, r / q ^ k ≤ s :=
    (exists_div_pow_lt r hq hs).imp fun _ ↦ le_of_lt
  have hX (i : κ) := (existsUnique_puncturedDiscToInterval_eq hu0
    (fun k ↦ (hur k).trans r≤qr) hcof (fun k ↦ Y k i) fun k l hkl ↦
      intervalRingRestrict_injective (hur l) r≤qr le_rfl (by
        rw [intervalRingRestrict_intervalRingRestrict, hY, hY])).exists
  choose X hX using hX
  have hXx : puncturedDiscToInterval hr r≤qr le_rfl ∘ X = x := funext fun i ↦ by
    rw [← hY 0, ← hX, Function.comp_apply, intervalRingRestrict_puncturedDiscToInterval]
  refine ⟨X, ⟨hXx, ?_⟩, fun X' hX' ↦ funext fun i ↦
    puncturedDiscToInterval_injective hr r≤qr le_rfl (congrFun (hX'.1.trans hXx.symm) i)⟩
  -- The equation holds on the circle with exponent `r`, hence on the punctured disc.
  refine funext fun i ↦ puncturedDiscToInterval_injective hr le_rfl le_rfl ?_
  have hφ : res ∘ puncturedDiscFrobenius hpow hπ hc r ∘ X =
      boundaryFrobenius hpow hπ hc hr ∘ x := by
    ext i
    simp only [← hXx, Function.comp_apply, boundaryFrobenius_puncturedDiscToInterval]
  have h := RingHom.map_mulVec
    (puncturedDiscToInterval hr le_rfl le_rfl : D r →ₐ[_] IntervalRing hpow hπ hc hr hr).toRingHom M
    (puncturedDiscFrobenius hpow hπ hc r ∘ X) i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ] at h
  rw [Pi.sub_apply, map_sub, h]
  simpa only [← hXx, Pi.sub_apply, Function.comp_apply, boundaryRestrict_puncturedDiscToInterval]
    using congrFun hx i

/-- **Matrix solutions of a Frobenius equation on the fundamental annulus extend to the punctured
disc.** Let `M` be a square matrix and `Y` a matrix over `B_(0,r]`. If a matrix `P` over the
fundamental annulus with exponents in `[r, q r]` satisfies `M φ(P) - P = Y` on the circle with
exponent `r`, then it is the restriction of a unique matrix over `B_(0,q r]` that satisfies this
equation on the punctured disc with exponents in `(0, r]`. -/
theorem existsUnique_map_puncturedDiscToInterval_eq_and_mul_map_puncturedDiscFrobenius_sub_eq
    {J : Type*} {M : Matrix κ κ (D r)} {Y : Matrix κ J (D r)} {P : Matrix κ J B₁}
    (hP : M.map res * P.map (boundaryFrobenius hpow hπ hc hr) -
      P.map (boundaryRestrict hpow hπ hc hr) = Y.map res) :
    ∃! Q : Matrix κ J (D (q * r)), Q.map (puncturedDiscToInterval hr r≤qr le_rfl) = P ∧
      M * Q.map (puncturedDiscFrobenius hpow hπ hc r) -
        Q.map (puncturedDiscRestrict hpow hπ hc r≤qr) = Y := by
  choose X hX hX' using fun j ↦
    existsUnique_puncturedDiscToInterval_eq_and_mulVec_puncturedDiscFrobenius_sub_eq hr
      ((Matrix.mul_map_sub_map_eq_iff.1 hP j).trans (Matrix.col_map Y _ j))
  obtain ⟨Q, rfl⟩ := (Matrix.colEquiv κ J (D (q * r))).surjective X
  refine ⟨Q, ⟨Matrix.ext_col fun j ↦ (Matrix.col_map Q _ j).trans (hX j).1,
    Matrix.mul_map_sub_map_eq_iff.2 fun j ↦ (hX j).2⟩, fun Q' hQ' ↦ Matrix.ext_col fun j ↦
      hX' j _ ⟨by rw [← Matrix.col_map, hQ'.1], Matrix.mul_map_sub_map_eq_iff.1 hQ'.2 j⟩⟩

/-- **Invariant matrices on the fundamental annulus extend to the punctured disc.** Let `V` be a
square matrix over `B_(0,q r]`. If a matrix `P` over the fundamental annulus with exponents in
`[r, q r]` satisfies `π ^ n V φ(P) = P` on the circle with exponent `r`, then it is the restriction
of a matrix over `B_(0,q r]` that satisfies this equation on the punctured disc with exponents in
`(0, r]`. -/
theorem exists_map_puncturedDiscToInterval_eq_of_zpow_smul_eq {J : Type*}
    {V : Matrix κ κ (D (q * r))} {n : ℤ} {P : Matrix κ J B₁}
    (hP : intervalRingUniformizer hpow hπ hc hr hr ^ n •
      ((V.map (puncturedDiscToInterval hr r≤qr le_rfl)).map (boundaryRestrict hpow hπ hc hr) *
        P.map (boundaryFrobenius hpow hπ hc hr)) = P.map (boundaryRestrict hpow hπ hc hr)) :
    ∃ Q : Matrix κ J (D (q * r)), Q.map (puncturedDiscToInterval hr r≤qr le_rfl) = P ∧
      puncturedDiscUniformizer hpow hπ hc r ^ n •
        (V.map (puncturedDiscRestrict hpow hπ hc r≤qr) *
          Q.map (puncturedDiscFrobenius hpow hπ hc r)) =
            Q.map (puncturedDiscRestrict hpow hπ hc r≤qr) := by
  obtain ⟨Q, ⟨hQ, hQ'⟩, -⟩ :=
    existsUnique_map_puncturedDiscToInterval_eq_and_mul_map_puncturedDiscFrobenius_sub_eq hr
      (M := puncturedDiscUniformizer hpow hπ hc r ^ n •
        V.map (puncturedDiscRestrict hpow hπ hc r≤qr)) (Y := 0) (P := P) (by
      rw [map_zpow_smul_map_puncturedDiscRestrict, Matrix.smul_mul, hP, sub_self,
        Matrix.map_zero _ (map_zero _)])
  exact ⟨Q, hQ, by rwa [Matrix.smul_mul, sub_eq_zero] at hQ'⟩

/-- If a square matrix `Q` over `B_(0,q r]` satisfies `M φ(Q) = Q` on the punctured disc with
exponents in `(0, r]`, for an invertible matrix `M`, then its determinant divides the image of the
determinant under the Frobenius there. -/
theorem puncturedDiscRestrict_det_dvd_puncturedDiscFrobenius_det [DecidableEq κ]
    {M : Matrix κ κ (D r)} (hM : IsUnit M) {Q : Matrix κ κ (D (q * r))}
    (hQ : M * Q.map (puncturedDiscFrobenius hpow hπ hc r) =
      Q.map (puncturedDiscRestrict hpow hπ hc r≤qr)) :
    puncturedDiscRestrict hpow hπ hc r≤qr Q.det ∣ puncturedDiscFrobenius hpow hπ hc r Q.det := by
  have h := congrArg Matrix.det hQ
  simp only [Matrix.det_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det] at h
  rw [← h]
  exact (((Matrix.isUnit_iff_isUnit_det M).1 hM).dvd_mul_left).1 dvd_rfl

/-- **The twisted Frobenius equation on a punctured disc.** Let `V` be a matrix over `B_(0,q r]`
that is invertible on the circle with exponent `r`, for instance an invertible matrix. For all
sufficiently large `n`, every vector `y` over `B_(0,r]` is `π ^ (-n) V φ(x) - x` for a vector `x`
over `B_(0,q r]`. The bound on `n` does not depend on `y`. -/
theorem exists_forall_mulVec_puncturedDiscFrobenius_sub_eq [DecidableEq κ]
    {V : Matrix κ κ (D (q * r))}
    (hV : IsUnit (V.map (puncturedDiscToInterval hr le_rfl r≤qr))) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∀ y : κ → D r, ∃ x : κ → D (q * r),
      puncturedDiscUniformizer hpow hπ hc r ^ (-n) •
          V.map (puncturedDiscRestrict hpow hπ hc r≤qr) *ᵥ
            (puncturedDiscFrobenius hpow hπ hc r ∘ x) -
        puncturedDiscRestrict hpow hπ hc r≤qr ∘ x = y := by
  have hV' : (V.map (puncturedDiscToInterval hr r≤qr le_rfl)).map (boundaryRestrict hpow hπ hc hr) =
      V.map (puncturedDiscToInterval hr le_rfl r≤qr) := by
    ext i j
    simp only [Matrix.map_apply, boundaryRestrict_puncturedDiscToInterval,
      puncturedDiscToInterval_puncturedDiscRestrict]
  obtain ⟨N, C, -, hC⟩ := exists_forall_mulVec_boundaryFrobenius_sub_eq_norm_le
    (U := V.map (puncturedDiscToInterval hr r≤qr le_rfl)) (hV'.symm ▸ hV)
  refine ⟨N, fun n hn y ↦ ?_⟩
  obtain ⟨x, hx, -⟩ := hC n hn (puncturedDiscToInterval hr le_rfl le_rfl ∘ y)
  obtain ⟨X, ⟨-, hX⟩, -⟩ :=
    existsUnique_puncturedDiscToInterval_eq_and_mulVec_puncturedDiscFrobenius_sub_eq hr
    (M := puncturedDiscUniformizer hpow hπ hc r ^ (-n) •
      V.map (puncturedDiscRestrict hpow hπ hc r≤qr)) (y := y) (x := x) (by
    rw [← hx, map_zpow_smul_map_puncturedDiscRestrict, Matrix.smul_mulVec])
  exact ⟨X, by rwa [Matrix.smul_mulVec] at hX⟩

end TauCeti.RamifiedWittVector
