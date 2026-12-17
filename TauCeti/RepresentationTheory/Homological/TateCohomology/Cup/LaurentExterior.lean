/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.DirectSum
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.ZModCoefficients

/-!
# Laurent and exterior monomials in cyclic Tate cohomology

For a finite cyclic group and trivial coefficients `ℤ/n`, write `t` for the inverse of the
periodicity class and `e` for the norm-kernel class of `1`. The monomials `t^j` and `t^j e`
generate their respective homogeneous groups in degrees `-2j` and `-2j - 1` when `n` divides
the order of the group. Each monomial has additive order `n`. For odd `n` their product is
the Laurent–exterior product, with zero product between two odd monomials.

The construction uses the normalized generators of `Cup.ZModCoefficients`. In particular,
when the group has order `n`, the Bockstein sends `e` to the class of `1`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), §IV.1.
-/

public noncomputable section

namespace TauCeti.TateCohomology

open scoped DirectSum

variable {G : Type} [CommGroup G] [Fintype G] {g : G} {n : ℕ}
  (hg : ∀ x, x ∈ Subgroup.zpowers g) (hn : n ∣ Nat.card G)

local notation "H" => (fun i : ℤ ↦ ModuleCat.carrier (tateCohomology (Rep.trivial ℤ G (ZMod n)) i))
local notation "TateRing" => (⨁ i : ℤ, H i)

private def ofGraded : GradedMonoid H →* TateRing where
  toFun x := DirectSum.of H x.fst x.snd
  map_one' := by
    rw [← gradedMonoid_mk_trivialOne (k := ℤ) (G := G) (ZMod n)]
    exact of_trivialOne (ZMod n)
  map_mul' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    -- The two sigma constructors are the inputs of the homogeneous multiplication formula.
    change DirectSum.of H _ (GradedMonoid.mk (A := H) i x * GradedMonoid.mk j y).snd = _
    exact (of_mul_of (ZMod n) x y).symm

private def gradedPeriodicityUnit : (GradedMonoid H)ˣ where
  val := GradedMonoid.mk (-2) (zmodPeriodicityClassInv hg)
  inv := GradedMonoid.mk 2 (zmodPeriodicityClass hg)
  val_inv := by
    rw [gradedMonoid_mk_mul_mk]
    exact (congrArg (GradedMonoid.mk (A := H) 0)
      (cupMul_zmodPeriodicityClassInv_zmodPeriodicityClass hg)).trans
      (gradedMonoid_mk_trivialOne (ZMod n))
  inv_val := by
    rw [gradedMonoid_mk_mul_mk]
    exact (congrArg (GradedMonoid.mk (A := H) 0)
      (cupMul_zmodPeriodicityClass_zmodPeriodicityClassInv hg)).trans
      (gradedMonoid_mk_trivialOne (ZMod n))

/-- The inverse periodicity class `t` as a unit in the direct sum ring of Tate cohomology. -/
def zmodPeriodicityUnit : TateRingˣ := Units.map ofGraded (gradedPeriodicityUnit hg)

/-- The value of the periodicity unit is the degree `-2` class `t`. -/
@[simp]
theorem coe_zmodPeriodicityUnit : ↑(zmodPeriodicityUnit (n := n) hg) =
    DirectSum.of H (-2) (zmodPeriodicityClassInv hg) := (rfl)

/-- The inverse of the periodicity unit is the degree `2` class `u`. -/
@[simp]
theorem coe_zmodPeriodicityUnit_inv : ↑(zmodPeriodicityUnit (n := n) hg)⁻¹ =
    DirectSum.of H 2 (zmodPeriodicityClass hg) := (rfl)

/-- The monomial `t^j` if `odd` is false and `t^j e` if `odd` is true. -/
def zmodLaurentMonomial (j : ℤ) (odd : Bool) : TateRing :=
  ↑(zmodPeriodicityUnit (n := n) hg ^ j) *
    if odd then DirectSum.of H (-1) (zmodNormKernelClass hn) else 1

/-- The even monomial is a power of the periodicity unit. -/
@[simp]
theorem zmodLaurentMonomial_false (j : ℤ) :
    zmodLaurentMonomial hg hn j false = ↑(zmodPeriodicityUnit (n := n) hg ^ j) := by
  simp [zmodLaurentMonomial]

/-- The odd monomial is a power of the periodicity unit times `e`. -/
@[simp]
theorem zmodLaurentMonomial_true (j : ℤ) : zmodLaurentMonomial hg hn j true =
    ↑(zmodPeriodicityUnit (n := n) hg ^ j) * DirectSum.of H (-1) (zmodNormKernelClass hn) :=
  (rfl)

private theorem degree_gradedPeriodicityUnit_zpow (j : ℤ) :
    (gradedPeriodicityUnit (n := n) hg ^ j).val.fst = -2 * j := by
  let degree : (GradedMonoid H)ˣ →* Multiplicative ℤ :=
    { toFun u := Multiplicative.ofAdd u.val.fst
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  calc
    _ = ((degree (gradedPeriodicityUnit (n := n) hg)) ^ j).toAdd :=
      congrArg Multiplicative.toAdd (map_zpow degree (gradedPeriodicityUnit (n := n) hg) j)
    _ = -2 * j := by
      rw [toAdd_zpow, Int.zsmul_eq_mul, mul_comm]
      rfl

/-- The monomial `t^j` is homogeneous of degree `-2j` and `t^j e` has degree `-2j - 1`. -/
theorem exists_of_eq_zmodLaurentMonomial (j : ℤ) (odd : Bool) :
    ∃ x : H (-2 * j + if odd then -1 else 0),
      DirectSum.of H _ x = zmodLaurentMonomial hg hn j odd := by
  let z := (gradedPeriodicityUnit (n := n) hg ^ j).val *
    if odd then GradedMonoid.mk (-1) (zmodNormKernelClass hn) else 1
  have hd : z.fst = -2 * j + if odd then -1 else 0 := by
    simp only [z, GradedMonoid.fst_mul, degree_gradedPeriodicityUnit_zpow]
    split <;> rfl
  have hm : ofGraded z = zmodLaurentMonomial hg hn j odd := by
    have hpow : ofGraded (gradedPeriodicityUnit (n := n) hg ^ j).val =
        ↑(zmodPeriodicityUnit (n := n) hg ^ j) := by
      rw [zmodPeriodicityUnit, ← map_zpow, Units.coe_map]
    dsimp only [z]
    rw [map_mul, hpow, zmodLaurentMonomial]
    by_cases ho : odd = true
    · rw [ite_eq_left ho, ite_eq_left ho]
      rfl
    · rw [ite_eq_right ho, ite_eq_right ho, map_one]
  let x := cast (congrArg H hd) z.snd
  have hx : z = GradedMonoid.mk (A := H) _ x :=
    Sigma.ext hd (cast_heq (congrArg H hd) z.snd).symm
  exact ⟨x, (congrArg ofGraded hx).symm.trans hm⟩

private theorem exists_zsmul_ofGraded (odd : Bool) (z : GradedMonoid H)
    (hd : z.fst = if odd then -1 else 0) :
    ∃ m : ℤ, m • (if odd then DirectSum.of H (-1) (zmodNormKernelClass hn) else 1) =
      ofGraded z := by
  rcases z with ⟨i, x⟩
  cases odd
  · have hi : i = 0 := hd
    subst i
    obtain ⟨m, hm⟩ := exists_zsmul_trivialOne_eq x
    exact ⟨m, by simpa only [Bool.false_eq_true, ite_false, ofGraded, MonoidHom.coe_mk,
      OneHom.coe_mk, ← of_trivialOne (ZMod n), ← map_zsmul] using congrArg (DirectSum.of H 0) hm⟩
  · have hi : i = -1 := hd
    subst i
    obtain ⟨m, hm⟩ := exists_zsmul_zmodNormKernelClass_eq hn x
    exact ⟨m, by simpa [ofGraded]
      using congrArg (DirectSum.of H (-1)) hm⟩

/-- Every class of degree `-2j` or `-2j - 1` is an integer multiple of the corresponding
normalized monomial. -/
theorem exists_zsmul_zmodLaurentMonomial_eq (j : ℤ) (odd : Bool)
    (x : H (-2 * j + if odd then -1 else 0)) :
    ∃ m : ℤ, m • zmodLaurentMonomial hg hn j odd = DirectSum.of H _ x := by
  let z := (gradedPeriodicityUnit (n := n) hg ^ (-j)).val * GradedMonoid.mk (A := H) _ x
  have hd : z.fst = if odd then -1 else 0 := by
    simp only [z, GradedMonoid.fst_mul, degree_gradedPeriodicityUnit_zpow]
    dsimp only [GradedMonoid.mk]
    omega
  obtain ⟨m, hm⟩ := exists_zsmul_ofGraded hn odd z hd
  have hz : ofGraded z = ↑(zmodPeriodicityUnit (n := n) hg ^ (-j)) * DirectSum.of H _ x := by
    simp only [z, map_mul, zmodPeriodicityUnit, ← map_zpow, Units.coe_map]
    rfl
  refine ⟨m, ?_⟩
  rw [zmodLaurentMonomial, ← mul_smul_comm, hm, hz, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  simp

/-- Both the even and odd monomials have additive order `n`. -/
theorem zsmul_zmodLaurentMonomial_eq_zero_iff (j : ℤ) (odd : Bool) (m : ℤ) :
    m • zmodLaurentMonomial hg hn j odd = 0 ↔ (n : ℤ) ∣ m := by
  rw [zmodLaurentMonomial, ← mul_smul_comm, Units.mul_right_eq_zero]
  cases odd
  · simp only [Bool.false_eq_true, ite_false]
    rw [← of_trivialOne (k := ℤ) (G := G) (ZMod n), ← map_zsmul,
      map_eq_zero_iff _ (DirectSum.of_injective 0), zsmul_trivialOne_eq_zero_iff hn]
  · rw [ite_eq_left (rfl : true = true), ← map_zsmul,
      map_eq_zero_iff _ (DirectSum.of_injective (-1)),
      zsmul_zmodNormKernelClass_eq_zero_iff hn]

private theorem normKernel_commute_periodicityUnit :
    Commute (DirectSum.of H (-1) (zmodNormKernelClass hn)) ↑(zmodPeriodicityUnit (n := n) hg) := by
  rw [coe_zmodPeriodicityUnit]
  have h := cupMul_comm (R := ZMod n) (by decide : -1 + -2 = (-3 : ℤ))
    (zmodNormKernelClass hn) (zmodPeriodicityClassInv hg)
  rw [Int.negOnePow_even _ (by decide : Even ((-1 : ℤ) * -2)), one_smul] at h
  exact (of_mul_of (ZMod n) (zmodNormKernelClass hn) (zmodPeriodicityClassInv hg)).trans
    ((congrArg (DirectSum.of H (-3)) h).trans
      (of_mul_of (ZMod n) (zmodPeriodicityClassInv hg) (zmodNormKernelClass hn)).symm)

/-- Multiply normalized Laurent monomials by adding exponents and taking the exterior product
of their factors in `e`. -/
theorem zmodLaurentMonomial_mul (hodd : Odd n) (i j : ℤ) (a b : Bool) :
    zmodLaurentMonomial hg hn i a * zmodLaurentMonomial hg hn j b =
      if a && b then 0 else zmodLaurentMonomial hg hn (i + j) (a || b) := by
  have hcomm := (normKernel_commute_periodicityUnit hg hn).units_zpow_right j
  have he : DirectSum.of H (-1) (zmodNormKernelClass hn) *
      DirectSum.of H (-1) (zmodNormKernelClass hn) = 0 := by
    rw [of_mul_of]
    exact (congrArg (DirectSum.of H (-2)) (cupMul_zmodNormKernelClass_self_eq_zero hn hodd)).trans
      (map_zero _)
  cases a <;> cases b
  · simp [← Units.val_mul, ← zpow_add]
  · simp [← mul_assoc, ← Units.val_mul, ← zpow_add]
  · simp only [zmodLaurentMonomial_true, zmodLaurentMonomial_false, Bool.true_and,
      Bool.false_eq_true, ite_false, Bool.true_or]
    rw [mul_assoc, hcomm.eq, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  · simp only [zmodLaurentMonomial_true, Bool.true_and, ite_true]
    rw [mul_assoc, ← mul_assoc (DirectSum.of H (-1) _), hcomm.eq, mul_assoc _ _ _, he, mul_zero,
      mul_zero]

end TauCeti.TateCohomology
