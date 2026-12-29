/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.XPowSubOne
public import TauCeti.RingTheory.LambdaRing.Arithmetic.TruncatedCoaction
public import TauCeti.RingTheory.QWitt.Initial

import TauCeti.Data.PNat.Basic

/-!
# q-Witt vectors of a `Λ`-ring

Let `A` be a commutative ring with an arithmetic `Λ`-structure and Adams operations `ψ_n`, and let
`m` be a positive integer. The coaction and the Adams operations give ring homomorphisms

`s_m : A[q] / (q ^ m - 1) → qW_m(A)` and `c_m : qW_m(A) → A[q] / (q ^ m - 1)`

which are linear over `ℤ[q]`. The first extends the section `A → W_m(A)`. The second is determined
by `c_m(V_{m/d}(s_d(a))) = [m/d]_{q ^ d} ψ_d(a)` for `d ∣ m` and `a ∈ A`. It is a `q`-deformation of
the ghost component `w_m : W_m(A) → A`, which it becomes for `q = 1`. The maps `c_m` turn the
Frobenius of q-Witt vectors into the quotient map `A[q] / (q ^ m - 1) → A[q] / (q ^ d - 1)`, and the
Verschiebung into multiplication by `[m/d]_{q ^ d}`.

Both composites of `s_m` and `c_m` are induced by the Adams operation `ψ_m`. So if `ψ_m` is
bijective, for instance if `A` is a perfect `Λ`-ring, then `qW_m(A)` is isomorphic to
`A[q] / (q ^ m - 1)`.

## Main definitions

* `TauCeti.ArithmeticLambdaStructure.comparisonSystem Λ`: the rings `A[q] / (q ^ m - 1)` as a
  q-FV-system over `A`.
* `TauCeti.ArithmeticLambdaStructure.qCoaction Λ m`: the map `s_m`.
* `TauCeti.ArithmeticLambdaStructure.qComparison Λ m`: the map `c_m`.
* `TauCeti.ArithmeticLambdaStructure.qComparisonEquiv Λ h`: the isomorphism `c_m` for bijective
  `ψ_m`.
* `TauCeti.ArithmeticLambdaStructure.qWittCoaction Λ m R`: the ring homomorphism `A → qW_m(R)` given
  by the coaction, for an `A`-algebra `R`.

## Main results

* `TauCeti.ArithmeticLambdaStructure.qComparison_qCoaction`,
  `TauCeti.ArithmeticLambdaStructure.qCoaction_qComparison`: the composites `c_m ∘ s_m` and
  `s_m ∘ c_m` are induced by `ψ_m`.
* `TauCeti.ArithmeticLambdaStructure.qComparison_frobenius`,
  `TauCeti.ArithmeticLambdaStructure.qComparison_verschiebung`: compatibility of `c_m` with the
  Frobenius and Verschiebung maps.
* `TauCeti.ArithmeticLambdaStructure.range_qComparison`: the image of `c_m` is
  `∑_{d ∣ m} [m/d]_{q ^ d} ψ_d(A)[q]`.
* `TauCeti.ArithmeticLambdaStructure.qComparison_surjective`,
  `TauCeti.ArithmeticLambdaStructure.qCoaction_surjective`,
  `TauCeti.ArithmeticLambdaStructure.qCoaction_injective`: `c_m` and `s_m` are surjective if `ψ_m`
  is, and `s_m` is injective if `ψ_m` is.
* `TauCeti.ArithmeticLambdaStructure.lift_one_qComparison_ofWitt`: at `q = 1` the map `c_m` is the
  ghost component `w_m`.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, §2.4, Lemmas 2.33–2.34,
  Corollary 2.35 and Proposition 2.36.
-/

public section

noncomputable section

namespace TauCeti.ArithmeticLambdaStructure

open AdjoinRoot BigWitt BigWittVector Polynomial QCrys TruncationSet

variable {A B : Type*} [CommRing A] [CommRing B] (Λ : ArithmeticLambdaStructure A) {d m : ℕ}

/-! ### The restriction of `c_m` to big Witt vectors -/

variable (m) in
/-- The restriction of `c_m` to `W_m(A)`, as an additive map. -/
private def wittComparison : BigWittVector (divisors m) A →+ AdjoinRoot (X ^ m - 1 : A[X]) :=
  (Finsupp.liftAddHom fun d : divisors m ↦
    (xPowSubOneTransfer (mem_divisors.1 d.property).1).comp
      ((of (X ^ (d : ℕ) - 1 : A[X])).comp
        (Λ.adams ((d : ℕ).toPNat (pos_of_mem d.property)))).toAddMonoidHom).comp
    (Λ.expansionEquiv m).symm.toAddMonoidHom

private theorem wittComparison_generator (h : d ∈ divisors m) (a : A) :
    Λ.wittComparison m (divisorsVerschiebung h (Λ.truncatedCoaction (divisors d) a)) =
      xPowSubOneTransfer (mem_divisors.1 h).1 (of _ (Λ.adams (d.toPNat (pos_of_mem h)) a)) := by
  simp only [wittComparison, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    expansionEquiv_symm_divisorsVerschiebung_truncatedCoaction]
  exact Finsupp.liftAddHom_apply_single _ _ _

private theorem wittComparison_truncatedCoaction (hm : 0 < m) (a : A) :
    Λ.wittComparison m (Λ.truncatedCoaction (divisors m) a) = of _ (Λ.adams (m.toPNat hm) a) := by
  have h := Λ.wittComparison_generator (mem_divisors_self hm.ne') a
  rwa [divisorsVerschiebung_self, xPowSubOneTransfer_self hm.ne'] at h

private theorem wittComparison_verschiebung (h : d ∈ divisors m)
    (x : BigWittVector (divisors d) A) :
    Λ.wittComparison m (divisorsVerschiebung h x) =
      xPowSubOneTransfer (mem_divisors.1 h).1 (Λ.wittComparison d x) := by
  induction x using Λ.bigWittVector_induction_on with
  | verschiebung e he a =>
    rw [divisorsVerschiebung_divisorsVerschiebung, wittComparison_generator,
      wittComparison_generator, xPowSubOneTransfer_xPowSubOneTransfer]
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem wittComparison_frobenius (h : d ∈ divisors m) (x : BigWittVector (divisors m) A) :
    Λ.wittComparison d (divisorsFrobenius h x) =
      algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1) (Λ.wittComparison m x) := by
  have hdm := (mem_divisors.1 h).1
  induction x using Λ.bigWittVector_induction_on with
  | verschiebung e he a =>
    have hem := (mem_divisors.1 he).1
    have hψ : (e.gcd d).toPNat (pos_of_mem (gcd_mem_divisors_right e h)) *
        (e / e.gcd d).toPNat (div_pos_of_mem_divisors (gcd_mem_divisors_left he d)) =
          e.toPNat (pos_of_mem he) :=
      PNat.eq (by simp [Nat.mul_div_cancel' (Nat.gcd_dvd_left e d)])
    rw [divisorsFrobenius_divisorsVerschiebung_gcd he h, divisorsFrobenius_truncatedCoaction,
      ← nsmul_eq_mul, map_nsmul, wittComparison_generator, adams_adams, hψ,
      wittComparison_generator, algHomOfDvd_xPowSubOneTransfer_gcd hem hdm, ← nsmul_eq_mul,
      algHomOfDvd_of]
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem wittComparison_truncatedCoaction_mul (hm : 0 < m) (a : A)
    (x : BigWittVector (divisors m) A) :
    Λ.wittComparison m (Λ.truncatedCoaction (divisors m) a * x) =
      of _ (Λ.adams (m.toPNat hm) a) * Λ.wittComparison m x := by
  induction x using Λ.bigWittVector_induction_on with
  | verschiebung e he b =>
    have hψ : e.toPNat (pos_of_mem he) * (m / e).toPNat (div_pos_of_mem_divisors he) =
        m.toPNat hm := PNat.eq (by simp [Nat.mul_div_cancel' (mem_divisors.1 he).1])
    rw [← divisorsVerschiebung_divisorsFrobenius_mul, divisorsFrobenius_truncatedCoaction,
      ← map_mul, wittComparison_generator, map_mul, map_mul, adams_adams, hψ,
      xPowSubOneTransfer_of_mul, wittComparison_generator]
  | zero => simp only [map_zero, mul_zero]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

private theorem wittComparison_mul (x y : BigWittVector (divisors m) A) :
    Λ.wittComparison m (x * y) = Λ.wittComparison m x * Λ.wittComparison m y := by
  induction x using Λ.bigWittVector_induction_on with
  | verschiebung d h a =>
    rw [mul_comm, ← divisorsVerschiebung_divisorsFrobenius_mul, mul_comm,
      wittComparison_verschiebung, wittComparison_truncatedCoaction_mul _ (pos_of_mem h), mul_comm,
      wittComparison_frobenius, xPowSubOneTransfer_algHomOfDvd_mul, wittComparison_generator,
      mul_comm]
  | zero => simp only [map_zero, zero_mul]
  | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']

private theorem wittComparison_one (hm : 0 < m) : Λ.wittComparison m 1 = 1 := by
  simpa using Λ.wittComparison_truncatedCoaction hm 1

/-- The rings `A[q] / (q ^ m - 1)` as a q-FV-system over a `Λ`-ring `A`. The Frobenius maps are the
quotient maps, and the Verschiebung maps are the transfers. The structure maps are the restrictions
of the maps `c_m` to big Witt vectors. -/
def comparisonSystem :
    QFVSystem ⊤ A fun m : (⊤ : TruncationSet) ↦ AdjoinRoot (X ^ (m : ℕ) - 1 : A[X]) where
  structureMap m :=
    { Λ.wittComparison m with
      map_one' := Λ.wittComparison_one (pos_of_mem m.property)
      map_mul' := Λ.wittComparison_mul }
  q _ := root _
  frobenius h := (algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1)).toRingHom
  verschiebung h := xPowSubOneTransfer (mem_divisors.1 h).1
  q_pow m := root_X_pow_sub_one_pow m
  frobenius_q _ := algHomOfDvd_root _ _ _
  verschiebung_q_mul _ := xPowSubOneTransfer_root_mul _
  frobenius_structureMap h x := (Λ.wittComparison_frobenius h x).symm
  verschiebung_structureMap h x := (Λ.wittComparison_verschiebung h x).symm
  frobenius_verschiebung _ := algHomOfDvd_xPowSubOneTransfer _
  verschiebung_frobenius _ := xPowSubOneTransfer_algHomOfDvd _

@[simp]
theorem comparisonSystem_q (m : (⊤ : TruncationSet)) : Λ.comparisonSystem.q m = root _ :=
  (rfl)

@[simp]
theorem comparisonSystem_frobenius {d m : (⊤ : TruncationSet)} (h : (d : ℕ) ∈ divisors m) :
    Λ.comparisonSystem.frobenius h =
      (algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1)).toRingHom :=
  (rfl)

@[simp]
theorem comparisonSystem_verschiebung {d m : (⊤ : TruncationSet)} (h : (d : ℕ) ∈ divisors m) :
    Λ.comparisonSystem.verschiebung h = xPowSubOneTransfer (mem_divisors.1 h).1 :=
  (rfl)

@[simp]
theorem comparisonSystem_structureMap_truncatedCoaction (m : (⊤ : TruncationSet)) (a : A) :
    Λ.comparisonSystem.structureMap m (Λ.truncatedCoaction (divisors m) a) =
      of _ (Λ.adams ((m : ℕ).toPNat (pos_of_mem m.property)) a) :=
  Λ.wittComparison_truncatedCoaction _ a

/-! ### The maps `s_m` and `c_m` -/

variable (m) in
/-- The map `s_m : A[q] / (q ^ m - 1) → qW_m(A)` for a `Λ`-ring `A`: the ring homomorphism with
`q ↦ q` extending the section `A → W_m(A)` given by the coaction. -/
def qCoaction : AdjoinRoot (X ^ m - 1 : A[X]) →+* QWittVector m A :=
  AdjoinRoot.lift ((QWittVector.ofWitt m A).comp (Λ.truncatedCoaction (divisors m)))
    (QWittVector.q m A) (by simp)

@[simp]
theorem qCoaction_of (a : A) :
    Λ.qCoaction m (of _ a) = QWittVector.ofWitt m A (Λ.truncatedCoaction (divisors m) a) :=
  lift_of _

@[simp]
theorem qCoaction_root : Λ.qCoaction m (root _) = QWittVector.q m A :=
  lift_root _

/-- The map `c_m : qW_m(A) → A[q] / (q ^ m - 1)` for a `Λ`-ring `A`: the ring homomorphism with
`q ↦ q` and `V_{m/d}(s_d(a)) ↦ [m/d]_{q ^ d} ψ_d(a)` for `d ∣ m` and `a ∈ A`. -/
def qComparison (m : ℕ+) : QWittVector m A →+* AdjoinRoot (X ^ (m : ℕ) - 1 : A[X]) :=
  (QWittVector.systemHom Λ.comparisonSystem).app ⟨m, mem_top.2 m.pos⟩

/-- The maps `c_m` are the components of the morphism from the q-FV-system of q-Witt vectors to
`Λ.comparisonSystem`. -/
theorem systemHom_comparisonSystem_app (m : ℕ+) :
    (QWittVector.systemHom Λ.comparisonSystem).app ⟨m, mem_top.2 m.pos⟩ = Λ.qComparison m :=
  (rfl)

@[simp]
theorem qComparison_q (m : ℕ+) : Λ.qComparison m (QWittVector.q m A) = root _ :=
  QWittVector.hom_app_q (QWittVector.systemHom Λ.comparisonSystem) ⟨m, mem_top.2 m.pos⟩

private theorem qComparison_ofWitt (m : ℕ+) (x : BigWittVector (divisors m) A) :
    Λ.qComparison m (QWittVector.ofWitt m A x) = Λ.wittComparison m x :=
  QWittVector.hom_app_ofWitt (QWittVector.systemHom Λ.comparisonSystem) ⟨m, mem_top.2 m.pos⟩ x

/-- `c_d(F_{m/d}(x))` is the image of `c_m(x)` in `A[q] / (q ^ d - 1)`. -/
@[simp]
theorem qComparison_frobenius {d m : ℕ+} (h : (d : ℕ) ∈ divisors m) (x : QWittVector m A) :
    Λ.qComparison d (QWittVector.frobenius h x) =
      algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1) (Λ.qComparison m x) :=
  QWittVector.hom_app_frobenius (QWittVector.systemHom Λ.comparisonSystem)
    (d := ⟨d, mem_top.2 d.pos⟩) (m := ⟨m, mem_top.2 m.pos⟩) h x

/-- `c_m(V_{m/d}(x)) = [m/d]_{q ^ d} c_d(x)`, where the right hand side denotes the transfer
`A[q] / (q ^ d - 1) → A[q] / (q ^ m - 1)`. -/
@[simp]
theorem qComparison_verschiebung {d m : ℕ+} (h : (d : ℕ) ∈ divisors m) (x : QWittVector d A) :
    Λ.qComparison m (QWittVector.verschiebung h x) =
      xPowSubOneTransfer (mem_divisors.1 h).1 (Λ.qComparison d x) :=
  QWittVector.hom_app_verschiebung (QWittVector.systemHom Λ.comparisonSystem)
    (d := ⟨d, mem_top.2 d.pos⟩) (m := ⟨m, mem_top.2 m.pos⟩) h x

/-- `c_m(s_m(a)) = ψ_m(a)` for `a ∈ A`. -/
@[simp]
theorem qComparison_ofWitt_truncatedCoaction (m : ℕ+) (a : A) :
    Λ.qComparison m (QWittVector.ofWitt m A (Λ.truncatedCoaction (divisors m) a)) =
      of _ (Λ.adams m a) := by
  rw [qComparison_ofWitt, wittComparison_truncatedCoaction _ m.pos, PNat.coe_toPNat]

/-- `c_m(V_{m/d}(s_d(a))) = [m/d]_{q ^ d} ψ_d(a)` for `d ∣ m` and `a ∈ A`. -/
@[simp]
theorem qComparison_ofWitt_divisorsVerschiebung_truncatedCoaction {d m : ℕ+}
    (h : (d : ℕ) ∈ divisors m) (a : A) :
    Λ.qComparison m (QWittVector.ofWitt m A
        (divisorsVerschiebung h (Λ.truncatedCoaction (divisors d) a))) =
      qInteger (root (X ^ (m : ℕ) - 1 : A[X]) ^ (d : ℕ)) (m / d) * of _ (Λ.adams d a) := by
  rw [← QWittVector.verschiebung_ofWitt, qComparison_verschiebung,
    qComparison_ofWitt_truncatedCoaction, xPowSubOneTransfer_of]

/-- To prove a property of all q-Witt vectors of a `Λ`-ring `A` it suffices to prove it for the
elements `q ^ n V_{m/d}(s_d(a))`, for zero and for sums. -/
@[elab_as_elim]
theorem qWittVector_induction_on {m : ℕ+} {P : QWittVector m A → Prop} (x : QWittVector m A)
    (q_pow_mul : ∀ (n : ℕ) (d : ℕ+) (h : (d : ℕ) ∈ divisors m) (a : A),
      P (QWittVector.q m A ^ n * QWittVector.ofWitt m A
        (divisorsVerschiebung h (Λ.truncatedCoaction (divisors d) a))))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  induction x using QWittVector.induction_on with
  | add x y hx hy => exact add x y hx hy
  | q_pow_mul n w =>
    induction w using Λ.bigWittVector_induction_on with
    | verschiebung d h a =>
      lift d to ℕ+ using pos_of_mem h
      exact q_pow_mul n d h a
    | zero => rwa [map_zero, mul_zero]
    | add x y hx hy => rw [map_add, mul_add]; exact add _ _ hx hy

/-! ### The composites of `s_m` and `c_m` -/

/-- **The composite `c_m ∘ s_m`** is the `ℤ[q]`-linear extension of `ψ_m`. -/
@[simp]
theorem qComparison_qCoaction (m : ℕ+) (x : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) :
    Λ.qComparison m (Λ.qCoaction m x) = AdjoinRoot.map (Λ.adams m) _ _ (by simp) x := by
  suffices (Λ.qComparison m).comp (Λ.qCoaction m) = AdjoinRoot.map (Λ.adams m) _ _ (by simp) from
    DFunLike.congr_fun this x
  ext <;> simp

/-- **The composite `s_m ∘ c_m`** is the endomorphism of `qW_m(A)` induced by `ψ_m`. -/
@[simp]
theorem qCoaction_qComparison (m : ℕ+) (x : QWittVector m A) :
    Λ.qCoaction m (Λ.qComparison m x) = QWittVector.map m (Λ.adams m) x := by
  induction x using Λ.qWittVector_induction_on with
  | q_pow_mul n d h a =>
    have hψ : ((m : ℕ) / d).toPNat (div_pos_of_mem_divisors h) * d = m :=
      PNat.eq (by simp [Nat.div_mul_cancel (mem_divisors.1 h).1])
    have hV := QWittVector.verschiebung_frobenius h
      (QWittVector.ofWitt m A (Λ.truncatedCoaction (divisors m) (Λ.adams d a)))
    rw [QWittVector.frobenius_ofWitt, divisorsFrobenius_truncatedCoaction, adams_adams, hψ,
      QWittVector.verschiebung_ofWitt] at hV
    simp only [map_mul, map_pow, qComparison_q, qCoaction_root, QWittVector.map_q,
      qComparison_ofWitt_divisorsVerschiebung_truncatedCoaction, map_qInteger, qCoaction_of, ← hV,
      QWittVector.map_ofWitt, ← divisorsVerschiebung_map, map_adams_truncatedCoaction]
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Compatibility with the Frobenius maps and with `Λ`-maps -/

/-- `F_{m/d}(s_m(x))` is the image under `s_d` of the class of `ψ_{m/d}(x)` in
`A[q] / (q ^ d - 1)`. -/
@[simp]
theorem frobenius_qCoaction (h : d ∈ divisors m) (x : AdjoinRoot (X ^ m - 1 : A[X])) :
    QWittVector.frobenius h (Λ.qCoaction m x) =
      Λ.qCoaction d (AdjoinRoot.map (Λ.adams ((m / d).toPNat (div_pos_of_mem_divisors h))) _ _
        (by simpa using dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1) x) := by
  suffices (QWittVector.frobenius h).comp (Λ.qCoaction m) = (Λ.qCoaction d).comp
      (AdjoinRoot.map (Λ.adams ((m / d).toPNat (div_pos_of_mem_divisors h))) _ _
        (by simpa using dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1)) from DFunLike.congr_fun this x
  ext <;> simp

section Naturality

variable {Λ} {Λ' : ArithmeticLambdaStructure B} (f : ArithmeticLambdaHom Λ Λ')

/-- The maps `s_m` commute with `Λ`-maps. -/
@[simp]
theorem _root_.TauCeti.ArithmeticLambdaHom.map_qCoaction (x : AdjoinRoot (X ^ m - 1 : A[X])) :
    QWittVector.map m (f : A →+* B) (Λ.qCoaction m x) =
      Λ'.qCoaction m (AdjoinRoot.map (f : A →+* B) _ _ (by simp) x) := by
  suffices (QWittVector.map m (f : A →+* B)).comp (Λ.qCoaction m) =
      (Λ'.qCoaction m).comp (AdjoinRoot.map (f : A →+* B) _ _ (by simp)) from
    DFunLike.congr_fun this x
  ext <;> simp

/-- The maps `c_m` commute with `Λ`-maps. -/
@[simp]
theorem _root_.TauCeti.ArithmeticLambdaHom.qComparison_map (m : ℕ+) (x : QWittVector m A) :
    Λ'.qComparison m (QWittVector.map m (f : A →+* B) x) =
      AdjoinRoot.map (f : A →+* B) _ _ (by simp) (Λ.qComparison m x) := by
  induction x using Λ.qWittVector_induction_on with
  | q_pow_mul n d h a =>
    rw [map_mul, map_pow, QWittVector.map_q, QWittVector.map_ofWitt, ← divisorsVerschiebung_map,
      f.map_truncatedCoaction]
    simp
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

end Naturality

/-- The maps `s_m` commute with the Adams operations. -/
@[simp]
theorem map_adams_qCoaction (n : ℕ+) (x : AdjoinRoot (X ^ m - 1 : A[X])) :
    QWittVector.map m (Λ.adams n) (Λ.qCoaction m x) =
      Λ.qCoaction m (AdjoinRoot.map (Λ.adams n) _ _ (by simp) x) := by
  simpa only [toRingHom_adamsHom] using (Λ.adamsHom n).map_qCoaction x

/-- The maps `c_m` commute with the Adams operations. -/
@[simp]
theorem qComparison_map_adams (m n : ℕ+) (x : QWittVector m A) :
    Λ.qComparison m (QWittVector.map m (Λ.adams n) x) =
      AdjoinRoot.map (Λ.adams n) _ _ (by simp) (Λ.qComparison m x) := by
  simpa only [toRingHom_adamsHom] using (Λ.adamsHom n).qComparison_map m x

/-! ### Algebras over a `Λ`-ring -/

section Algebra

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra A R] [Algebra B R']

variable (m R) in
/-- The ring homomorphism `s_m : A → qW_m(R)` for an algebra `R` over a `Λ`-ring `A`: the section
`A → W_m(A)` given by the coaction, followed by the map to `qW_m(R)`. -/
def qWittCoaction : A →+* QWittVector m R :=
  ((QWittVector.ofWitt m R).comp (BigWittVector.map (algebraMap A R))).comp
    (Λ.truncatedCoaction (divisors m))

theorem qWittCoaction_apply (a : A) :
    Λ.qWittCoaction m R a = QWittVector.ofWitt m R
      (BigWittVector.map (algebraMap A R) (Λ.truncatedCoaction (divisors m) a)) :=
  (rfl)

/-- `s_m : A → qW_m(R)` is the restriction to `A` of `s_m : A[q] / (q ^ m - 1) → qW_m(A)`, followed
by the map induced by `A → R`. -/
theorem map_algebraMap_qCoaction_of (a : A) :
    QWittVector.map m (algebraMap A R) (Λ.qCoaction m (of _ a)) = Λ.qWittCoaction m R a := by
  rw [qCoaction_of, QWittVector.map_ofWitt, qWittCoaction_apply]

/-- `F_{m/d}(s_m(a)) = s_d(ψ_{m/d}(a))`. -/
@[simp]
theorem frobenius_qWittCoaction (h : d ∈ divisors m) (a : A) :
    QWittVector.frobenius h (Λ.qWittCoaction m R a) =
      Λ.qWittCoaction d R (Λ.adams ((m / d).toPNat (div_pos_of_mem_divisors h)) a) := by
  simp [qWittCoaction_apply]

/-- The maps `s_m` are natural: they commute with a `Λ`-map `f : A → B` and a ring homomorphism
`g : R → R'` over it. -/
theorem _root_.TauCeti.ArithmeticLambdaHom.map_qWittCoaction {Λ : ArithmeticLambdaStructure A}
    {Λ' : ArithmeticLambdaStructure B} (f : ArithmeticLambdaHom Λ Λ') (g : R →+* R')
    (hg : ∀ a, g (algebraMap A R a) = algebraMap B R' (f a)) (a : A) :
    QWittVector.map m g (Λ.qWittCoaction m R a) = Λ'.qWittCoaction m R' (f a) := by
  have h : g.comp (algebraMap A R) = (algebraMap B R').comp (f : A →+* B) := RingHom.ext hg
  rw [qWittCoaction_apply, qWittCoaction_apply, QWittVector.map_ofWitt, BigWittVector.map_map,
    h, ← f.map_truncatedCoaction, BigWittVector.map_map]

/-- `s_1(a)` is the image of `a` under the isomorphism `qW_1(R) ≃ R`. -/
@[simp]
theorem oneEquiv_qWittCoaction (a : A) :
    QWittVector.oneEquiv R (Λ.qWittCoaction 1 R a) = algebraMap A R a := by
  simp [qWittCoaction_apply, coeff_one_truncatedCoaction _ (mem_divisors_self one_ne_zero)]

end Algebra

/-! ### The value at `q = 1` and the image of `c_m` -/

/-- At `q = 1`, the restriction of `c_m` to `W_m(A)` is the ghost component `w_m`. -/
theorem lift_one_qComparison_ofWitt (m : ℕ+) (x : BigWittVector (divisors m) A) :
    AdjoinRoot.lift (RingHom.id A) 1 (by simp) (Λ.qComparison m (QWittVector.ofWitt m A x)) =
      ghostMap x ⟨m, mem_divisors_self m.ne_zero⟩ := by
  induction x using Λ.bigWittVector_induction_on with
  | verschiebung d h a =>
    lift d to ℕ+ using pos_of_mem h
    obtain ⟨hdm, hm⟩ := mem_divisors.1 h
    have hd : (d : ℕ) ∈ divisors m / ((m : ℕ) / (d : ℕ)) :=
      (divisors_div_div h).ge (mem_divisors_self d.ne_zero)
    have hw : ghostPolynomial d (Λ.truncatedCoaction (divisors m / ((m : ℕ) / (d : ℕ))) a).coeff =
        Λ.adams d a :=
      (ghostMap_apply _ ⟨d, hd⟩).symm.trans
        ((Λ.ghostMap_truncatedCoaction ⟨d, hd⟩ a).trans (by rw [PNat.coe_toPNat]))
    rw [qComparison_ofWitt_divisorsVerschiebung_truncatedCoaction, divisorsVerschiebung_apply,
      restrict_truncatedCoaction, ghostMap_verschiebung, ite_eq_left (Nat.div_dvd_of_dvd hdm),
      Nat.div_div_self hdm hm, hw]
    simp
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply]

/-- **The image of `c_m`** is the additive subgroup of `A[q] / (q ^ m - 1)` generated by the
elements `q ^ n [m/d]_{q ^ d} ψ_d(a)` for `d ∣ m` and `a ∈ A`. -/
theorem range_qComparison (m : ℕ+) :
    (Λ.qComparison m).toAddMonoidHom.range =
      AddSubgroup.closure {y | ∃ (n : ℕ) (d : ℕ+) (a : A), (d : ℕ) ∣ m ∧
        root _ ^ n * (qInteger (root _ ^ (d : ℕ)) (m / d) * of _ (Λ.adams d a)) = y} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using Λ.qWittVector_induction_on with
    | q_pow_mul n d h a =>
      exact AddSubgroup.subset_closure ⟨n, d, a, (mem_divisors.1 h).1, by simp⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨n, d, a, h, rfl⟩
    have hd : (d : ℕ) ∈ divisors m := mem_divisors.2 ⟨h, m.ne_zero⟩
    exact ⟨QWittVector.q m A ^ n * QWittVector.ofWitt m A
      (divisorsVerschiebung hd (Λ.truncatedCoaction (divisors d) a)), by simp⟩

/-! ### Injective, surjective and bijective Adams operations -/

/-- If `ψ_m` is surjective, then so is `c_m`. -/
theorem qComparison_surjective {m : ℕ+} (h : Function.Surjective (Λ.adams m)) :
    Function.Surjective (Λ.qComparison m) := by
  refine Function.Surjective.of_comp (g := Λ.qCoaction m) ?_
  simpa only [Function.comp_def, qComparison_qCoaction] using AdjoinRoot.map_surjective h _

/-- If `ψ_m` is injective, then so is `s_m`. -/
theorem qCoaction_injective {m : ℕ+} (h : Function.Injective (Λ.adams m)) :
    Function.Injective (Λ.qCoaction m) := by
  refine Function.Injective.of_comp (f := Λ.qComparison m) ?_
  have hm : (X ^ (m : ℕ) - 1 : A[X]).Monic := by simpa using monic_X_pow_sub_C (1 : A) m.ne_zero
  simpa only [Function.comp_def, qComparison_qCoaction] using
    AdjoinRoot.map_injective h hm (by simp)

/-- If `ψ_m` is surjective, then so is `s_m`. -/
theorem qCoaction_surjective {m : ℕ+} (h : Function.Surjective (Λ.adams m)) :
    Function.Surjective (Λ.qCoaction m) := by
  refine Function.Surjective.of_comp (g := Λ.qComparison m) ?_
  simpa only [Function.comp_def, qCoaction_qComparison] using QWittVector.map_surjective _ h

section Bijective

variable {m : ℕ+} (h : Function.Bijective (Λ.adams m))
include h

/-- If `ψ_m` is bijective, then so is `c_m`. -/
theorem qComparison_bijective : Function.Bijective (Λ.qComparison m) := by
  let e := RingEquiv.ofBijective _ h
  refine ⟨Function.Injective.of_comp (f := Λ.qCoaction m) <|
    Function.LeftInverse.injective (g := QWittVector.map m (e.symm : A →+* A)) fun x ↦ ?_,
    Λ.qComparison_surjective h.2⟩
  have he : (e.symm : A →+* A).comp (Λ.adams m) = RingHom.id A := e.symm_comp
  rw [Function.comp_apply, qCoaction_qComparison, QWittVector.map_map, he, QWittVector.map_id,
    RingHom.id_apply]

/-- If `ψ_m` is bijective, then so is `s_m`. -/
theorem qCoaction_bijective : Function.Bijective (Λ.qCoaction m) :=
  ⟨Λ.qCoaction_injective h.1, Λ.qCoaction_surjective h.2⟩

/-- **q-Witt vectors of a `Λ`-ring with bijective `ψ_m`.** The map `c_m` as an isomorphism
`qW_m(A) ≃ A[q] / (q ^ m - 1)`. If `A` is a perfect `Λ`-ring, this applies to every `m`. -/
def qComparisonEquiv : QWittVector m A ≃+* AdjoinRoot (X ^ (m : ℕ) - 1 : A[X]) :=
  RingEquiv.ofBijective (Λ.qComparison m) (Λ.qComparison_bijective h)

@[simp]
theorem qComparisonEquiv_apply (x : QWittVector m A) : Λ.qComparisonEquiv h x = Λ.qComparison m x :=
  RingEquiv.ofBijective_apply _ _ _

/-- The inverse of `c_m` sends the image of `x` under `ψ_m` to `s_m(x)`. -/
@[simp]
theorem qComparisonEquiv_symm_map_adams (x : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) :
    (Λ.qComparisonEquiv h).symm (AdjoinRoot.map (Λ.adams m) _ _ (by simp) x) = Λ.qCoaction m x := by
  rw [RingEquiv.symm_apply_eq, qComparisonEquiv_apply, qComparison_qCoaction]

end Bijective

end TauCeti.ArithmeticLambdaStructure
