/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.Reconstruction
import TauCeti.RingTheory.PolynomialLaw.Determinant.Amitsur
import TauCeti.LinearAlgebra.BilinearMap.BaseChange
import TauCeti.LinearAlgebra.BilinearMap.Diagonal
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Two-dimensional determinants on groups

`TauCeti.Determinant.tracePairEquiv` identifies a group determinant of dimension two with
its trace and determinant character on the group, subject to the rank-two trace identity.
This works over arbitrary commutative rings, including rings of characteristic two.

The inverse constructs a quadratic law with diagonal entries δ(g) and mixed coefficients
δ(g) T(g⁻¹h). A choice of ordering puts the mixed coefficients above the diagonal of a
bilinear form. Only its diagonal as a function on the group algebra matters. The trace identity
gives precisely the four-term relation needed for multiplicativity after scalar extension.
The construction uses `LinearMap.BilinMap.rTensor_baseChange_apply` for naturality and
`TauCeti.Determinant.eq_of_charpoly_eq` to recover equality of laws from group elements.

## References

* G. Chenevier, [*The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*](https://arxiv.org/abs/0809.0415),
  Example 1.8 and Lemma 1.9.
-/

public section

noncomputable section

open TensorProduct MonoidAlgebra

namespace TauCeti.Determinant

universe u

variable {A : Type u} [CommRing A] {G : Type*} [Group G]

/-- The trace and determinant character of a two-dimensional group determinant, with
Chenevier's trace identity. -/
@[ext]
structure TracePair (A G : Type*) [CommRing A] [Group G] where
  /-- The trace function. -/
  trace : G → A
  /-- The determinant character. -/
  det : G →* Aˣ
  trace_one : trace 1 = 2
  trace_mul_comm (g h : G) : trace (g * h) = trace (h * g)
  trace_mul_trace (g h : G) :
    trace g * trace h = trace (g * h) + (det g : A) * trace (g⁻¹ * h)

attribute [simp] TracePair.trace_one

/-- The rank-two trace identity for a unit and an arbitrary algebra element. -/
theorem trace_mul_trace_of_dim_two {R : Type*} [Semiring R] [Algebra A R]
    (D : Determinant A R 2) (g : Rˣ) (h : R) :
    D.trace g * D.trace h = D.trace (↑g * h) + D g * D.trace (↑g⁻¹ * h) := by
  have hadd (x y : R) : D (x + y) = D x + D y + (D.trace x * D.trace y - D.trace (x * y)) := by
    simpa only [one_smul, one_pow, one_mul, D.charCoeff_dim] using
      D.charCoeff_two_smul_add_smul 1 1 x y
  have he : D (↑g + h) = D g * D (1 + ↑g⁻¹ * h) := by
    rw [← D.map_mul, mul_add, mul_one, Units.mul_inv_cancel_left]
  rw [hadd, hadd, D.map_one, D.trace_one, one_mul] at he
  have hm : D g * D (↑g⁻¹ * h) = D h := by rw [← D.map_mul, Units.mul_inv_cancel_left]
  push_cast at he
  linear_combination he + hm

namespace TracePair

variable (p : TracePair A G)

private def mixed (g h : G) : A := (p.det g : A) * p.trace (g⁻¹ * h)

private theorem mixed_comm (g h : G) : p.mixed g h = p.mixed h g := by
  unfold mixed
  have hg := p.trace_mul_trace g h
  rw [p.trace_mul_comm, mul_comm] at hg
  exact add_left_cancel (hg.symm.trans (p.trace_mul_trace h g))

private theorem mixed_mul_left (g k l : G) :
    p.mixed (g * k) (g * l) = (p.det g : A) * p.mixed k l := by
  simp [mixed, mul_assoc]

private theorem mixed_mul_right (g h k : G) :
    p.mixed (g * k) (h * k) = p.mixed g h * (p.det k : A) := by
  simp only [mixed, _root_.map_mul, Units.val_mul, mul_inv_rev, mul_assoc]
  rw [p.trace_mul_comm k⁻¹, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  ring

private theorem mixed_mul_mixed (g h k l : G) :
    p.mixed (g * k) (h * l) + p.mixed (g * l) (h * k) = p.mixed g h * p.mixed k l := by
  have ht := p.trace_mul_trace (l * k⁻¹) (g⁻¹ * h)
  rw [p.trace_mul_comm l, mul_inv_rev, inv_inv, _root_.map_mul, map_inv, Units.val_mul] at ht
  simp only [mixed, _root_.map_mul, Units.val_mul, mul_inv_rev, mul_assoc]
  rw [p.trace_mul_comm k⁻¹, p.trace_mul_comm l⁻¹]
  rw [p.trace_mul_comm _ (g⁻¹ * h), p.trace_mul_comm _ (g⁻¹ * h)] at ht
  simp only [← mul_assoc] at ht ⊢
  have hc := (p.det k).val_inv
  linear_combination - (p.det g : A) * (p.det k : A) * ht -
    (p.det g : A) * (p.det l : A) * p.trace (g⁻¹ * h * k * l⁻¹) * hc

private theorem mul_of_mixed {S R : Type*} [CommSemiring S] [Algebra A S]
    [Semiring R] [Algebra S R] (e : G →* R) (he : Submodule.span S (Set.range e) = ⊤)
    (B : R →ₗ[S] R →ₗ[S] S)
    (hd : ∀ g, B (e g) (e g) = algebraMap A S (p.det g : A))
    (hs : ∀ g h, B (e g) (e h) + B (e h) (e g) = algebraMap A S (p.mixed g h))
    (x y : R) : B (x * y) (x * y) = B x x * B y y := by
  let L := LinearMap.mul S R
  let U := L.flip
  -- First compare the diagonal terms in the second argument of the product.
  have hr (k : G) : B (x * e k) (x * e k) = B x x * B (e k) (e k) := by
    rw [mul_comm (B x x)]
    refine LinearMap.apply_self_eq_of_span_range_eq_top
      (B.compl₁₂ (U (e k)) (U (e k))) (B (e k) (e k) • B) he ?_ ?_ x
    · intro g
      simp only [U, L, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
        LinearMap.smul_apply, smul_eq_mul, ← _root_.map_mul e, hd]
      simp [mul_comm]
    · intro g h
      simp only [U, L, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
        LinearMap.smul_apply, smul_eq_mul, ← mul_add, ← _root_.map_mul e, hs, hd,
        mixed_mul_right, _root_.map_mul (algebraMap A S), mul_comm]
  -- The mixed terms require the trace identity for four group elements.
  have hp (k l : G) : B (x * e k) (x * e l) + B (x * e l) (x * e k) =
      B x x * (B (e k) (e l) + B (e l) (e k)) := by
    rw [mul_comm (B x x)]
    refine LinearMap.apply_self_eq_of_span_range_eq_top
      (B.compl₁₂ (U (e k)) (U (e l)) + B.compl₁₂ (U (e l)) (U (e k)))
      ((B (e k) (e l) + B (e l) (e k)) • B) he ?_ ?_ x
    · intro g
      simp only [U, L, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        LinearMap.mul_apply', LinearMap.smul_apply, smul_eq_mul, ← _root_.map_mul e, hs, hd,
        mixed_mul_left, _root_.map_mul (algebraMap A S), mul_comm]
    · intro g h
      simp only [U, L, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        LinearMap.mul_apply', LinearMap.smul_apply, smul_eq_mul, ← _root_.map_mul e, ← mul_add]
      rw [add_comm (B (e (h * k)) _), add_add_add_comm]
      simp only [hs, ← _root_.map_add, mixed_mul_mixed, _root_.map_mul (algebraMap A S),
        mul_comm]
  refine LinearMap.apply_self_eq_of_span_range_eq_top (B.compl₁₂ (L x) (L x))
    (B x x • B) he hr ?_ y
  intro k l
  simpa only [L, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.smul_apply,
    smul_eq_mul, mul_add] using hp k l

private def entry [LinearOrder G] (g h : G) : A :=
  if g = h then (p.det g : A) else if g < h then p.mixed g h else 0

private theorem entry_add [LinearOrder G] (g h : G) :
    p.entry g h + p.entry h g = p.mixed g h := by
  rcases lt_trichotomy g h with hlt | rfl | hgt
  · simp [entry, hlt.ne, hlt.ne', hlt, hlt.not_gt]
  · simp [entry, mixed, mul_two]
  · simp [entry, hgt.ne, hgt.ne', hgt, hgt.not_gt, p.mixed_comm h g]

private def form [LinearOrder G] : MonoidAlgebra A G →ₗ[A] MonoidAlgebra A G →ₗ[A] A :=
  (basis G A).constr A fun g ↦ (basis G A).constr A (p.entry g)

private theorem form_of [LinearOrder G] (g h : G) :
    p.form (of A G g) (of A G h) = p.entry g h := by
  have hb (i : G) : of A G i = basis G A i := by simp [of]
  rw [hb, hb, form, Module.Basis.constr_basis, Module.Basis.constr_basis]

private theorem form_mul [LinearOrder G] {S : Type*} [CommSemiring S] [Algebra A S]
    (x y : S ⊗[A] MonoidAlgebra A G) :
    LinearMap.BilinMap.baseChange S p.form (x * y) (x * y) =
      LinearMap.BilinMap.baseChange S p.form x x * LinearMap.BilinMap.baseChange S p.form y y := by
  let e := (Algebra.TensorProduct.includeRight (R := A) (A := S)
    (B := MonoidAlgebra A G)).toMonoidHom.comp (of A G)
  have he (g : G) : e g = 1 ⊗ₜ[A] of A G g := by simp [e]
  have hspan : Submodule.span S (Set.range e) = ⊤ := by
    have h : ⇑e = ⇑((basis G A).baseChange S) := by
      funext g
      simp [he, Module.Basis.baseChange_apply, of]
    rw [h, Module.Basis.span_eq]
  let r := Algebra.TensorProduct.rid A S S
  let B := (LinearMap.BilinMap.baseChange S p.form).compr₂ r.toLinearMap
  have hb (g h : G) : B (e g) (e h) = algebraMap A S (p.entry g h) := by
    rw [← p.form_of]
    simp [B, r, he, Algebra.smul_def]
  apply r.injective
  rw [_root_.map_mul r]
  refine p.mul_of_mixed e hspan B ?_ ?_ x y
  · intro g
    simp [hb, entry]
  · intro g h
    rw [hb, hb, ← _root_.map_add, entry_add]

private def determinant [LinearOrder G] : Determinant A (MonoidAlgebra A G) 2 where
  toLaw := {
    toFun' S _ _ x := LinearMap.BilinMap.baseChange S p.form x x
    isCompat' φ := funext fun x ↦ LinearMap.BilinMap.rTensor_baseChange_apply _ φ x x }
  isHomogeneousOfDegree := by
    rw [PolynomialLaw.isHomogeneousOfDegree_iff]
    intro S _ _ s x
    simp only [_root_.map_smul, LinearMap.smul_apply, sq, mul_smul]
  isMultiplicative := {
    toFun'_one := by
      intro S _ _
      have h : p.form 1 1 = 1 := by
        simpa only [_root_.map_one, entry, ite_true, Units.val_one] using p.form_of 1 1
      simp only [Algebra.TensorProduct.one_def, LinearMap.BilinMap.baseChange_tmul, h, one_mul]
    toFun'_mul := p.form_mul }

private theorem determinant_apply [LinearOrder G] (x : MonoidAlgebra A G) :
    p.determinant x = p.form x x := by
  rw [apply_eq_lid_toFun, ← PolynomialLaw.toFun'_eq_toFun]
  simp only [determinant, LinearMap.BilinMap.baseChange_tmul, one_mul, lid_tmul, one_smul]

private theorem determinant_trace [LinearOrder G] (g : G) :
    p.determinant.trace (of A G g) = p.trace g := by
  have h := p.determinant.charCoeff_two_smul_add_smul 1 1 1 (of A G g)
  simp only [one_smul, one_pow, one_mul, charCoeff_dim, Determinant.trace_one, determinant_apply,
    _root_.map_add, LinearMap.add_apply] at h
  have ht := p.entry_add 1 g
  rw [← p.form_of, ← p.form_of, _root_.map_one] at ht
  simp only [mixed, _root_.map_one, Units.val_one, one_mul, inv_one] at ht
  push_cast at h
  linear_combination ht - h

end TracePair

variable (D : Determinant A (MonoidAlgebra A G) 2)

/-- Restrict the trace and determinant to group elements. -/
private def toTracePair : TracePair A G where
  trace g := D.trace (of A G g)
  det := (D.toMonoidHom.comp (of A G)).toHomUnits
  trace_one := by rw [_root_.map_one, D.trace_one, Nat.cast_ofNat]
  trace_mul_comm g h := by simp only [_root_.map_mul, D.trace_mul_comm (of A G g)]
  trace_mul_trace g h := by
    simpa only [← map_inv (of A G).toHomUnits, MonoidHom.coe_toHomUnits,
      MonoidHom.comp_apply, coe_toMonoidHom, _root_.map_mul] using
      D.trace_mul_trace_of_dim_two ((of A G).toHomUnits g) (of A G h)

private theorem toTracePair_trace (g : G) : D.toTracePair.trace g = D.trace (of A G g) :=
  (rfl)

private theorem coe_toTracePair_det (g : G) : (D.toTracePair.det g : A) = D (of A G g) := by
  simp only [toTracePair, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, coe_toMonoidHom]

/-- The trace and determinant character on group elements determine the whole quadratic law. -/
private theorem injective_toTracePair :
    Function.Injective (toTracePair (A := A) (G := G)) := by
  intro D E h
  apply D.eq_of_charpoly_eq E
  intro g
  rw [charpoly_eq_iff_charCoeff_eq]
  intro i
  by_cases hi : 2 < i
  · rw [D.charCoeff_eq_zero hi, E.charCoeff_eq_zero hi]
  interval_cases i
  · rw [D.charCoeff_zero, E.charCoeff_zero]
  · rw [← trace_apply, ← trace_apply, ← toTracePair_trace, ← toTracePair_trace, h]
  · rw [D.charCoeff_dim, E.charCoeff_dim, ← coe_toTracePair_det, ← coe_toTracePair_det, h]

/-- **Chenevier's classification in dimension two.** Over any commutative ring, group
determinants of dimension two correspond to trace functions and determinant characters
satisfying the rank-two trace identity. -/
def tracePairEquiv : Determinant A (MonoidAlgebra A G) 2 ≃ TracePair A G := by
  letI : LinearOrder G := IsWellOrder.linearOrder WellOrderingRel
  have hr (p : TracePair A G) : p.determinant.toTracePair = p := by
    apply TracePair.ext
    · funext g
      rw [toTracePair_trace, TracePair.determinant_trace]
    · apply MonoidHom.ext
      intro g
      apply Units.ext
      rw [coe_toTracePair_det, TracePair.determinant_apply, TracePair.form_of]
      simp [TracePair.entry]
  exact ⟨toTracePair, fun p ↦ p.determinant,
    fun D ↦ injective_toTracePair (hr D.toTracePair), hr⟩

@[simp]
theorem tracePairEquiv_trace (g : G) :
    (tracePairEquiv D).trace g = D.trace (of A G g) :=
  D.toTracePair_trace g

@[simp]
theorem coe_tracePairEquiv_det (g : G) :
    ((tracePairEquiv D).det g : A) = D (of A G g) :=
  D.coe_toTracePair_det g

@[simp]
theorem trace_tracePairEquiv_symm (p : TracePair A G) (g : G) :
    (tracePairEquiv.symm p).trace (single g 1) = p.trace g := by
  rw [← MonoidAlgebra.of_apply, ← tracePairEquiv_trace, Equiv.apply_symm_apply]

@[simp]
theorem tracePairEquiv_symm_apply (p : TracePair A G) (g : G) :
    tracePairEquiv.symm p (single g 1) = (p.det g : A) := by
  rw [← MonoidAlgebra.of_apply, ← coe_tracePairEquiv_det, Equiv.apply_symm_apply]

end TauCeti.Determinant
