/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QFactorial
public import TauCeti.RingTheory.Prismatic.QDividedAlgebra

/-!
# Frobenius on the q-divided monomial algebra

An endomorphism of the coefficient semifield over a lift of Frobenius on the base,
together with an additive map on the exponents, acts on the ambient monoid algebra.
For a weight satisfying `w (σ i) / p = w i`, we show this action preserves the
q-divided algebra and compute its coefficients integrally. The intended exponents
are the nonnegative rationals with p-power denominators and `σ i = p * i`.

This proves equation (10) of Bhatt and Scholze, *Prisms and prismatic cohomology*,
§12.2 before completion. In the bottom block the coefficient is a q-factorial,
which can be a unit different from one.
-/

public noncomputable section

namespace TauCeti.Prismatic.QDividedAlgebra

open QCrys AddMonoidAlgebra

variable {A K ι : Type*} [CommSemiring A] [Semifield K] [Algebra A K] [AddMonoid ι]
  {q : A} {w : ι → ℕ} {p : ℕ} {φ : A →+* A} {f : K →+* K} {σ : ι →+ ι}
  (hf : ∀ a, f (algebraMap A K a) = algebraMap A K (φ a))

private abbrev ambientMap (f : K →+* K) (σ : ι →+ ι) :
    AddMonoidAlgebra K ι →+* AddMonoidAlgebra K ι :=
  (mapDomainRingHom K σ).comp (mapRingHom ι f)

include hf in
private theorem ambientMap_algebraMap (a : A) :
    ambientMap f σ (algebraMap A (AddMonoidAlgebra K ι) a) =
      algebraMap A (AddMonoidAlgebra K ι) (φ a) := by
  simp [ambientMap, AddMonoidAlgebra.coe_algebraMap, hf]

variable [FaithfulSMul A K] (hn : ∀ i, qFactorial q (w (σ i)) ≠ 0)

include hf hn in
private theorem ambientMap_monomial {i : ι} {a : A}
    (ha : qFactorial q (w (σ i)) = φ (qFactorial q (w i)) * a) :
    ambientMap f σ (monomial K q w i) = a • monomial K q w (σ i) := by
  have h : algebraMap A K (qFactorial q (w (σ i))) ≠ 0 :=
    (FaithfulSMul.algebraMap_eq_zero_iff A K).not.mpr (hn i)
  rw [ambientMap, RingHom.comp_apply, monomial, mapRingHom_single, map_inv₀, hf,
    mapDomainRingHom_apply, mapDomain_single, monomial, smul_single, Algebra.smul_def,
    single_right_inj]
  apply mul_right_cancel₀ h
  rw [mul_assoc, inv_mul_cancel₀ h, mul_one, ha, map_mul]
  rw [ha, map_mul] at h
  exact inv_mul_cancel_left₀ (left_ne_zero_of_mul h) _

variable (hq : φ q = q ^ p) (hu : ∀ k : ℕ, ¬p ∣ k → IsUnit (qInteger q k))
  (hw : ∀ i, w (σ i) / p = w i)

include hf hn hq hu hw in
private theorem ambientMap_mem {x : AddMonoidAlgebra K ι} (hx : x ∈ algebra K q w) :
    ambientMap f σ x ∈ algebra K q w := by
  induction hx using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    obtain ⟨u, he⟩ := exists_unit_qFactorial_eq_map_mul hq hu (w (σ i))
    rw [hw] at he
    rw [ambientMap_monomial hf hn he]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) _
  | algebraMap a =>
    rw [ambientMap_algebraMap hf]
    exact Subalgebra.algebraMap_mem _ _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- Restrict Frobenius on the monoid algebra to the integral q-divided algebra. -/
def frobenius : algebra K q w →+* algebra K q w :=
  ((ambientMap f σ).comp (algebra K q w).val.toRingHom).codRestrict (algebra K q w)
    fun x ↦ ambientMap_mem hf hn hq hu hw x.property

/-- Frobenius acts through the specified endomorphism on the base ring. -/
@[simp]
theorem frobenius_algebraMap (a : A) :
    frobenius hf hn hq hu hw (algebraMap A (algebra K q w) a) =
      algebraMap A (algebra K q w) (φ a) :=
  Subtype.ext (ambientMap_algebraMap hf a)

/-- An exact coefficient formula for any choice of the factorial ratio. -/
theorem frobenius_generator_of_eq {i : ι} {a : A}
    (ha : qFactorial q (w (σ i)) = φ (qFactorial q (w i)) * a) :
    frobenius hf hn hq hu hw (generator K q w i) = a • generator K q w (σ i) :=
  Subtype.ext (ambientMap_monomial hf hn ha)

/-- Frobenius takes a normalized monomial to the rescaled monomial with exponent
`σ i`. The scalar is a unit times the predicted power of the prism generator. -/
theorem frobenius_generator (i : ι) :
    ∃ u : Aˣ, frobenius hf hn hq hu hw (generator K q w i) =
      ((u : A) * qInteger q p ^ w i) • generator K q w (σ i) := by
  obtain ⟨u, he⟩ := exists_unit_qFactorial_eq_map_mul hq hu (w (σ i))
  rw [hw] at he
  exact ⟨u, frobenius_generator_of_eq hf hn hq hu hw he⟩

/-- In the bottom block the factorial of the new weight must be retained. -/
theorem frobenius_generator_of_weight_zero {i : ι} (hi : w i = 0) :
    frobenius hf hn hq hu hw (generator K q w i) =
      qFactorial q (w (σ i)) • generator K q w (σ i) :=
  frobenius_generator_of_eq hf hn hq hu hw (by simp [hi])

end TauCeti.Prismatic.QDividedAlgebra
