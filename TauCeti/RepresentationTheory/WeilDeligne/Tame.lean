/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.QuasiUnipotent
import TauCeti.Algebra.Ring.Action.ConjAct

/-!
# Weil–Deligne data of the tame group

Let `A` be a ring that is an algebra over the rational numbers. The group with the generators `τ`
and `F` and the relation `F * τ * F⁻¹ = τ ^ q` is the discrete tame group. A homomorphism from it to
the units of `A` is a pair `(u, F)` with `F * u * F⁻¹ = u ^ q`. The pairs with `u` quasi-unipotent
correspond to triples `(u₀, F, N)`: a pair with the tame relation, where `u₀` has finite order, and
a nilpotent element `N` with `F * N * F⁻¹ = q • N` that commutes with `u₀`. These triples are the
Weil–Deligne parameters of the tame group with values in `A`, in terms of the generators.

**Convention for the Frobenius element.** The generator `F` is the arithmetic Frobenius element: it
raises the generator `τ` of the tame inertia group to the power `q`. If `σ` is a geometric Frobenius
element, so that `σ⁻¹ * τ * σ = τ ^ q`, and `φ` is a Weil–Deligne parameter, then `F` is the image
`φ(σ⁻¹)`. In terms of `σ`, the last condition has the form `φ(σ) * N * φ(σ)⁻¹ = q⁻¹ • N`.

## Main declarations

* `Units.conj_monodromy_of_conj_eq_pow`: the scaling of the monodromy operator.
* `Units.conj_finOrderPart_of_conj_eq_pow`: the tame relation for the part of finite order.
* `TauCeti.tamePairEquiv`: pairs with the tame relation and Weil–Deligne data.

The equivalence and its inverse commute with ring homomorphisms and simultaneous conjugation
by a unit.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4 and Proposition VIII.2.5.
-/

public section

namespace Units

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- **The tame relation scales the monodromy operator.** -/
theorem conj_monodromy_of_conj_eq_pow {u F : Aˣ} {q : ℕ} (h : F * u * F⁻¹ = u ^ q) :
    F * monodromy u * (F⁻¹ : Aˣ) = q • monodromy u := by
  rw [← monodromy_conj, h, monodromy_pow]

/-- The part of finite order satisfies the tame relation. -/
theorem conj_finOrderPart_of_conj_eq_pow {u F : Aˣ} {q : ℕ} (h : F * u * F⁻¹ = u ^ q) :
    F * finOrderPart u * F⁻¹ = finOrderPart u ^ q := by
  rw [← finOrderPart_conj, h, finOrderPart_pow]

end Units

open Units

namespace TauCeti

variable {A : Type*} [Ring A] [Algebra ℚ A] {q : ℕ}

/-- A quasi-unipotent inertia element and Frobenius satisfying the tame relation. -/
structure IsQuasiUnipotentTamePair (q : ℕ) (z : Aˣ × Aˣ) : Prop where
  conj_eq_pow : z.2 * z.1 * z.2⁻¹ = z.1 ^ q
  isQuasiUnipotent : IsQuasiUnipotent z.1

omit [Algebra ℚ A] in
theorem isQuasiUnipotentTamePair_iff (z : Aˣ × Aˣ) :
    IsQuasiUnipotentTamePair q z ↔ z.2 * z.1 * z.2⁻¹ = z.1 ^ q ∧ IsQuasiUnipotent z.1 :=
  ⟨fun h ↦ ⟨h.conj_eq_pow, h.isQuasiUnipotent⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Finite inertia, Frobenius and a compatible nilpotent operator. -/
structure IsTameWeilDeligneTriple (q : ℕ) (z : (Aˣ × Aˣ) × A) : Prop where
  conj_eq_pow : z.1.2 * z.1.1 * z.1.2⁻¹ = z.1.1 ^ q
  isOfFinOrder : IsOfFinOrder z.1.1
  isNilpotent : IsNilpotent z.2
  commute : Commute (z.1.1 : A) z.2
  conj_monodromy : z.1.2 * z.2 * (z.1.2⁻¹ : Aˣ) = q • z.2

omit [Algebra ℚ A] in
theorem isTameWeilDeligneTriple_iff (z : (Aˣ × Aˣ) × A) :
    IsTameWeilDeligneTriple q z ↔
      (z.1.2 * z.1.1 * z.1.2⁻¹ = z.1.1 ^ q ∧ IsOfFinOrder z.1.1) ∧
        IsNilpotent z.2 ∧ Commute (z.1.1 : A) z.2 ∧ z.1.2 * z.2 * (z.1.2⁻¹ : Aˣ) = q • z.2 :=
  ⟨fun h ↦ ⟨⟨h.conj_eq_pow, h.isOfFinOrder⟩, h.isNilpotent, h.commute, h.conj_monodromy⟩,
    fun h ↦ ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩⟩

section Map

variable {B : Type*} [Ring B]

omit [Algebra ℚ A] in
/-- A ring homomorphism sends quasi-unipotent tame pairs to quasi-unipotent tame pairs. -/
theorem IsQuasiUnipotentTamePair.map {z : Aˣ × Aˣ} (h : IsQuasiUnipotentTamePair q z)
    (f : A →+* B) :
    IsQuasiUnipotentTamePair q (Units.map (f : A →* B) z.1, Units.map (f : A →* B) z.2) := by
  refine ⟨?_, h.isQuasiUnipotent.map f⟩
  simpa only [map_mul, map_inv, map_pow] using
    congrArg (Units.map (f : A →* B)) h.conj_eq_pow

omit [Algebra ℚ A] in
/-- A ring homomorphism sends Weil–Deligne triples to Weil–Deligne triples. -/
theorem IsTameWeilDeligneTriple.map {z : (Aˣ × Aˣ) × A} (h : IsTameWeilDeligneTriple q z)
    (f : A →+* B) :
    IsTameWeilDeligneTriple q
      ((Units.map (f : A →* B) z.1.1, Units.map (f : A →* B) z.1.2), f z.2) := by
  refine ⟨?_, (Units.map (f : A →* B)).isOfFinOrder h.isOfFinOrder,
    h.isNilpotent.map f, ?_, ?_⟩
  · simpa only [map_mul, map_inv, map_pow] using
      congrArg (Units.map (f : A →* B)) h.conj_eq_pow
  · exact h.commute.map f
  · simpa only [map_mul, map_nsmul] using!
      congrArg f h.conj_monodromy

end Map

omit [Algebra ℚ A] in
/-- Simultaneous conjugation by a unit preserves and reflects quasi-unipotent tame pairs. -/
@[simp]
theorem isQuasiUnipotentTamePair_conj_iff (g : Aˣ) (z : Aˣ × Aˣ) :
    IsQuasiUnipotentTamePair q (g * z.1 * g⁻¹, g * z.2 * g⁻¹) ↔
      IsQuasiUnipotentTamePair q z := by
  constructor
  · intro h
    simpa [mul_assoc] using h.map (conjRingEquiv g⁻¹ : A →+* A)
  · intro h
    simpa using h.map (conjRingEquiv g : A →+* A)

omit [Algebra ℚ A] in
/-- Simultaneous conjugation by a unit preserves and reflects Weil–Deligne triples. -/
@[simp]
theorem isTameWeilDeligneTriple_conj_iff (g : Aˣ) (z : (Aˣ × Aˣ) × A) :
    IsTameWeilDeligneTriple q
      ((g * z.1.1 * g⁻¹, g * z.1.2 * g⁻¹), g * z.2 * (g⁻¹ : Aˣ)) ↔
      IsTameWeilDeligneTriple q z := by
  constructor
  · intro h
    simpa [mul_assoc] using h.map (conjRingEquiv g⁻¹ : A →+* A)
  · intro h
    simpa using h.map (conjRingEquiv g : A →+* A)

/-- **Weil–Deligne data of the tame group.** Pairs `(u, F)` of units with the tame relation
`F * u * F⁻¹ = u ^ q` and `u` quasi-unipotent correspond to triples `(u₀, F, N)`: a pair with the
tame relation such that `u₀` has finite order, and a nilpotent element `N` that commutes with `u₀`
and satisfies `F * N * F⁻¹ = q • N`. Here `F` is the image of the arithmetic Frobenius element
`σ⁻¹`; for the geometric Frobenius element `σ`, the last relation is
`φ(σ) * N * φ(σ)⁻¹ = q⁻¹ • N`. -/
noncomputable def tamePairEquiv (q : ℕ) :
    {z : Aˣ × Aˣ // IsQuasiUnipotentTamePair q z} ≃
      {z : (Aˣ × Aˣ) × A // IsTameWeilDeligneTriple q z} where
  toFun z := ⟨((finOrderPart z.val.1, z.val.2), monodromy z.val.1),
    conj_finOrderPart_of_conj_eq_pow z.property.conj_eq_pow,
    isOfFinOrder_finOrderPart z.property.isQuasiUnipotent,
    isNilpotent_monodromy _, commute_finOrderPart_monodromy _,
    conj_monodromy_of_conj_eq_pow z.property.conj_eq_pow⟩
  invFun z := ⟨(z.val.1.1 * nilpotentExpUnit z.property.isNilpotent, z.val.1.2),
    z.val.1.2.conj_mul_nilpotentExpUnit_of_conj_eq_pow
      z.property.isNilpotent z.property.commute z.property.conj_eq_pow z.property.conj_monodromy,
    isQuasiUnipotent_mul_nilpotentExpUnit
      z.property.isOfFinOrder z.property.isNilpotent z.property.commute⟩
  left_inv _z := Subtype.ext (Prod.ext (finOrderPart_mul_nilpotentExpUnit_monodromy _) rfl)
  right_inv z := Subtype.ext (Prod.ext
    (Prod.ext (finOrderPart_mul_nilpotentExpUnit
      z.property.isOfFinOrder z.property.isNilpotent z.property.commute) rfl)
    (monodromy_mul_nilpotentExpUnit
      z.property.isOfFinOrder z.property.isNilpotent z.property.commute))

/-- The Weil–Deligne data of a pair: the part of finite order, `F` and the monodromy operator. -/
@[simp]
theorem coe_tamePairEquiv_apply
    (z : {z : Aˣ × Aˣ // IsQuasiUnipotentTamePair q z}) :
    (tamePairEquiv q z : (Aˣ × Aˣ) × A) = ((finOrderPart z.val.1, z.val.2), monodromy z.val.1) :=
  (rfl)

/-- The pair of the Weil–Deligne data `(u₀, F, N)` is `(u₀ * exp N, F)`. -/
@[simp]
theorem coe_tamePairEquiv_symm_apply
    (z : {z : (Aˣ × Aˣ) × A // IsTameWeilDeligneTriple q z}) :
    ((tamePairEquiv q).symm z : Aˣ × Aˣ) =
      (z.val.1.1 * nilpotentExpUnit z.property.isNilpotent,
        z.val.1.2) :=
  (rfl)

section Naturality

variable {B : Type*} [Ring B] [Algebra ℚ B]

/-- The tame Weil–Deligne correspondence is natural under ring homomorphisms. -/
theorem tamePairEquiv_map (f : A →+* B)
    (z : {z : Aˣ × Aˣ // IsQuasiUnipotentTamePair q z}) :
    tamePairEquiv q ⟨(Units.map (f : A →* B) z.val.1, Units.map (f : A →* B) z.val.2),
      z.property.map f⟩ =
      ⟨((Units.map (f : A →* B) (tamePairEquiv q z).val.1.1,
        Units.map (f : A →* B) (tamePairEquiv q z).val.1.2),
        f (tamePairEquiv q z).val.2), (tamePairEquiv q z).property.map f⟩ := by
  apply Subtype.ext
  simp only [coe_tamePairEquiv_apply, finOrderPart_map z.property.isQuasiUnipotent,
    monodromy_map z.property.isQuasiUnipotent]

/-- The inverse tame Weil–Deligne correspondence is natural under ring homomorphisms. -/
theorem tamePairEquiv_symm_map (f : A →+* B)
    (z : {z : (Aˣ × Aˣ) × A // IsTameWeilDeligneTriple q z}) :
    (tamePairEquiv q).symm ⟨((Units.map (f : A →* B) z.val.1.1,
      Units.map (f : A →* B) z.val.1.2), f z.val.2), z.property.map f⟩ =
      ⟨(Units.map (f : A →* B) ((tamePairEquiv q).symm z).val.1,
        Units.map (f : A →* B) ((tamePairEquiv q).symm z).val.2),
        ((tamePairEquiv q).symm z).property.map f⟩ := by
  apply Subtype.ext
  simp only [coe_tamePairEquiv_symm_apply, map_mul, RingHom.map_nilpotentExpUnit]

end Naturality

/-- The tame Weil–Deligne correspondence is equivariant under simultaneous conjugation. -/
theorem tamePairEquiv_conj (g : Aˣ)
    (z : {z : Aˣ × Aˣ // IsQuasiUnipotentTamePair q z}) :
    tamePairEquiv q ⟨(g * z.val.1 * g⁻¹, g * z.val.2 * g⁻¹),
      (isQuasiUnipotentTamePair_conj_iff g z.val).mpr z.property⟩ =
      ⟨((g * (tamePairEquiv q z).val.1.1 * g⁻¹, g * (tamePairEquiv q z).val.1.2 * g⁻¹),
        g * (tamePairEquiv q z).val.2 * (g⁻¹ : Aˣ)),
        (isTameWeilDeligneTriple_conj_iff g (tamePairEquiv q z).val).mpr
          (tamePairEquiv q z).property⟩ := by
  simpa using tamePairEquiv_map (conjRingEquiv g : A →+* A) z

/-- The inverse tame Weil–Deligne correspondence is equivariant under simultaneous conjugation. -/
theorem tamePairEquiv_symm_conj (g : Aˣ)
    (z : {z : (Aˣ × Aˣ) × A // IsTameWeilDeligneTriple q z}) :
    (tamePairEquiv q).symm
      ⟨((g * z.val.1.1 * g⁻¹, g * z.val.1.2 * g⁻¹), g * z.val.2 * (g⁻¹ : Aˣ)),
        (isTameWeilDeligneTriple_conj_iff g z.val).mpr z.property⟩ =
      ⟨(g * ((tamePairEquiv q).symm z).val.1 * g⁻¹, g * ((tamePairEquiv q).symm z).val.2 * g⁻¹),
        (isQuasiUnipotentTamePair_conj_iff g ((tamePairEquiv q).symm z).val).mpr
          ((tamePairEquiv q).symm z).property⟩ := by
  simpa using tamePairEquiv_symm_map (conjRingEquiv g : A →+* A) z

end TauCeti
