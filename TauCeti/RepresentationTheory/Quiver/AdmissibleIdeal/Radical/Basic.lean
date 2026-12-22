/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
public import TauCeti.RepresentationTheory.Quiver.SemisimpleQuotient
import TauCeti.RingTheory.Jacobson.Basic

/-!
# The radical of a bound quiver algebra

For an admissible ideal `I` in the path algebra `kQ`, the Jacobson radical of `kQ ⧸ I`
contains the image of the arrow ideal, with equality when `k` has zero Jacobson radical.
Over a field the semisimple quotient is therefore the product `Q → k`, with one copy
of the field for each vertex. In particular every bound quiver algebra over a field
is basic. These identifications supply the vertex coordinates for the simple modules and
the radical filtration used in presentations of finite-dimensional algebras.

Unlike the corresponding assertion for `kQ` itself, the radical identification needs no
acyclicity: admissibility makes every image of an element of the arrow ideal nilpotent.
Only the vertex set must be finite; finiteness of the arrow types is not needed here.

The constructions use `TauCeti.PathAlgebra.trivialCoeff` and its kernel computation,
and `TauCeti.IsAdmissibleIdeal.isNilpotent_mk_of_mem_arrowIdeal`.
The mathematical reference is Assem–Simson–Skowroński,
*Elements of the Representation Theory of Associative Algebras I*, Chapter II, §2.
-/

public section

namespace TauCeti

open PathAlgebra

universe u v w

namespace IsAdmissibleIdeal

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

section CommRing

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- Admissibility puts the image of the arrow ideal in the Jacobson radical. -/
theorem map_arrowIdeal_le_jacobson (h : IsAdmissibleIdeal I) :
    (arrowIdeal k Q).map (Ideal.Quotient.mk I) ≤ Ring.jacobson (pathAlgebra k Q ⧸ I) := by
  intro x hx
  refine Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ?_
  obtain ⟨b, hb, he⟩ := Ideal.mem_image_of_mem_map_of_surjective
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (Ideal.mul_mem_left _ y hx)
  rw [← he]
  exact h.isNilpotent_mk_of_mem_arrowIdeal hb

/-- Over a coefficient ring with zero Jacobson radical, the radical of a bound quiver
algebra is the image of the arrow ideal. -/
theorem jacobson_eq_map_arrowIdeal (h : IsAdmissibleIdeal I) (hk : Ring.jacobson k = ⊥) :
    Ring.jacobson (pathAlgebra k Q ⧸ I) = (arrowIdeal k Q).map (Ideal.Quotient.mk I) := by
  refine le_antisymm ?_ h.map_arrowIdeal_le_jacobson
  rw [← ker_quotientTrivialCoeff h.le_arrowIdeal]
  intro x hx
  rw [RingHom.mem_ker]
  funext i
  let ev := (Pi.evalRingHom (fun _ : Q ↦ k) i).comp (quotientTrivialCoeff h.le_arrowIdeal).toRingHom
  let : RingHomSurjective ev := ⟨(Pi.evalRingHom (fun _ : Q ↦ k) i).surjective.comp
    (quotientTrivialCoeff_surjective h.le_arrowIdeal)⟩
  simpa [ev, hk] using Ring.le_comap_jacobson (f := ev) hx

/-- Over a base with zero Jacobson radical, a representative maps into the radical
precisely when its trivial coordinates vanish. -/
theorem mk_mem_jacobson_iff_of_jacobson_eq_bot (h : IsAdmissibleIdeal I)
    (hk : Ring.jacobson k = ⊥) (a : pathAlgebra k Q) :
    Ideal.Quotient.mk I a ∈ Ring.jacobson (pathAlgebra k Q ⧸ I) ↔ a ∈ arrowIdeal k Q := by
  rw [h.jacobson_eq_map_arrowIdeal hk, Ideal.mem_quotient_iff_mem h.le_arrowIdeal]

/-- Over a semisimple base, including a field, `simp` can test radical membership
without a separate proof that the base has zero Jacobson radical. -/
@[simp]
theorem mk_mem_jacobson_iff [IsSemisimpleRing k] (h : IsAdmissibleIdeal I)
    (a : pathAlgebra k Q) :
    Ideal.Quotient.mk I a ∈ Ring.jacobson (pathAlgebra k Q ⧸ I) ↔ a ∈ arrowIdeal k Q :=
  h.mk_mem_jacobson_iff_of_jacobson_eq_bot (IsSemisimpleRing.jacobson_eq_bot k) a

end CommRing

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- The radical square is the image of the square of the arrow ideal. -/
theorem jacobson_sq_eq_map_arrowIdeal_sq (h : IsAdmissibleIdeal I) :
    Ring.jacobson (pathAlgebra k Q ⧸ I) ^ 2 =
      (arrowIdeal k Q ^ 2).map (Ideal.Quotient.mk I) := by
  rw [h.jacobson_eq_map_arrowIdeal (IsSemisimpleRing.jacobson_eq_bot k)]
  -- Ideal powers over a noncommutative ring use the submodule power recursion.
  rw [show (2 : ℕ) = 1 + 1 by omega,
    Ideal.IsTwoSided.pow_succ (I := (arrowIdeal k Q).map (Ideal.Quotient.mk I)) 1,
    Submodule.pow_one, Ideal.IsTwoSided.pow_succ (I := arrowIdeal k Q) 1, Submodule.pow_one]
  refine le_antisymm ?_ ?_
  · intro x hx
    refine Submodule.mul_induction_on hx ?_ (fun _ _ => Submodule.add_mem _)
    intro a ha b hb
    obtain ⟨a, ha', rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective ha
    obtain ⟨b, hb', rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hb
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul ha' hb')
  · refine Ideal.map_le_iff_le_comap.2 ?_
    intro x hx
    refine Submodule.mul_induction_on hx ?_ (fun _ _ ha hb => ?_)
    · intro a ha b hb
      rw [Ideal.mem_comap, map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (Ideal.mem_map_of_mem _ hb)
    · simpa only [Ideal.mem_comap, map_add] using Submodule.add_mem _ ha hb

/-- A representative maps into the radical square precisely when it is supported on
paths of length at least two. -/
@[simp]
theorem mk_mem_jacobson_sq_iff (h : IsAdmissibleIdeal I) (x : pathAlgebra k Q) :
    Ideal.Quotient.mk I x ∈ Ring.jacobson (pathAlgebra k Q ⧸ I) ^ 2 ↔
      x ∈ arrowIdeal k Q ^ 2 := by
  rw [h.jacobson_sq_eq_map_arrowIdeal_sq,
    Ideal.mem_quotient_iff_mem h.le_arrowIdeal_sq]

/-- The semisimple quotient of a bound quiver algebra is one copy of the base field
for each vertex. -/
noncomputable def quotientJacobsonAlgEquiv (h : IsAdmissibleIdeal I) :
    ((pathAlgebra k Q ⧸ I) ⧸ Ring.jacobson (pathAlgebra k Q ⧸ I)) ≃ₐ[k] (Q → k) :=
  (Ideal.quotientEquivAlgOfEq k
    ((h.jacobson_eq_map_arrowIdeal (IsSemisimpleRing.jacobson_eq_bot k)).trans
      (ker_quotientTrivialCoeff h.le_arrowIdeal).symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (quotientTrivialCoeff_surjective h.le_arrowIdeal))

/-- The coordinates on the semisimple quotient are the descended trivial coefficients. -/
@[simp]
theorem quotientJacobsonAlgEquiv_mk (h : IsAdmissibleIdeal I) (x : pathAlgebra k Q ⧸ I) :
    h.quotientJacobsonAlgEquiv (Ideal.Quotient.mk _ x) =
      quotientTrivialCoeff h.le_arrowIdeal x := by
  simp [quotientJacobsonAlgEquiv]

/-- Every bound quiver algebra is basic: its semisimple quotient is a product of fields,
with no matrix blocks of size greater than one. -/
theorem isBasic (h : IsAdmissibleIdeal I) : IsBasic (pathAlgebra k Q ⧸ I) := by
  rw [isBasic_def]
  exact ⟨h.quotientJacobsonAlgEquiv.toRingEquiv.symm.isSemisimpleRing,
    isReduced_of_injective h.quotientJacobsonAlgEquiv h.quotientJacobsonAlgEquiv.injective⟩

/-- The semisimple quotient of a bound quiver algebra has dimension equal to the
number of vertices. -/
theorem finrank_quotient_jacobson (h : IsAdmissibleIdeal I) :
    Module.finrank k ((pathAlgebra k Q ⧸ I) ⧸ Ring.jacobson (pathAlgebra k Q ⧸ I)) =
      Nat.card Q := by
  let := Fintype.ofFinite Q
  rw [h.quotientJacobsonAlgEquiv.toLinearEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end IsAdmissibleIdeal

end TauCeti
