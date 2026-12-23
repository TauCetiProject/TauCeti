/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.GroupAction.CosetRepresentation
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RepresentationTheory.FunLeft

/-!
# Linear representations on right-coset spaces

For a subgroup `H` of a group `G` and a semiring `R`, `Subgroup.rightCosetRepresentation`
acts on `H.RightCosetSpace → R` by `(g • v) x = v (H.rightCosetPerm g x)`, where
`H.rightCosetPerm g x` is the right translate of `x` by `g`.

For nontrivial `R` its kernel is the normal core (`Subgroup.ker_rightCosetRepresentation`).
Central elements in `H` act as the identity
(`Subgroup.rightCosetRepresentation_eq_one_of_mem_center`). For a finite-index subgroup the
image is finite (`Subgroup.finite_range_rightCosetRepresentation`), so each operator has finite
order (`Subgroup.isOfFinOrder_rightCosetRepresentation`). Over a characteristic-zero field,
these operators are semisimple (`Subgroup.isSemisimple_rightCosetRepresentation`).
-/

public section

namespace Subgroup

variable {G R : Type*} [Group G] [Semiring R] (H : Subgroup G)

/-- The right-coset permutation representation, linearized over a semiring. -/
public noncomputable def rightCosetRepresentation : Representation R G (H.RightCosetSpace → R) :=
  ((Representation.trivial R Gᵐᵒᵖ R).funLeft H.RightCosetSpace).comp
    (MulEquiv.inv' G).toMonoidHom

/-- A group element acts by evaluating at the right-translated coset. -/
@[simp] theorem rightCosetRepresentation_apply (g : G)
    (v : Subgroup.RightCosetSpace H → R) (x : Subgroup.RightCosetSpace H) :
    H.rightCosetRepresentation (R := R) g v x = v (H.rightCosetPerm g x) := by
  simp [rightCosetRepresentation, H.op_smul_eq_rightCosetPerm]

/-- The linearized right-coset operator is the identity exactly when its underlying permutation
is the identity. -/
theorem rightCosetRepresentation_eq_one_iff [Nontrivial R] (g : G) :
    H.rightCosetRepresentation (R := R) g = 1 ↔ H.rightCosetPerm g = 1 := by
  constructor
  · intro h
    classical
    ext x
    by_contra hx
    have hx' : H.rightCosetPerm g x ≠ x := by simpa using hx
    let v : Subgroup.RightCosetSpace H → R := Pi.single (H.rightCosetPerm g x) 1
    have hv := congrArg
      (fun L : Module.End R (Subgroup.RightCosetSpace H → R) ↦ L v x) h
    simp only [H.rightCosetRepresentation_apply, one_apply_eq_self] at hv
    -- Evaluate the two coordinate functions after the operator equality has been specialized.
    change v (H.rightCosetPerm g x) = v x at hv
    rw [show v (H.rightCosetPerm g x) = 1 by simp [v],
      show v x = 0 by simp [v, hx']] at hv
    exact one_ne_zero hv
  · intro h
    ext v x
    simp [H.rightCosetRepresentation_apply, h]

/-- The kernel of the linearized right-coset representation is the normal core. -/
theorem ker_rightCosetRepresentation [Nontrivial R] :
    (H.rightCosetRepresentation (R := R)).ker = H.normalCore := by
  let e : G ⧸ H ≃ Subgroup.RightCosetSpace H :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  rw [← e.ker_permutationRepresentation_quotient]
  ext g
  simp only [MonoidHom.mem_ker]
  have htransport : H.rightCosetPerm g = (e.permutationRepresentation g)⁻¹ := by
    ext x
    have h := congrArg (fun p : Equiv.Perm (Subgroup.RightCosetSpace H) ↦ p x)
      (Equiv.permCongr_rightCosetPerm (H := H)
        (Equiv.refl (Subgroup.RightCosetSpace H)) g)
    simpa [e, Equiv.permCongr_apply] using h
  constructor
  · intro h
    have hr := (H.rightCosetRepresentation_eq_one_iff (R := R) g).mp h
    rw [htransport] at hr
    exact inv_eq_one.mp hr
  · intro h
    have hr : H.rightCosetPerm g = 1 := by rw [htransport, h, inv_one]
    exact (H.rightCosetRepresentation_eq_one_iff (R := R) g).mpr hr

/-- A finite-index subgroup gives a finite-index kernel, including for a trivial semiring. -/
instance finiteIndex_ker_rightCosetRepresentation [H.FiniteIndex] :
    (H.rightCosetRepresentation (R := R)).ker.FiniteIndex := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · let := hR
    have hker : (H.rightCosetRepresentation (R := R)).ker = ⊤ := by
      ext g
      simp [MonoidHom.mem_ker, Subsingleton.elim (H.rightCosetRepresentation (R := R) g) 1]
    rw [hker]
    infer_instance
  · let := hR
    rw [H.ker_rightCosetRepresentation (R := R)]
    infer_instance

/-- A finite right-coset space gives a finite image of the linearized representation. -/
theorem finite_range_rightCosetRepresentation [H.FiniteIndex] :
    (Set.range (H.rightCosetRepresentation (R := R))).Finite :=
  MonoidHom.finite_range_of_le_ker (H := (H.rightCosetRepresentation (R := R)).ker) _ le_rfl

/-- Every right-coset operator has finite order when the subgroup has finite index. -/
theorem isOfFinOrder_rightCosetRepresentation [H.FiniteIndex] (g : G) :
    IsOfFinOrder (H.rightCosetRepresentation (R := R) g) :=
  (H.rightCosetRepresentation (R := R)).isOfFinOrder_of_finite_range
    H.finite_range_rightCosetRepresentation g

/-- A central subgroup element acts trivially in the right-coset representation. -/
theorem rightCosetRepresentation_eq_one_of_mem_center {z : G}
    (hz : z ∈ Subgroup.center G) (hzH : z ∈ H) :
    H.rightCosetRepresentation (R := R) z = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · apply MonoidHom.mem_ker.mp
    rw [H.ker_rightCosetRepresentation]
    exact H.center_inf_le_normalCore ⟨hz, hzH⟩

end Subgroup

namespace Subgroup

variable {G K : Type*} [Group G] [Field K] (H : Subgroup G)

/-- Over a characteristic-zero field, every operator of the right-coset representation of a
finite-index subgroup is semisimple. -/
theorem isSemisimple_rightCosetRepresentation [CharZero K] [H.FiniteIndex] (g : G) :
    Module.End.IsSemisimple (H.rightCosetRepresentation (R := K) g) :=
  Module.End.isSemisimple_of_pow_eq_one
    (Nat.cast_ne_zero.mpr (H.isOfFinOrder_rightCosetRepresentation (R := K) g).orderOf_pos.ne')
    (pow_orderOf_eq_one _)

end Subgroup
