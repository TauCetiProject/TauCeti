/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.RingTheory.JetAlgebra.Truncation

/-!
# The arc algebra as a direct limit of jet algebras

The truncation of points from order `n'` to order `n ≤ n'` induces an algebra map in
the opposite direction, `TauCeti.HasseSchmidtAlgebra.truncation`. This includes the maps
from every finite order to the arc algebra. On points these are the power series jets.

`TauCeti.ArcAlgebra.directLimitAlgEquiv` identifies the direct limit along these maps
with the arc algebra. In particular one may compute with an arc coordinate of degree `k`
at any finite stage of order at least `k`, even when the transitions are not injective.

See P. Vojta, *Jets via Hasse–Schmidt derivations*, arXiv:math/0407113v3,
Remark 1.5 and (1.5.1).
-/

public section

noncomputable section

namespace TauCeti

variable {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A]

open HasseSchmidtAlgebra

namespace JetAlgebra

variable (R A)

/-- The finite-order transition maps indexed for `DirectLimit`. -/
abbrev transition (i j : ℕ) (h : i ≤ j) : JetAlgebra R A i →ₐ[R] JetAlgebra R A j :=
  truncation (Nat.cast_le.2 h)

instance : DirectedSystem (JetAlgebra R A) (transition R A · · ·) where
  map_self i x := by simp [transition]
  map_map k j i hij hjk x :=
    truncation_truncation (Nat.cast_le.2 hij) (Nat.cast_le.2 hjk) x

end JetAlgebra

namespace ArcAlgebra

open JetAlgebra (transition)
open DirectLimit.Algebra (of of_f lift lift_of)

/-- The class of a coordinate is independent of the stage once its degree is reached. -/
theorem of_jetCoord_eq {k m : ℕ} (h : k ≤ m) (a : A) :
    of (JetAlgebra R A) (transition R A) m (jetCoord R m a k) =
      of (JetAlgebra R A) (transition R A) k (jetCoord R k a k) := by
  rw [← of_f (G := JetAlgebra R A) (f := transition R A) h]
  simp [transition]

variable (R A)

/-- Read each component at its first possible stage in the direct limit. -/
private def limitDerivation :
    HasseSchmidtDerivation R A (DirectLimit (JetAlgebra R A) (transition R A)) ⊤ where
  toFun k := (of (JetAlgebra R A) (transition R A) k).toLinearMap.comp
    (universalDerivation R A k k)
  zeroth_map_one' := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, universalDerivation_apply,
      jetCoord_one, ite_true, map_one]
  leibniz' k _ a b := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, universalDerivation_apply,
      jetCoord_mul le_rfl, map_sum, map_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [of_jetCoord_eq (Finset.HasAntidiagonal.antidiagonal.fst_le hp),
      of_jetCoord_eq (Finset.HasAntidiagonal.antidiagonal.snd_le hp)]
  eq_zero_of_lt' k hk := (not_lt_of_ge le_top hk).elim

private def fromLimit :
    DirectLimit (JetAlgebra R A) (transition R A) →ₐ[R] ArcAlgebra R A :=
  lift _ _ _ (fun _ ↦ truncation le_top) fun _ _ h x ↦
    truncation_truncation (Nat.cast_le.2 h) le_top x

private theorem fromLimit_of (m : ℕ) (x : JetAlgebra R A m) :
    fromLimit R A (of (JetAlgebra R A) (transition R A) m x) = truncation le_top x :=
  lift_of _ _ _ m x

private def toLimit :
    ArcAlgebra R A →ₐ[R] DirectLimit (JetAlgebra R A) (transition R A) :=
  (HasseSchmidtAlgebra.homEquiv R A ⊤ _).symm (limitDerivation R A)

private theorem toLimit_jetCoord (a : A) (k : ℕ) :
    toLimit R A (jetCoord R ⊤ a k) =
      of (JetAlgebra R A) (transition R A) k (jetCoord R k a k) := by
  simp [toLimit, limitDerivation]

/-- The arc algebra is the directed colimit of the finite jet algebras
(Vojta, (1.5.1)). -/
def directLimitAlgEquiv :
    DirectLimit (JetAlgebra R A) (transition R A) ≃ₐ[R] ArcAlgebra R A :=
  AlgEquiv.ofAlgHom (fromLimit R A) (toLimit R A)
    (by
      apply HasseSchmidtAlgebra.hom_ext
      intro a k
      rw [AlgHom.comp_apply, toLimit_jetCoord, fromLimit_of,
        truncation_jetCoord_of_le _ _ le_rfl, AlgHom.id_apply])
    (by
      apply DirectLimit.Algebra.hom_ext
      intro m
      apply HasseSchmidtAlgebra.hom_ext
      intro a k
      rcases le_or_gt k m with h | h
      · rw [AlgHom.comp_apply, AlgHom.comp_apply, fromLimit_of,
          truncation_jetCoord_of_le _ _ (Nat.cast_le.2 h), toLimit_jetCoord,
          AlgHom.id_comp, of_jetCoord_eq h]
      · rw [jetCoord_eq_zero_of_lt (Nat.cast_lt.2 h), map_zero, map_zero])

variable {R A}

-- Simplify before the insertion reduces to a quotient class.
@[simp↓]
theorem directLimitAlgEquiv_of (m : ℕ) (x : JetAlgebra R A m) :
    directLimitAlgEquiv R A (of (JetAlgebra R A) (transition R A) m x) =
      truncation le_top x :=
  fromLimit_of R A m x

/-- Evaluate a representative after simplification has expanded the stage insertion. -/
@[simp]
theorem directLimitAlgEquiv_mk (m : ℕ) (x : JetAlgebra R A m) :
    directLimitAlgEquiv R A ⟦⟨m, x⟩⟧ = truncation le_top x := by
  rw [← DirectLimit.Algebra.of_apply (G := JetAlgebra R A) (f := transition R A)]
  exact directLimitAlgEquiv_of m x

/-- The inverse sends a jet pulled back to the arc algebra to its class at that stage. -/
@[simp↓]
theorem directLimitAlgEquiv_symm_truncation (m : ℕ) (x : JetAlgebra R A m) :
    (directLimitAlgEquiv R A).symm (truncation le_top x) =
      of (JetAlgebra R A) (transition R A) m x := by
  rw [← directLimitAlgEquiv_of, AlgEquiv.symm_apply_apply]

@[simp↓]
theorem directLimitAlgEquiv_symm_jetCoord (a : A) (k : ℕ) :
    (directLimitAlgEquiv R A).symm (jetCoord R ⊤ a k) =
      of (JetAlgebra R A) (transition R A) k (jetCoord R k a k) :=
  toLimit_jetCoord R A a k

end ArcAlgebra

end TauCeti

end
