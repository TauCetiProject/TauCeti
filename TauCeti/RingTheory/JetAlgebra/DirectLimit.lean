/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.RingTheory.JetAlgebra.Basic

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

open scoped Polynomial

namespace TauCeti

variable {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
  {n n' n'' : ℕ∞} {T : Type*} [CommRing T] [Algebra R T]

namespace HasseSchmidtAlgebra

/-- The pullback along truncation, including truncation from arcs to jets. -/
def truncation (h : n ≤ n') :
    HasseSchmidtAlgebra R A n →ₐ[R] HasseSchmidtAlgebra R A n' :=
  (homEquiv R A n _).symm ((universalDerivation R A n').restrict h)

/-- Coordinates above the source order are already zero in the source. -/
theorem truncation_jetCoord (h : n ≤ n') (a : A) (k : ℕ) :
    truncation h (jetCoord R n a k) = if (k : ℕ∞) ≤ n then jetCoord R n' a k else 0 := by
  simp [truncation, HasseSchmidtDerivation.restrict_apply]

@[simp]
theorem truncation_jetCoord_of_le (h : n ≤ n') (a : A) {k : ℕ} (hk : (k : ℕ∞) ≤ n) :
    truncation h (jetCoord R n a k) = jetCoord R n' a k := by
  rw [truncation_jetCoord, ite_eq_left hk]

/-- Precomposition with truncation restricts the corresponding Hasse–Schmidt derivation. -/
theorem homEquiv_comp_truncation (g : HasseSchmidtAlgebra R A n' →ₐ[R] T) (h : n ≤ n') :
    homEquiv R A n T (g.comp (truncation h)) = (homEquiv R A n' T g).restrict h := by
  ext k a
  simp [truncation_jetCoord, HasseSchmidtDerivation.restrict_apply, apply_ite g]

@[simp]
theorem truncation_self : truncation (R := R) (A := A) (n := n) le_rfl = AlgHom.id R _ := by
  simp [truncation, ← homEquiv_id]

@[simp]
theorem truncation_comp_truncation (h : n ≤ n') (h' : n' ≤ n'') :
    (truncation (R := R) (A := A) h').comp (truncation h) = truncation (h.trans h') := by
  apply (homEquiv R A n _).injective
  rw [homEquiv_comp_truncation]
  simp [truncation]

/-- Truncation commutes with the map induced by a morphism of algebras. -/
theorem map_comp_truncation {B : Type*} [CommSemiring B] [Algebra R B]
    (φ : A →ₐ[R] B) (h : n ≤ n') :
    (map φ).comp (truncation h) = (truncation h).comp (map φ) := by
  ext a k
  simp [truncation_jetCoord, apply_ite (map φ)]

end HasseSchmidtAlgebra

open HasseSchmidtAlgebra

namespace JetAlgebra

variable {m m' : ℕ}

/-- On points, truncation is reduction modulo the smaller power of the variable. -/
theorem homEquiv_comp_truncation_apply (g : JetAlgebra R A m' →ₐ[R] T) (h : m ≤ m') (a : A) :
    homEquiv R A m T (g.comp (truncation (Nat.cast_le.2 h))) a =
      AdjoinRoot.algHomOfDvd T (Polynomial.X ^ (m' + 1) : T[X]) (Polynomial.X ^ (m + 1))
        (pow_dvd_pow _ (Nat.succ_le_succ h)) (homEquiv R A m' T g a) := by
  have he (i : ℕ) (f : JetAlgebra R A i →ₐ[R] T) : homEquiv R A i T f a =
      HasseSchmidtDerivation.equivAlgHomAdjoinRoot
        (HasseSchmidtAlgebra.homEquiv R A i T f) a := by simp
  rw [he, he, homEquiv_comp_truncation,
    HasseSchmidtDerivation.equivAlgHomAdjoinRoot_restrict_apply _ h]

/-- On arc points, restriction to order `m` takes the power series jet modulo `u^(m+1)`. -/
theorem homEquiv_comp_truncation_top_apply (g : ArcAlgebra R A →ₐ[R] T) (m : ℕ) (a : A) :
    homEquiv R A m T (g.comp (truncation le_top)) a =
      PowerSeries.jet T (m + 1) (ArcAlgebra.homEquiv R A T g a) := by
  have he : ArcAlgebra.homEquiv R A T g = HasseSchmidtDerivation.equivAlgHomPowerSeries
      (HasseSchmidtAlgebra.homEquiv R A ⊤ T g) := by ext; simp
  rw [he, ← HasseSchmidtDerivation.equivAlgHomAdjoinRoot_restrict_top_apply,
    ← homEquiv_comp_truncation]
  simp

variable (R A)

/-- The finite-order transition maps indexed for `DirectLimit`. -/
abbrev transition (i j : ℕ) (h : i ≤ j) : JetAlgebra R A i →ₐ[R] JetAlgebra R A j :=
  truncation (Nat.cast_le.2 h)

instance : DirectedSystem (JetAlgebra R A) (transition R A · · ·) where
  map_self i x := by simp [transition]
  map_map k j i hij hjk x :=
    AlgHom.congr_fun (truncation_comp_truncation (Nat.cast_le.2 hij) (Nat.cast_le.2 hjk)) x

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
    AlgHom.congr_fun (truncation_comp_truncation (Nat.cast_le.2 h) le_top) x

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

@[simp]
theorem directLimitAlgEquiv_symm_jetCoord (a : A) (k : ℕ) :
    (directLimitAlgEquiv R A).symm (jetCoord R ⊤ a k) =
      of (JetAlgebra R A) (transition R A) k (jetCoord R k a k) :=
  toLimit_jetCoord R A a k

end ArcAlgebra

end TauCeti

end
