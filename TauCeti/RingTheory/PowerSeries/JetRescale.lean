/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Rescaling finite jets

`PowerSeries.jetRescale N a` is substitution of `a X` on `R[X]/(X ^ N)`.
It commutes with the jet projection (`jetRescale_jet`), truncation
(`algHomOfDvd_jetRescale`), coefficient maps (`map_jetRescale`) and extension
of scalars (`jetRescale_tensorXPowAlgEquiv`).
-/

public section
open scoped Polynomial

namespace PowerSeries
variable {R : Type*} [CommRing R]
section RescaleJet

open scoped TensorProduct
variable {S : Type*} [CommRing S] {M N : ℕ}

/-- Rescaling the variable by `a` on power series modulo `X ^ N`. -/
noncomputable def jetRescale (N : ℕ) (a : R) :
    AdjoinRoot (Polynomial.X ^ N : R[X]) →ₐ[R] AdjoinRoot (Polynomial.X ^ N : R[X]) :=
  jetSubstAlgHom N (a • X) (by simp)

/-- Rescale before or after passage to the jet quotient. -/
@[simp]
theorem jetRescale_jet (a : R) (f : R⟦X⟧) :
    jetRescale N a (jet R N f) = jet R N (rescale a f) := by
  rw [jetRescale, jetSubstAlgHom_jet, ← rescale_eq_subst]

@[simp]
theorem jetRescale_root (a : R) :
    jetRescale N a (AdjoinRoot.root _) = AdjoinRoot.of _ a * AdjoinRoot.root _ := by
  rw [jetRescale, jetSubstAlgHom_root, Algebra.smul_def, algebraMap_eq, map_mul, jet_C, jet_X]

@[simp]
theorem jetRescale_of (a r : R) :
    jetRescale N a (AdjoinRoot.of _ r) = AdjoinRoot.of _ r := by
  rw [← jet_C, jetRescale_jet, rescale_C]

@[simp]
theorem jetRescale_mk (a : R) (p : R[X]) :
    jetRescale N a (AdjoinRoot.mk _ p) =
      AdjoinRoot.mk _ (p.comp (Polynomial.C a * Polynomial.X)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.add_comp, map_add]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, jetRescale_root, jetRescale_of]

/-- Scaling by one fixes each jet. -/
@[simp]
theorem jetRescale_one_apply (x : AdjoinRoot (Polynomial.X ^ N : R[X])) : jetRescale N 1 x = x := by
  simp only [jetRescale, one_smul, jetSubstAlgHom_X, AlgHom.id_apply]

/-- Successive rescalings multiply their parameters. -/
theorem jetRescale_mul_apply (a b : R) (x : AdjoinRoot (Polynomial.X ^ N : R[X])) :
    jetRescale N (a * b) x = jetRescale N b (jetRescale N a x) := by
  simp only [jetRescale, ← AlgHom.comp_apply, jetSubstAlgHom_comp, subst_smul
    (HasSubst.smul_X' b), subst_X (HasSubst.smul_X' b), smul_smul]

/-- Rescaling commutes with every transition in the jet tower. -/
theorem algHomOfDvd_jetRescale (h : N ≤ M) (a : R)
    (x : AdjoinRoot (Polynomial.X ^ M : R[X])) :
    AdjoinRoot.algHomOfDvd R (Polynomial.X ^ M : R[X]) (Polynomial.X ^ N)
      (pow_dvd_pow Polynomial.X h) (jetRescale M a x) = jetRescale N a
      (AdjoinRoot.algHomOfDvd R _ _ (pow_dvd_pow Polynomial.X h) x) := by
  obtain ⟨f, rfl⟩ := jet_surjective x
  rw [jetRescale_jet, algHomOfDvd_jet h, algHomOfDvd_jet h, jetRescale_jet]

/-- Rescaling is natural in the coefficient ring. -/
theorem map_jetRescale (φ : R →+* S) (a : R) (x : AdjoinRoot (Polynomial.X ^ N : R[X])) :
    AdjoinRoot.map φ (Polynomial.X ^ N : R[X]) (Polynomial.X ^ N : S[X]) (by simp)
      (jetRescale N a x) = jetRescale N (φ a)
      (AdjoinRoot.map φ _ _ (by simp) x) := by
  obtain ⟨f, rfl⟩ := jet_surjective x
  rw [jetRescale_jet, map_jet, map_jet, jetRescale_jet, rescale_map]

/-- For any commutative `R`-algebra `S`, base change on jets sends `jet f ⊗ s` to the jet of
the coefficientwise image of `f` multiplied by `C s`. -/
theorem tensorXPowAlgEquiv_jet_tmul [Algebra R S] (f : R⟦X⟧) (s : S) :
    AdjoinRoot.tensorXPowAlgEquiv R S N (jet R N f ⊗ₜ[R] s) =
      jet S N (C s * map (algebraMap R S) f) := by
  rw [jet_apply, AdjoinRoot.tensorXPowAlgEquiv_mk_tmul, map_mul, map_mul, jet_C,
    jet_apply, trunc_map, AdjoinRoot.mk_C]

/-- The scalar extension isomorphism intertwines the rescalings on pure tensors. -/
private theorem jetRescale_tensorXPowAlgEquiv_tmul [Algebra R S] (a : R)
    (x : AdjoinRoot (Polynomial.X ^ N : R[X])) (s : S) :
    jetRescale N (algebraMap R S a) (AdjoinRoot.tensorXPowAlgEquiv R S N (x ⊗ₜ[R] s)) =
      AdjoinRoot.tensorXPowAlgEquiv R S N (jetRescale N a x ⊗ₜ[R] s) := by
  obtain ⟨f, rfl⟩ := jet_surjective x
  rw [jetRescale_jet, tensorXPowAlgEquiv_jet_tmul, tensorXPowAlgEquiv_jet_tmul, jetRescale_jet,
    map_mul, rescale_C, rescale_map]

/-- Scalar extension on finite jets commutes with the rescaling operator. -/
theorem jetRescale_tensorXPowAlgEquiv [Algebra R S] (a : R)
    (x : AdjoinRoot (Polynomial.X ^ N : R[X]) ⊗[R] S) :
    jetRescale N (algebraMap R S a) (AdjoinRoot.tensorXPowAlgEquiv R S N x) =
      AdjoinRoot.tensorXPowAlgEquiv R S N
        (Algebra.TensorProduct.map (jetRescale N a) (AlgHom.id R S) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => exact jetRescale_tensorXPowAlgEquiv_tmul a x y
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end RescaleJet

end PowerSeries
