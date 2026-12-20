/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Basic
import TauCeti.LinearAlgebra.End.Log
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RingTheory.Nilpotent.Exp.Basic
public import TauCeti.RingTheory.Nilpotent.Log
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Weil–Deligne parameters and representations with exponential inertia action

Let `W` be the Weil group of a nonarchimedean local field, with its arithmetic degree `deg`, and let
`q` be the cardinality of the residue field. Fix a map `τ : W → E` with
`τ (w * w') = τ w + q ^ deg w * τ w'`. The intended example is the extension of the `ℓ`-adic tame
character of inertia that vanishes on a chosen Frobenius element `Φ`.

A Weil–Deligne parameter `(V, r, N)` gives the representation `ρ w = exp (τ w • N) * r w` of `W`.
It has **exponential monodromy** `N`: on an open subgroup, `ρ w = exp (τ w • N)`. Assume that each
open subgroup of `W` contains an element `w` of degree zero with `τ w ≠ 0`. Then this file proves
that each representation with exponential monodromy comes from a unique Weil–Deligne parameter. The
relation `ρ w * N = q ^ deg w • N * ρ w` is a consequence and not a hypothesis. A linear map
intertwines two representations exactly when it is a morphism of the parameters; for this it is
enough that `τ` is nonzero on each open subgroup.

Let `ℓ` be different from the residue characteristic, and let `τ` be the tame example above. By
Grothendieck's `ℓ`-adic monodromy theorem, each finite-dimensional continuous `ℓ`-adic
representation of `W` has exponential monodromy. This file does not use or prove that theorem.

## Main definitions

* `TauCeti.WeilDeligneParameter.HasExpMonodromy`: exponential monodromy on an open subgroup.
* `TauCeti.WeilDeligneParameter.expRep`: the representation `w ↦ exp (τ w • N) * r w`.
* `TauCeti.WeilDeligneParameter.ofExpMonodromy`: the parameter of a representation.
* `TauCeti.WeilDeligneParameter.expRepEquiv`: the resulting bijection.

## Main results

* `TauCeti.WeilDeligneParameter.HasExpMonodromy.unique`: uniqueness of the monodromy.
* `TauCeti.WeilDeligneParameter.HasExpMonodromy.mul_eq`: the conjugation relation.
* `TauCeti.WeilDeligneParameter.intertwines_expRep_iff`: comparison of morphisms.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §§8.4.2–8.4.3, p. 569.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.5](https://arxiv.org/abs/2102.13459)
-/

public section

namespace TauCeti.WeilDeligneParameter

open IsNilpotent

variable {E W V V' : Type*} [Field E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] [Module ℚ V] [AddCommGroup V'] [Module E V'] [Module ℚ V']
  {deg : W →* Multiplicative ℤ} {q : ℕ}

/-! ### The representation of a parameter -/

variable {τ : W → E} (hτ : ∀ w w', τ (w * w') = τ w + (q : E) ^ (deg w).toAdd * τ w')

omit [TopologicalSpace W] in
include hτ in
private theorem map_one_eq_zero : τ 1 = 0 := by
  simpa using hτ 1 1

/-- The twist `w ↦ exp (σ w • N) * ρ w` of a representation `ρ` by a cocycle `σ`, if `ρ` scales the
nilpotent operator `N` by `q ^ deg w`. -/
private noncomputable def expTwist {ρ : Representation E W V} {N : Module.End E V}
    (hN : IsNilpotent N) (h : ∀ w, ρ w * N = ((q : E) ^ (deg w).toAdd • N) * ρ w) {σ : W → E}
    (hσ : ∀ w w', σ (w * w') = σ w + (q : E) ^ (deg w).toAdd * σ w') : Representation E W V where
  toFun w := exp (σ w • N) * ρ w
  map_one' := by simp [map_one_eq_zero hσ]
  map_mul' w w' := by
    have hadd (a b : E) : exp ((a + b) • N) = exp (a • N) * exp (b • N) := by
      simpa only [Units.val_mul, coe_expSMulHom, toAdd_mul, toAdd_ofAdd] using
        congrArg Units.val ((expSMulHom E hN).map_mul (.ofAdd a) (.ofAdd b))
    have hcomm : exp (((q : E) ^ (deg w).toAdd * σ w') • N) * ρ w = ρ w * exp (σ w' • N) := by
      refine Module.End.commute_exp_left_of_commute (hN.smul _) (hN.smul _) (Eq.symm ?_)
      rw [LinearMap.comp_smul, mul_comm, mul_smul, LinearMap.smul_comp (σ w')]
      exact congrArg (σ w' • ·) (h w)
    calc exp (σ (w * w') • N) * ρ (w * w')
        = exp (σ w • N) * (exp (((q : E) ^ (deg w).toAdd * σ w') • N) * ρ w) * ρ w' := by
          simp only [hσ, hadd, map_mul, mul_assoc]
      _ = exp (σ w • N) * ρ w * (exp (σ w' • N) * ρ w') := by simp only [hcomm, mul_assoc]

/-- The representation `w ↦ exp (τ w • N) * r w` of a Weil–Deligne parameter `(V, r, N)`. -/
noncomputable def expRep (D : WeilDeligneParameter E W V deg q) : Representation E W V :=
  expTwist D.isNilpotent_N (fun w ↦ (D.r_mul_N w).trans (smul_mul_assoc _ _ _).symm) hτ

@[simp]
theorem expRep_apply (D : WeilDeligneParameter E W V deg q) (w : W) :
    D.expRep hτ w = exp (τ w • D.N) * D.r w :=
  (rfl)

/-- A representation `ρ` has **exponential monodromy** `N` if `N` is nilpotent and
`ρ w = exp (τ w • N)` on an open subgroup. -/
def HasExpMonodromy (τ : W → E) (ρ : Representation E W V) (N : Module.End E V) : Prop :=
  IsNilpotent N ∧ ∃ U : OpenSubgroup W, ∀ w ∈ U, ρ w = exp (τ w • N)

theorem hasExpMonodromy_iff {ρ : Representation E W V} {N : Module.End E V} :
    HasExpMonodromy τ ρ N ↔
      IsNilpotent N ∧ ∃ U : OpenSubgroup W, ∀ w ∈ U, ρ w = exp (τ w • N) :=
  Iff.rfl

/-- The representation of a parameter `(V, r, N)` has exponential monodromy `N`. -/
theorem hasExpMonodromy_expRep (D : WeilDeligneParameter E W V deg q) :
    HasExpMonodromy τ (D.expRep hτ) D.N :=
  ⟨D.isNilpotent_N, ⟨D.r.ker, D.isOpen_ker⟩, fun w hw ↦ by
    have hw : D.r w = 1 := hw
    rw [expRep_apply, hw, mul_one]⟩

/-! ### The parameter of a representation -/

variable [CharZero E]

/-- The exponential monodromy is unique if each open subgroup contains an element `w` with
`τ w ≠ 0`. -/
theorem HasExpMonodromy.unique {ρ : Representation E W V} {N N' : Module.End E V}
    (h : HasExpMonodromy τ ρ N) (h' : HasExpMonodromy τ ρ N')
    (hτ1 : ∀ U : OpenSubgroup W, ∃ w ∈ U, τ w ≠ 0) : N = N' := by
  obtain ⟨hN, U, hU⟩ := h
  obtain ⟨hN', U', hU'⟩ := h'
  obtain ⟨w, hw, hw0⟩ := hτ1 (U ⊓ U')
  have h1 := congrArg log ((hU w hw.1).symm.trans (hU' w hw.2))
  rw [log_exp (hN.smul _), log_exp (hN'.smul _)] at h1
  exact smul_right_injective _ hw0 h1

variable (hτ0 : ∀ U : OpenSubgroup W, ∃ w ∈ U, deg w = 1 ∧ τ w ≠ 0) [SeparatelyContinuousMul W]

include hτ hτ0 in
/-- **The conjugation relation** holds for each representation with exponential monodromy. -/
theorem HasExpMonodromy.mul_eq {ρ : Representation E W V} {N : Module.End E V}
    (h : HasExpMonodromy τ ρ N) (w : W) : ρ w * N = ((q : E) ^ (deg w).toAdd • N) * ρ w := by
  obtain ⟨hN, U, hU⟩ := h
  obtain ⟨x, hx, hdeg, hx0⟩ := hτ0 (U ⊓ U.comap (MulAut.conj w).toMonoidHom
    ((continuous_mul_const w⁻¹).comp (continuous_const_mul w)))
  have hx' : w * x * w⁻¹ ∈ U := hx.2
  have h1 : τ (w * x * w⁻¹) = τ x * (q : E) ^ (deg w).toAdd := by
    have h2 := hτ (w * x * w⁻¹) w
    rw [inv_mul_cancel_right, hτ w x] at h2
    simp only [map_mul, map_inv, hdeg, mul_one, mul_inv_cancel, toAdd_one, zpow_zero,
      one_mul] at h2
    linear_combination -h2
  refine (Module.End.comp_exp_smul_eq_exp_smul_comp_iff hN hN hx0.isUnit).mp ?_
  rw [← h1, ← hU x hx.1, ← hU _ hx', ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- The Weil–Deligne parameter `w ↦ exp (-τ w • N) * ρ w` of a representation `ρ` with exponential
monodromy `N`. -/
noncomputable def ofExpMonodromy {ρ : Representation E W V} {N : Module.End E V}
    (h : HasExpMonodromy τ ρ N) : WeilDeligneParameter E W V deg q :=
  let r : Representation E W V := expTwist (σ := fun w ↦ -τ w) h.1 (h.mul_eq hτ hτ0) fun w w' ↦ by
    rw [hτ, neg_add, mul_neg]
  { r := r
    isOpen_ker := by
      obtain ⟨hN, U, hU⟩ := h
      refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun w hw ↦ ?_) U.isOpen
      -- Membership in the kernel of `r` is the equation `r w = 1`.
      have hr : exp (-τ w • N) * ρ w = 1 := by
        rw [hU w hw, neg_smul, exp_neg_mul_exp_self (hN.smul _)]
      exact hr
    N := N
    isNilpotent_N := h.1
    conj_N := fun w ↦ by
      have h1 : N * exp (-τ w • N) = exp (-τ w • N) * N :=
        (Module.End.commute_exp_left_of_commute (g := N) (h.1.smul _) (h.1.smul _)
          (by rw [LinearMap.comp_smul, LinearMap.smul_comp])).symm
      have h2 : exp (-τ w • N) * ρ w * N =
          (q : E) ^ (deg w).toAdd • (N * (exp (-τ w • N) * ρ w)) := by
        rw [mul_assoc, h.mul_eq hτ hτ0 w, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc,
          h1]
      exact Representation.mul_mul_inv_eq_smul_of_mul_eq_smul_mul (ρ := r) h2 }

@[simp]
theorem ofExpMonodromy_r_apply {ρ : Representation E W V} {N : Module.End E V}
    (h : HasExpMonodromy τ ρ N) (w : W) :
    (ofExpMonodromy hτ hτ0 h).r w = exp (-τ w • N) * ρ w :=
  (rfl)

@[simp]
theorem ofExpMonodromy_N {ρ : Representation E W V} {N : Module.End E V}
    (h : HasExpMonodromy τ ρ N) : (ofExpMonodromy hτ hτ0 h).N = N :=
  (rfl)

/-- **Weil–Deligne parameters are the representations with exponential monodromy**, by
`(V, r, N) ↦ (w ↦ exp (τ w • N) * r w)`. -/
noncomputable def expRepEquiv : WeilDeligneParameter E W V deg q ≃
    {ρ : Representation E W V // ∃ N, HasExpMonodromy τ ρ N} where
  toFun D := ⟨D.expRep hτ, D.N, D.hasExpMonodromy_expRep hτ⟩
  invFun ρ := ofExpMonodromy hτ hτ0 ρ.property.choose_spec
  left_inv D := by
    have hD : ∃ N, HasExpMonodromy τ (D.expRep hτ) N := ⟨D.N, D.hasExpMonodromy_expRep hτ⟩
    have hN : hD.choose = D.N := hD.choose_spec.unique (D.hasExpMonodromy_expRep hτ)
      fun U ↦ (hτ0 U).imp fun _ hw ↦ ⟨hw.1, hw.2.2⟩
    refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_)
      ((ofExpMonodromy_N hτ hτ0 _).trans hN)
    rw [ofExpMonodromy_r_apply, hN, expRep_apply, ← mul_assoc, neg_smul,
      exp_neg_mul_exp_self (D.isNilpotent_N.smul _), one_mul]
  right_inv ρ := by
    refine Subtype.ext (MonoidHom.ext fun w ↦ ?_)
    rw [expRep_apply, ofExpMonodromy_N, ofExpMonodromy_r_apply, ← mul_assoc, neg_smul,
      exp_mul_exp_neg_self (ρ.property.choose_spec.1.smul _), one_mul]

@[simp]
theorem coe_expRepEquiv_apply (D : WeilDeligneParameter E W V deg q) :
    (expRepEquiv hτ hτ0 D : Representation E W V) = D.expRep hτ :=
  (rfl)

/-- The inverse of `expRepEquiv` is `ofExpMonodromy`, for a chosen exponential monodromy. By
`HasExpMonodromy.unique`, it does not depend on the choice. -/
@[simp]
theorem expRepEquiv_symm_apply (ρ : {ρ : Representation E W V // ∃ N, HasExpMonodromy τ ρ N}) :
    (expRepEquiv hτ hτ0).symm ρ = ofExpMonodromy hτ hτ0 ρ.property.choose_spec :=
  (rfl)

omit [SeparatelyContinuousMul W] in
/-- If each open subgroup contains an element `w` with `τ w ≠ 0`, then a linear map intertwines the
representations of two parameters exactly when it is a morphism of the parameters. -/
theorem intertwines_expRep_iff (D : WeilDeligneParameter E W V deg q)
    (D' : WeilDeligneParameter E W V' deg q) (f : V →ₗ[E] V')
    (hτ1 : ∀ U : OpenSubgroup W, ∃ w ∈ U, τ w ≠ 0) :
    (∀ w, f ∘ₗ D.expRep hτ w = D'.expRep hτ w ∘ₗ f) ↔
      (∀ w, f ∘ₗ D.r w = D'.r w ∘ₗ f) ∧ f ∘ₗ D.N = D'.N ∘ₗ f := by
  have key (hN : f ∘ₗ D.N = D'.N ∘ₗ f) (a : E) : f ∘ₗ exp (a • D.N) = exp (a • D'.N) ∘ₗ f :=
    (Module.End.commute_exp_left_of_commute (D.isNilpotent_N.smul _) (D'.isNilpotent_N.smul _)
      (by rw [LinearMap.comp_smul, hN, LinearMap.smul_comp])).symm
  constructor
  · intro h
    have hN : f ∘ₗ D.N = D'.N ∘ₗ f := by
      obtain ⟨w, hw, hw0⟩ := hτ1 (⟨D.r.ker, D.isOpen_ker⟩ ⊓ ⟨D'.r.ker, D'.isOpen_ker⟩)
      have h1 : D.r w = 1 := hw.1
      have h2 : D'.r w = 1 := hw.2
      have h3 := h w
      rw [expRep_apply, expRep_apply, h1, h2, mul_one, mul_one] at h3
      simpa using (Module.End.comp_exp_smul_eq_exp_smul_comp_iff (b := 1) D.isNilpotent_N
        D'.isNilpotent_N hw0.isUnit).mp (by rwa [mul_one])
    refine ⟨fun w ↦ ?_, hN⟩
    have h1 : D.r w = exp (-τ w • D.N) ∘ₗ D.expRep hτ w := by
      rw [expRep_apply, ← Module.End.mul_eq_comp, ← mul_assoc, neg_smul,
        exp_neg_mul_exp_self (D.isNilpotent_N.smul _), one_mul]
    have h2 : D'.r w = exp (-τ w • D'.N) ∘ₗ D'.expRep hτ w := by
      rw [expRep_apply, ← Module.End.mul_eq_comp, ← mul_assoc, neg_smul,
        exp_neg_mul_exp_self (D'.isNilpotent_N.smul _), one_mul]
    rw [h1, h2, ← LinearMap.comp_assoc, key hN, LinearMap.comp_assoc, h w, LinearMap.comp_assoc]
  · rintro ⟨hr, hN⟩ w
    rw [expRep_apply, expRep_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, key hN, LinearMap.comp_assoc, hr, LinearMap.comp_assoc]

end TauCeti.WeilDeligneParameter
