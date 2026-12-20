/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Basic
public import TauCeti.RingTheory.Nilpotent.Log
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Weil–Deligne parameters and representations with exponential inertia action

Let `W` be the Weil group of a nonarchimedean local field, with its arithmetic degree `deg`, and let
`q` be the cardinality of the residue field. Fix a map `τ : W → E` with
`τ (w * w') = τ w + q ^ deg w * τ w'`. Such a map extends the `ℓ`-adic tame character of inertia; it
depends on the choice of a Frobenius element `Φ`, on which it vanishes.

A Weil–Deligne parameter `(V, r, N)` gives the representation `ρ w = exp (τ w • N) * r w` of `W`.
It has **exponential monodromy** `N`: on an open subgroup, `ρ w = exp (τ w • N)`. This file proves
that each representation with exponential monodromy comes from a unique Weil–Deligne parameter. The
relation `ρ w * N = q ^ deg w • N * ρ w` is a consequence and not a hypothesis. A linear map
intertwines two representations exactly when it is a morphism of the parameters.

By Grothendieck's `ℓ`-adic monodromy theorem, each continuous `ℓ`-adic representation of `W` has
exponential monodromy. This file does not use or prove that theorem.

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

/-! ### Exponentials and intertwining maps -/

section Exp

private theorem comp_exp {f : V →ₗ[E] V'} {a : Module.End E V} {b : Module.End E V'}
    (ha : IsNilpotent a) (hb : IsNilpotent b) (h : f ∘ₗ a = b ∘ₗ f) :
    f ∘ₗ exp a = exp b ∘ₗ f := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  rw [exp_eq_sum (pow_eq_zero_of_le (le_max_left m n) hm),
    exp_eq_sum (pow_eq_zero_of_le (le_max_right m n) hn)]
  ext v
  have hp (i : ℕ) : f ((a ^ i) v) = (b ^ i) (f v) := 
    (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h.symm i) v).symm
  simp [map_rat_smul, hp]

private theorem comp_log {f : V →ₗ[E] V'} {a : Module.End E V} {b : Module.End E V'}
    (ha : IsNilpotent (a - 1)) (hb : IsNilpotent (b - 1)) (h : f ∘ₗ a = b ∘ₗ f) :
    f ∘ₗ log a = log b ∘ₗ f := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  rw [log_eq_sum (pow_eq_zero_of_le (le_max_left m n) hm),
    log_eq_sum (pow_eq_zero_of_le (le_max_right m n) hn)]
  ext v
  have h' : f ∘ₗ (a - 1) = (b - 1) ∘ₗ f := by
    rw [LinearMap.comp_sub, LinearMap.sub_comp, h]
    rfl
  have hp (i : ℕ) : f (((a - 1) ^ i) v) = ((b - 1) ^ i) (f v) :=
    (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h'.symm i) v).symm
  simp [map_rat_smul, hp]

end Exp

private theorem comp_smul_iff_comp_exp [CharZero E] {f : V →ₗ[E] V'} {N : Module.End E V} {N' :
Module.End E V'}
    (hN : IsNilpotent N) (hN' : IsNilpotent N') {a b : E} (ha : a ≠ 0) :
    f ∘ₗ exp (a • N) = exp ((a * b) • N') ∘ₗ f ↔ f ∘ₗ N = (b • N') ∘ₗ f := by
  constructor
  · intro h
    have h1 := comp_log (isNilpotent_exp_sub_one (hN.smul a))
      (isNilpotent_exp_sub_one (hN'.smul (a * b))) h
    rw [log_exp (hN.smul a), log_exp (hN'.smul (a * b)), LinearMap.comp_smul, mul_smul,
      LinearMap.smul_comp] at h1
    exact smul_right_injective _ ha h1
  · intro h
    refine comp_exp (hN.smul a) (hN'.smul (a * b)) ?_
    rw [LinearMap.comp_smul, h, mul_smul, LinearMap.smul_comp a]

private theorem exp_add_smul {N : Module.End E V} (hN : IsNilpotent N) (a b : E) :
    exp ((a + b) • N) = exp (a • N) * exp (b • N) := by
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl N).smul_left a).smul_right b) (hN.smul a) (hN.smul b)

/-! ### The representation of a parameter -/

variable {τ : W → E} (hτ : ∀ w w', τ (w * w') = τ w + (q : E) ^ (deg w).toAdd * τ w')

omit [TopologicalSpace W] in
include hτ in
private theorem map_one_eq_zero : τ 1 = 0 := by
  simpa using hτ 1 1

/-- The representation `w ↦ exp (τ w • N) * r w` of a Weil–Deligne parameter `(V, r, N)`. -/
noncomputable def expRep (D : WeilDeligneParameter E W V deg q) : Representation E W V where
  toFun w := exp (τ w • D.N) * D.r w
  map_one' := by simp [map_one_eq_zero hτ]
  map_mul' w w' := by
    have h : D.r w * exp (τ w' • D.N) = exp (((q : E) ^ (deg w).toAdd * τ w') • D.N) * D.r w := by
      refine comp_exp (D.isNilpotent_N.smul _) (D.isNilpotent_N.smul _) ?_
      rw [LinearMap.comp_smul, mul_comm, mul_smul, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg (τ w' • ·) ((D.r_mul_N w).trans rfl)
    rw [hτ, exp_add_smul D.isNilpotent_N, map_mul, mul_assoc, mul_assoc, ← mul_assoc _ (D.r w), ← h,
      mul_assoc]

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

variable [CharZero E] (hτ0 : ∀ U : OpenSubgroup W, ∃ w ∈ U, deg w = 1 ∧ τ w ≠ 0)

include hτ0 in
/-- The exponential monodromy is unique if `τ` is nonzero on each open subgroup. -/
theorem HasExpMonodromy.unique {ρ : Representation E W V} {N N' : Module.End E V}
    (h : HasExpMonodromy τ ρ N) (h' : HasExpMonodromy τ ρ N') : N = N' := by
  obtain ⟨hN, U, hU⟩ := h
  obtain ⟨hN', U', hU'⟩ := h'
  obtain ⟨w, hw, -, hw0⟩ := hτ0 (U ⊓ U')
  have h1 := congrArg log ((hU w hw.1).symm.trans (hU' w hw.2))
  rw [log_exp (hN.smul _), log_exp (hN'.smul _)] at h1
  exact smul_right_injective _ hw0 h1

variable [IsTopologicalGroup W]

include hτ hτ0 in
/-- **The conjugation relation** holds for each representation with exponential monodromy. -/
theorem HasExpMonodromy.mul_eq {ρ : Representation E W V} {N : Module.End E V}
    (h : HasExpMonodromy τ ρ N) (w : W) : ρ w * N = ((q : E) ^ (deg w).toAdd • N) * ρ w := by
  obtain ⟨hN, U, hU⟩ := h
  obtain ⟨x, hx, hdeg, hx0⟩ := hτ0 (U ⊓ U.comap (MulAut.conj w).toMonoidHom
    ((continuous_const_mul w).mul_const w⁻¹))
  have hx' : w * x * w⁻¹ ∈ U := hx.2
  have h1 : τ (w * x * w⁻¹) = τ x * (q : E) ^ (deg w).toAdd := by
    have h2 := hτ (w * x * w⁻¹) w
    rw [inv_mul_cancel_right, hτ w x] at h2
    simp only [map_mul, map_inv, hdeg, mul_one, mul_inv_cancel, toAdd_one, zpow_zero,
      one_mul] at h2
    linear_combination -h2
  refine (comp_smul_iff_comp_exp hN hN hx0).mp ?_
  rw [← h1, ← hU x hx.1, ← hU _ hx', ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- The Weil–Deligne parameter `w ↦ exp (-τ w • N) * ρ w` of a representation `ρ` with exponential
monodromy `N`. -/
noncomputable def ofExpMonodromy {ρ : Representation E W V} {N : Module.End E V}
    (h : HasExpMonodromy τ ρ N) : WeilDeligneParameter E W V deg q where
  r :=
    { toFun := fun w ↦ exp (-τ w • N) * ρ w
      map_one' := by simp [map_one_eq_zero hτ]
      map_mul' := fun w w' ↦ by
        have h1 : ρ w * exp (-τ w' • N) =
            exp ((-τ w' * (q : E) ^ (deg w).toAdd) • N) * ρ w :=
          comp_exp (h.1.smul _) (h.1.smul _) (by
            rw [LinearMap.comp_smul, mul_smul, LinearMap.smul_comp (-τ w')]
            exact congrArg (-τ w' • ·) (h.mul_eq hτ hτ0 w))
        rw [hτ, neg_add, exp_add_smul h.1, map_mul, mul_assoc, mul_assoc, ← mul_assoc (ρ w), h1,
          mul_assoc, neg_mul, mul_comm (τ w')] }
  isOpen_ker := by
    obtain ⟨hN, U, hU⟩ := h
    refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun w hw ↦ ?_) U.isOpen
    change exp (-τ w • N) * ρ w = 1
    rw [hU w hw, ← exp_add_smul hN, neg_add_cancel, zero_smul, exp_zero]
  N := N
  isNilpotent_N := h.1
  conj_N w := by
    have h1 : N * exp (-τ w • N) = exp (-τ w • N) * N :=
      comp_exp (f := N) (h.1.smul _) (h.1.smul _) (by rw [LinearMap.comp_smul, LinearMap.smul_comp])
    have h2 : ρ w * ρ w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h3 : -τ w⁻¹ * (q : E) ^ (deg w).toAdd = τ w := by
      have h4 := hτ w w⁻¹
      rw [mul_inv_cancel, map_one_eq_zero hτ] at h4
      linear_combination h4
    have h5 : ρ w * exp (-τ w⁻¹ • N) = exp (τ w • N) * ρ w := by
      rw [← h3]
      refine comp_exp (h.1.smul _) (h.1.smul _) ?_
      rw [LinearMap.comp_smul, mul_smul, LinearMap.smul_comp (-τ w⁻¹)]
      exact congrArg (-τ w⁻¹ • ·) (h.mul_eq hτ hτ0 w)
    change exp (-τ w • N) * ρ w * N * (exp (-τ w⁻¹ • N) * ρ w⁻¹) = _
    calc exp (-τ w • N) * ρ w * N * (exp (-τ w⁻¹ • N) * ρ w⁻¹)
        = (q : E) ^ (deg w).toAdd • (exp (-τ w • N) * N * (ρ w * exp (-τ w⁻¹ • N)) * ρ w⁻¹) := by
          rw [mul_assoc (exp _), h.mul_eq hτ hτ0 w]
          simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = (q : E) ^ (deg w).toAdd • (N * (exp (-τ w • N) * exp (τ w • N)) * (ρ w * ρ w⁻¹)) := by
          rw [h5, ← h1]
          simp only [mul_assoc]
      _ = (q : E) ^ (deg w).toAdd • N := by
          rw [← exp_add_smul h.1, neg_add_cancel, zero_smul, exp_zero, h2, mul_one, mul_one]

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
    have hN : hD.choose = D.N := hD.choose_spec.unique hτ0 (D.hasExpMonodromy_expRep hτ)
    refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) hN
    change exp (-τ w • hD.choose) * (exp (τ w • D.N) * D.r w) = D.r w
    rw [hN, ← mul_assoc, ← exp_add_smul D.isNilpotent_N, neg_add_cancel, zero_smul, exp_zero,
      one_mul]
  right_inv ρ := by
    refine Subtype.ext (MonoidHom.ext fun w ↦ ?_)
    change exp (τ w • ρ.property.choose) * (exp (-τ w • ρ.property.choose) * ρ.val w) = ρ.val w
    rw [← mul_assoc, ← exp_add_smul ρ.property.choose_spec.1, add_neg_cancel, zero_smul, exp_zero,
      one_mul]

@[simp]
theorem coe_expRepEquiv_apply (D : WeilDeligneParameter E W V deg q) :
    (expRepEquiv hτ hτ0 D : Representation E W V) = D.expRep hτ :=
  (rfl)

omit [IsTopologicalGroup W] in
include hτ0 in
/-- A linear map intertwines the representations of two parameters exactly when it is a morphism of
the parameters. -/
theorem intertwines_expRep_iff (D : WeilDeligneParameter E W V deg q)
    (D' : WeilDeligneParameter E W V' deg q) (f : V →ₗ[E] V') :
    (∀ w, f ∘ₗ D.expRep hτ w = D'.expRep hτ w ∘ₗ f) ↔
      (∀ w, f ∘ₗ D.r w = D'.r w ∘ₗ f) ∧ f ∘ₗ D.N = D'.N ∘ₗ f := by
  have key (hN : f ∘ₗ D.N = D'.N ∘ₗ f) (a : E) : f ∘ₗ exp (a • D.N) = exp (a • D'.N) ∘ₗ f :=
    comp_exp (D.isNilpotent_N.smul _) (D'.isNilpotent_N.smul _)
      (by rw [LinearMap.comp_smul, hN, LinearMap.smul_comp])
  constructor
  · intro h
    have hN : f ∘ₗ D.N = D'.N ∘ₗ f := by
      obtain ⟨w, hw, -, hw0⟩ := hτ0 (⟨D.r.ker, D.isOpen_ker⟩ ⊓ ⟨D'.r.ker, D'.isOpen_ker⟩)
      have h1 : D.r w = 1 := hw.1
      have h2 : D'.r w = 1 := hw.2
      have h3 := h w
      rw [expRep_apply, expRep_apply, h1, h2, mul_one, mul_one] at h3
      simpa using (comp_smul_iff_comp_exp (b := 1) D.isNilpotent_N D'.isNilpotent_N hw0).mp
        (by rwa [mul_one])
    refine ⟨fun w ↦ ?_, hN⟩
    have h1 : D.r w = exp (-τ w • D.N) ∘ₗ D.expRep hτ w := by
      rw [expRep_apply, ← Module.End.mul_eq_comp, ← mul_assoc, ← exp_add_smul D.isNilpotent_N,
        neg_add_cancel, zero_smul, exp_zero, one_mul]
    have h2 : D'.r w = exp (-τ w • D'.N) ∘ₗ D'.expRep hτ w := by
      rw [expRep_apply, ← Module.End.mul_eq_comp, ← mul_assoc, ← exp_add_smul D'.isNilpotent_N,
        neg_add_cancel, zero_smul, exp_zero, one_mul]
    rw [h1, h2, ← LinearMap.comp_assoc, key hN, LinearMap.comp_assoc, h w, LinearMap.comp_assoc]
  · rintro ⟨hr, hN⟩ w
    rw [expRep_apply, expRep_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, key hN, LinearMap.comp_assoc, hr, LinearMap.comp_assoc]

end TauCeti.WeilDeligneParameter
