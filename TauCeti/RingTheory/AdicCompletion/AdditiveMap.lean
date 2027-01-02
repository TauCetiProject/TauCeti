/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.AdditiveExtension
public import TauCeti.RingTheory.AdicCompletion.BoundedPowerTorsion
public import TauCeti.RingTheory.AdicCompletion.Map

/-!
# Completing additive maps at a natural number

Completion at `p` is functorial for additive maps even if the coefficient rings differ.
This allows operations such as the de Rham differential on the completed exterior powers
to be formed without a linearity assumption over the algebra of functions.
-/

public noncomputable section

open Pointwise Submodule TauCeti

namespace AdicCompletion

variable {R S M N : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  (p : ℕ)

private theorem mem_pow_natCast (x : M) (n : ℕ) :
    x ∈ (Ideal.span {(p : R)} ^ n • ⊤ : Submodule R M) ↔ ∃ y, p ^ n • y = x := by
  rw [Ideal.span_singleton_pow, ideal_span_singleton_smul]
  simp only [mem_smul_pointwise_iff_exists, mem_top, true_and, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul]

variable (R S)

/-- Additive extension into a classically complete target. -/
theorem exists_liftAdditive [IsAdicComplete (Ideal.span {(p : S)}) N] (f : M →+ N) :
    ∃ g : AdicCompletion (Ideal.span {(p : R)}) M →+ N,
      ∀ x, g (of (Ideal.span {(p : R)}) M x) = f x := by
  let β := (of (Ideal.span {(p : R)}) M).restrictScalars ℤ
  let u : M →ₗ[ℤ] N := { toFun := f, map_add' := map_add f, map_smul' := map_zsmul f }
  let := (IsAdicComplete.span_natCast_iff (R := ℤ) (S := S) (M := N) p).mpr inferInstance
  have hd : Function.Surjective (mkQ (Ideal.span {(p : ℤ)} • ⊤) ∘ₗ β) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨m, y, hy⟩ := exists_eq_of_add_pow_smul x 1
    refine ⟨m, Eq.symm ((Submodule.Quotient.eq _).mpr ?_)⟩
    rw [← pow_one (Ideal.span {(p : ℤ)}), mem_pow_natCast]
    refine ⟨y, ?_⟩
    change p ^ 1 • y = x - of (Ideal.span {(p : R)}) M m
    rw [hy, add_sub_cancel_left, pow_one, pow_one, Nat.cast_smul_eq_nsmul]
  have hc (n : ℕ) : ∃ k : ℕ, Submodule.comap β (Ideal.span {(p : ℤ)} ^ k • ⊤) ≤
      Submodule.comap u (Ideal.span {(p : ℤ)} ^ n • ⊤) := by
    refine ⟨n, fun x hx ↦ ?_⟩
    rw [mem_comap, mem_pow_natCast] at hx ⊢
    have hm : x ∈ (Ideal.span {(p : R)} ^ n • ⊤ : Submodule R M) := by
      rw [← of_mem_pow_smul_top_iff, mem_pow_natCast]
      exact hx
    obtain ⟨y, rfl⟩ := (mem_pow_natCast p x n).mp hm
    exact ⟨u y, (map_nsmul _ _ _).symm⟩
  obtain ⟨g, hg⟩ := Ideal.exists_linearMap_comp_eq_of_comap_le _ β u hd hc
  exact ⟨g.toAddMonoidHom, LinearMap.congr_fun hg⟩

/-- Completion of an additive map with possibly different coefficient rings. -/
@[expose] def mapAdditive (f : M →+ N) :
    AdicCompletion (Ideal.span {(p : R)}) M →+ AdicCompletion (Ideal.span {(p : S)}) N := by
  letI := AdicCompletion.isAdicComplete (M := N) (fg_span_singleton (p : S))
  exact (exists_liftAdditive R S p ((of _ N).toAddMonoidHom.comp f)).choose

@[simp] theorem mapAdditive_of (f : M →+ N) (x : M) :
    mapAdditive R S p f (of (Ideal.span {(p : R)}) M x) = of (Ideal.span {(p : S)}) N (f x) := by
  let := AdicCompletion.isAdicComplete (M := N) (fg_span_singleton (p : S))
  exact (exists_liftAdditive R S p ((of _ N).toAddMonoidHom.comp f)).choose_spec x

@[simp] theorem mapAdditive_id :
    mapAdditive R R p (AddMonoidHom.id M) = AddMonoidHom.id _ := by
  let := AdicCompletion.isAdicComplete (M := M) (fg_span_singleton (p : R))
  exact addMonoidHom_ext_of_isDerivedComplete (S := R) .of_isAdicComplete
    fun x ↦ mapAdditive_of R R p _ x

variable (T : Type*) [CommRing T] {P : Type*} [AddCommGroup P] [Module T P]

theorem mapAdditive_comp (g : N →+ P) (f : M →+ N) :
    mapAdditive R T p (g.comp f) = (mapAdditive S T p g).comp (mapAdditive R S p f) := by
  let := AdicCompletion.isAdicComplete (M := P) (fg_span_singleton (p : T))
  apply addMonoidHom_ext_of_isDerivedComplete (S := T) .of_isAdicComplete
  intro m
  simp only [AddMonoidHom.comp_apply, mapAdditive_of]

/-- The canonical additive equivalence when changing the ring of scalars. -/
@[expose] def natCastEquiv [Module S M] :
    AdicCompletion (Ideal.span {(p : R)}) M ≃+ AdicCompletion (Ideal.span {(p : S)}) M where
  toFun := mapAdditive R S p (AddMonoidHom.id M)
  invFun := mapAdditive S R p (AddMonoidHom.id M)
  left_inv x := DFunLike.congr_fun
    ((mapAdditive_comp R S p R (AddMonoidHom.id M) (AddMonoidHom.id M)).symm.trans
      (mapAdditive_id R p)) x
  right_inv y := DFunLike.congr_fun
    ((mapAdditive_comp S R p S (AddMonoidHom.id M) (AddMonoidHom.id M)).symm.trans
      (mapAdditive_id S p)) y
  map_add' := map_add _

@[simp] theorem natCastEquiv_of [Module S M] (x : M) :
    natCastEquiv R S p (of (Ideal.span {(p : R)}) M x) = of (Ideal.span {(p : S)}) M x :=
  mapAdditive_of R S p (AddMonoidHom.id M) x

end AdicCompletion
