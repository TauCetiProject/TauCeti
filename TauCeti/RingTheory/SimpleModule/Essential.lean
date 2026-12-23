/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Superfluous
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
public import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Essential semisimple submodules

An essential semisimple submodule is the entire socle. If it is simple, the ambient module
is indecomposable since any two nonzero submodules contain this same simple submodule.
Maps from semisimple modules factor uniquely through an essential embedding.
-/

public section

namespace TauCeti

/-- A module with an essential atom in its submodule lattice is indecomposable. -/
theorem IsEssential.isIndecomposableModule_of_isAtom {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {S : Submodule R M} (hS : IsEssential S) (ha : IsAtom S) :
    IsIndecomposableModule R M := by
  have h := (isLeast_ne_bot_iff_isAtom_and_isEssential.mpr ⟨ha, hS⟩).2
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr ha.ne_bot
  have : Nontrivial M := S.subtype_injective.nontrivial
  refine isIndecomposableModule_of_forall_isCompl fun N P hNP ↦ ?_
  by_contra! h'
  exact ha.ne_bot (le_bot_iff.mp ((le_inf (h h'.1) (h h'.2)).trans hNP.inf_eq_bot.le))

/-- Every essential submodule contains the socle. -/
theorem IsEssential.socle_le {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {S : Submodule R M} (hS : IsEssential S) : socle R M ≤ S :=
  TauCeti.socle_le fun _ hm ↦ hS.atom_le (isSimpleModule_iff_isAtom.mp hm)

/-- An essential semisimple submodule is the socle, without any chain condition. -/
theorem IsEssential.eq_socle_of_isSemisimpleModule {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {S : Submodule R M} (hS : IsEssential S) (hs : IsSemisimpleModule R S) :
    S = socle R M :=
  le_antisymm (le_socle_iff_isSemisimpleModule.mpr hs) hS.socle_le

section Semisimple

variable {A S I : Type*} [Ring A] [AddCommGroup S] [Module A S]
  [AddCommGroup I] [Module A I] {e : S →ₗ[A] I}
  {T : Type*} [AddCommGroup T] [Module A T] [IsSemisimpleModule A T]

/-- Every map from a semisimple module factors through any essential embedding. -/
theorem IsEssential.exists_comp_eq_of_isSemisimpleModule
    (h : IsEssential (LinearMap.range e)) (he : Function.Injective e) (f : T →ₗ[A] I) :
    ∃ g : T →ₗ[A] S, e ∘ₗ g = f := by
  have hr : LinearMap.range f ≤ LinearMap.range e :=
    (le_socle_iff_isSemisimpleModule.mpr (IsSemisimpleModule.range f)).trans h.socle_le
  have hf : ∀ x, f x ∈ LinearMap.range e := fun x ↦ hr (LinearMap.mem_range_self f x)
  exact ⟨f.codLift e he hf, f.comp_codLift e he hf⟩

variable (R : Type*) [Semiring R] [Module R S] [Module R I]
  [SMulCommClass A R S] [SMulCommClass A R I] [LinearMap.CompatibleSMul S I R A]

/-- Postcomposition with an essential embedding induces a linear equivalence
on maps from any semisimple source. -/
noncomputable def IsEssential.homEquivOfIsSemisimpleModule
    (h : IsEssential (LinearMap.range e)) (he : Function.Injective e) :
    (T →ₗ[A] S) ≃ₗ[R] (T →ₗ[A] I) :=
  LinearEquiv.ofBijective (LinearMap.compRight R e)
    ⟨he.injective_linearMapComp_left, h.exists_comp_eq_of_isSemisimpleModule he⟩

variable {R}

@[simp]
theorem IsEssential.homEquivOfIsSemisimpleModule_apply
    (h : IsEssential (LinearMap.range e)) (he : Function.Injective e) (g : T →ₗ[A] S) :
    h.homEquivOfIsSemisimpleModule R he g = e ∘ₗ g := (rfl)

@[simp]
theorem IsEssential.comp_homEquivOfIsSemisimpleModule_symm
    (h : IsEssential (LinearMap.range e)) (he : Function.Injective e) (g : T →ₗ[A] I) :
    e ∘ₗ (h.homEquivOfIsSemisimpleModule R he).symm g = g :=
  (h.homEquivOfIsSemisimpleModule R he).apply_symm_apply g

@[simp]
theorem IsEssential.homEquivOfIsSemisimpleModule_symm_comp
    (h : IsEssential (LinearMap.range e)) (he : Function.Injective e) (g : T →ₗ[A] S) :
    (h.homEquivOfIsSemisimpleModule R he).symm (e ∘ₗ g) = g := by
  simpa only [IsEssential.homEquivOfIsSemisimpleModule_apply] using
    (h.homEquivOfIsSemisimpleModule R he).symm_apply_apply g

end Semisimple

universe w

variable {R : Type*} [Ring R] {S : Type*} [AddCommGroup S] [Module R S] [IsSimpleModule R S]

namespace IsEssential

variable {I : Type w} [AddCommMonoid I] [Module R I] {e : S →ₗ[R] I}

/-- An essential image of a simple module lies in the image of every nonzero map
to the ambient module. -/
theorem range_le_range_of_ne_zero (h : IsEssential (LinearMap.range e))
    {M : Type*} [AddCommMonoid M] [Module R M] {f : M →ₗ[R] I} (hf : f ≠ 0) :
    LinearMap.range e ≤ LinearMap.range f := by
  let : AddCommGroup I := Module.addCommMonoidToAddCommGroup R
  obtain rfl | he := eq_or_ne e 0
  · simp
  have ha : IsAtom (LinearMap.range e) := isSimpleModule_iff_isAtom.mp <|
    IsSimpleModule.congr (LinearEquiv.ofInjective e (LinearMap.injective_of_ne_zero he)).symm
  exact (isLeast_ne_bot_iff_isAtom_and_isEssential.mpr ⟨ha, h⟩).2
    (fun hb ↦ hf (LinearMap.range_eq_bot.mp hb))

/-- A nonzero map into an essential extension of a simple module exhibits the simple
as a quotient of a submodule of the source. -/
theorem exists_surjective_from_submodule_of_ne_zero (h : IsEssential (LinearMap.range e))
    {M : Type*} [AddCommMonoid M] [Module R M] {f : M →ₗ[R] I} (hf : f ≠ 0) :
    ∃ (N : Submodule R M) (q : N →ₗ[R] S), Function.Surjective q := by
  let : AddCommGroup I := Module.addCommMonoidToAddCommGroup R
  have he : e ≠ 0 := by
    rintro rfl
    exact hf (LinearMap.range_eq_bot.mp (h.eq_bot_of_disjoint (by simp)))
  let a := (LinearEquiv.ofInjective e (LinearMap.injective_of_ne_zero he)).symm
  refine ⟨_, a.toLinearMap ∘ₗ f.submoduleComap (LinearMap.range e), a.surjective.comp ?_⟩
  rw [← LinearMap.range_eq_top, LinearMap.range_submoduleComap, Submodule.submoduleOf_eq_top]
  exact h.range_le_range_of_ne_zero hf

/-- A simple module maps nontrivially to an essential extension of `S` exactly when
it is isomorphic to `S`. -/
theorem nonempty_linearEquiv_iff_exists_ne_zero (h : IsEssential (LinearMap.range e))
    (he : Function.Injective e) (T : Type*) [AddCommGroup T] [Module R T] [IsSimpleModule R T] :
    Nonempty (T ≃ₗ[R] S) ↔ ∃ f : T →ₗ[R] I, f ≠ 0 := by
  constructor
  · rintro ⟨a⟩
    have := IsSimpleModule.nontrivial R T
    exact ⟨e ∘ₗ a.toLinearMap, LinearMap.ne_zero_of_injective (he.comp a.injective)⟩
  · rintro ⟨f, hf⟩
    let : AddCommGroup I := Module.addCommMonoidToAddCommGroup R
    let a := LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)
    have ha : IsAtom (LinearMap.range f) :=
      isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr a.symm)
    have hr := le_antisymm (h.atom_le ha) (h.range_le_range_of_ne_zero hf)
    exact ⟨a.trans ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective e he).symm)⟩

end IsEssential

end TauCeti
