/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Basic
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.Category.EquivariantModuleCat.Induction

/-!
# Restriction of a gerb representation

A morphism of extensions pulls the action back. Its map on characters goes the other way.
Coarsening along that map adds all the old weight spaces with the same new weight.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §2.8, p. 9.
-/

public section

open TauCeti

namespace GroupExtension.GerbRep

variable {F K X Y E D : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup X] [AddCommGroup Y] [Group E] [Group D] [DecidableEq X] [DecidableEq Y]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    {T : GroupExtension (Multiplicative Y →* Kˣ) D (K ≃ₐ[F] K)}
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} {τ : Representation ℤ (K ≃ₐ[F] K) Y}

/-- Restriction along a homomorphism over the common quotient that induces the dual of
`f` on bands. No injectivity of the map on weights is required. -/
@[expose] noncomputable def restrict (V : GerbRep T τ) (f : Representation.IntertwiningMap τ ρ)
    (φ : E →* D) (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative)) :
    GerbRep S ρ := by
  letI := MulSemiringAction.compHom K T.rightHom
  letI := MulSemiringAction.compHom K S.rightHom
  have hφ : ∀ (a : E) (c : K), a • c = φ a • c := fun a c ↦ by
    rw [MulAction.compHom_smul_def S.rightHom, MulAction.compHom_smul_def T.rightHom, hq]
  have act (a : E) (v : (EquivariantModuleCat.restrict hφ).obj V.toEquivariant) :
      a • v = @SMul.smul D V.toEquivariant _ (φ a) v :=
    MulAction.compHom_smul_def (G := V.toEquivariant) φ a v
  refine ⟨(EquivariantModuleCat.restrict hφ).obj V.toEquivariant, V.finite,
    V.grading.coarsen f, ?_, ?_⟩
  · intro x d v hv
    rw [act, hb]
    rw [InternalGrading.coarsen_piece] at hv
    apply coarsenGrading_induction (motive := fun w : V.toEquivariant ↦
      T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative) • w =
        (d (.ofAdd x) : K) • w) hv
    · intro y hy w hw
      rw [V.inl_smul y _ w hw, ← hy]
      simp only [MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
        toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
        Representation.IntertwiningMap.coe_toLinearMap]
    · simp
    · intro u w hu hw
      rw [smul_add, hu, hw, smul_add]
  · intro a x v hv
    rw [act]
    rw [InternalGrading.coarsen_piece] at hv
    apply coarsenGrading_induction (motive := fun w : V.toEquivariant ↦
      φ a • w ∈ (V.grading.coarsen f).piece (ρ (S.rightHom a) x)) hv
    · intro y hy w hw
      have h := V.grading.mem_coarsen_of_mem f (V.smul_mem (φ a) y w hw)
      rwa [hq, Representation.IntertwiningMap.isIntertwining τ ρ f, hy] at h
    · simp
    · intro u w hu hw
      rw [smul_add]
      exact add_mem hu hw

/-- The new weight space is the sum of all old spaces with the specified image weight. -/
@[simp] theorem restrict_piece (V : GerbRep T τ) (f : Representation.IntertwiningMap τ ρ)
    (φ : E →* D) (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))
    : (V.restrict f φ hq hb).grading.piece = (coarsenGrading V.grading.piece f) := by
  exact V.grading.coarsen_piece f

/-- An element of the source extension acts through its image under the morphism. -/
@[simp] theorem restrict_smul (V : GerbRep T τ) (f : Representation.IntertwiningMap τ ρ)
    (φ : E →* D) (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))
    (a : E) (v : (V.restrict f φ hq hb).toEquivariant) :
    a • v = @SMul.smul D V.toEquivariant _ (φ a) v :=
  MulAction.compHom_smul_def (G := V.toEquivariant) φ a v

end GroupExtension.GerbRep
