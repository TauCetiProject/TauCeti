/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Extension.Cotangent.Smooth
public import Mathlib.RingTheory.RingHom.Smooth

/-!
# Cotangent modules and formal smoothness

For an augmentation `f : A →ₐ[R] R` of a formally smooth `R`-algebra `A`, the module
`ker(f) / ker(f)²` is projective over `R`. This is the specialization of
`Algebra.Extension.projective_cotangent_of_formallySmooth` to the extension `A → R` given by `f`.
It does not require a noetherian base or a finite-type algebra. It supplies the projectivity
input for forming the adjoint comodule of a smooth affine group over a ring.

A formally smooth morphism is moreover injective on conormal modules along a closed subscheme of
its source that lifts to its target: if `f : A → B` is formally smooth, `I ≤ f⁻¹ J`, and the
closed immersion `Spec (A ⧸ I) → Spec A` lifts through `Spec B` into `V(J)`, then
`I ⧸ I ^ 2 → J ⧸ J ^ 2` is injective (`Ideal.mapCotangent_injective_of_formallySmooth`). For
augmentations this says that a formally smooth morphism of pointed affine schemes is injective on
cotangent spaces at the points; for affine groups, the conormal sequence of a short exact
sequence with smooth kernel is then left exact.

## References

* The Stacks Project, Tags 00TH and 031I (cotangent sequence and formal smoothness).
* B. Conrad, *Reductive Group Schemes*, §3.1 (the Lie algebra over a base).
-/

public section

namespace AlgHom

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The cotangent module at an augmented point of a formally smooth algebra is projective
over the base. No finiteness or noetherian hypothesis is needed. -/
theorem projective_cotangent_ker_of_formallySmooth (f : A →ₐ[R] R)
    [Algebra.FormallySmooth R A] :
    Module.Projective R (RingHom.ker f.toRingHom).Cotangent := by
  let P : Algebra.Extension R R :=
    Algebra.Extension.ofSurjective f (fun r ↦ ⟨algebraMap R A r, f.commutes r⟩)
  have hker : P.ker = RingHom.ker f.toRingHom :=
    congrArg RingHom.ker (RingHom.algebraMap_toAlgebra f.toRingHom)
  have : Algebra.FormallySmooth R P.Ring := ‹_›
  have := P.projective_cotangent_of_formallySmooth
  have : Module.Projective R P.ker.Cotangent :=
    .of_equiv (P.cotangentEquivCotangentKer.restrictScalars R)
  exact .of_equiv
    ((Ideal.Cotangent.equivOfEq P.ker (RingHom.ker f.toRingHom) hker).restrictScalars R)

end AlgHom

namespace Ideal

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- **A formally smooth morphism is injective on conormal modules.** Let `f : A →ₐ[R] B` be
formally smooth, with `I ≤ f⁻¹ J`, and let `σ : B →+* A ⧸ I` vanish on `J` and restrict to the
quotient map on `A`, so that the closed immersion `Spec (A ⧸ I) → Spec A` lifts through
`Spec B → Spec A` into `V(J)`. Then `I ⧸ I ^ 2 → J ⧸ J ^ 2` is injective. -/
theorem mapCotangent_injective_of_formallySmooth {I : Ideal A} {J : Ideal B} (f : A →ₐ[R] B)
    (hf : f.toRingHom.FormallySmooth) (h : I ≤ J.comap f) (σ : B →+* A ⧸ I)
    (hσf : σ.comp f.toRingHom = Ideal.Quotient.mk I) (hσ : J ≤ RingHom.ker σ) :
    Function.Injective (I.mapCotangent J f h) := by
  -- Lifting `σ` through the square-zero thickening `A ⧸ I ^ 2 → A ⧸ I` gives an `A`-algebra map
  -- `φ : B → A ⧸ I ^ 2` sending `J` into `I ⧸ I ^ 2`, hence `J ^ 2` to zero. On `A` it is the
  -- quotient map, so an element of `I` whose image lies in `J ^ 2` lies in `I ^ 2`.
  let := f.toRingHom.toAlgebra
  have : Algebra.FormallySmooth A B := hf
  -- The square-zero ideal `K = I ⧸ I ^ 2` of `A ⧸ I ^ 2`, with quotient `A ⧸ I`.
  let K : Ideal (A ⧸ I ^ 2) := I.map (Ideal.Quotient.mk (I ^ 2))
  have hK : K ^ 2 = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  let σ' : B →ₐ[A] A ⧸ I :=
    { σ with
      commutes' := fun a ↦ by
        simp [RingHom.algebraMap_toAlgebra, Ideal.Quotient.algebraMap_eq, ← hσf] }
  let g : B →ₐ[A] (A ⧸ I ^ 2) ⧸ K :=
    (DoubleQuot.quotQuotEquivQuotOfLEₐ A (Ideal.pow_le_self two_ne_zero)).symm.toAlgHom.comp σ'
  obtain ⟨φ, hφg⟩ : ∃ φ : B →ₐ[A] A ⧸ I ^ 2, ∀ b, Ideal.Quotient.mk K (φ b) = g b :=
    ⟨_, Algebra.FormallySmooth.mk_lift K ⟨2, hK⟩ g⟩
  -- `φ` sends `J` into `K`, hence `J ^ 2` to zero.
  have hJK : J ≤ K.comap (φ : B →+* A ⧸ I ^ 2) := fun b hb ↦ by
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.coe_coe, hφg]
    simp [g, σ', RingHom.mem_ker.mp (hσ hb)]
  have hJ2 : J ^ 2 ≤ RingHom.ker (φ : B →+* A ⧸ I ^ 2) := by
    rw [RingHom.ker_eq_comap_bot, ← hK]
    exact (Ideal.pow_right_mono hJK 2).trans (Ideal.le_comap_pow _ 2)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, ha⟩, rfl⟩ := I.toCotangent_surjective x
  rw [mapCotangent_toCotangent, toCotangent_eq_zero] at hx
  rw [toCotangent_eq_zero, ← Ideal.Quotient.eq_zero_iff_mem]
  -- On `A`, `φ` is the quotient map `A → A ⧸ I ^ 2`; here `f a` is `algebraMap A B a` for the
  -- algebra structure given by `f`.
  have hφ : φ (f a) = Ideal.Quotient.mk (I ^ 2) a := φ.commutes a
  exact hφ ▸ hJ2 hx

end Ideal
