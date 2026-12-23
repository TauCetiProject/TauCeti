/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Basic
import Mathlib.RingTheory.Ideal.Span
import TauCeti.Algebra.Algebra.Hom
public import TauCeti.RingTheory.Ideal.Quotient.EquivOfEqKer
import TauCeti.RingTheory.RingHom.SquareZero

/-!
# Cotangent spaces of ideals and kernels

If elements `f₁, f₂, …` generate an ideal `I`, their classes span the conormal module `I ⧸ I²`
over `R ⧸ I`. Conversely, elements of an ideal `I` of `A` whose images span the cotangent space
`I ⧸ I ^ 2` over `A` generate `I` modulo `I ^ 2`. For a surjective `R`-algebra homomorphism
`f : A →ₐ[R] S` onto a module-finite `R`-algebra, if the kernel of `f` is finitely generated over
`A`, then its cotangent space is finite over `R`. The main case is an augmentation
`f : A →ₐ[R] R`, whose kernel is the augmentation ideal. A square-zero ideal `I` is isomorphic to
its cotangent space, which makes `I` a module over `R ⧸ I`. For a surjective `A`-algebra map
`θ : R →ₐ[A] B` and `μ ∈ ker θ`, multiplication by `μ` descends to an additive map
`B →+ R ⧸ (ker θ)²` compatible with `θ.kerSquareLift`, and when `ker θ = Ideal.span {ξ}` with `ξ`
regular its fibers are characterized by multiplication by `θ τ`.

## Main declarations

* `Ideal.span_range_toCotangent_eq_top`: the classes of generators of `I` span `I ⧸ I²` over
  `R ⧸ I`.
* `Ideal.le_span_sup_sq_of_span_toCotangent_eq_top`: elements whose images span the cotangent
  space generate the ideal modulo its square.
* `Ideal.toCotangentEquivOfSqEqBot`: a square-zero ideal is isomorphic to its cotangent space.
* `Algebra.Extension.cotangentEquivOfEqKer`: the conormal module of an extension is that of any
  ideal equal to its kernel, linearly over the ring of the extension.
* `Algebra.Extension.cotangentEquivOfEqKerₛₗ`: the same map, semilinear along the isomorphism from
  the quotient by the ideal.
* `AlgHom.finite_cotangent_ker_of_fg`: finite generation of the kernel gives finiteness of its
  cotangent space over the base.
* `AlgHom.finite_cotangent_ker`: the noetherian specialization.
* `AlgHom.smul_cotangent_ker`: on the cotangent space of an augmentation ideal, `A` acts through
  the augmentation.
* `AlgHom.kerSquareMul`, `AlgHom.kerSquareMul_apply`, `AlgHom.kerSquareLift_kerSquareMul`,
  `AlgHom.mul_kerSquareMul`: for surjective `θ : R →ₐ[A] B` and `μ ∈ ker θ`, the additive map
  `B →+ R ⧸ (ker θ)²` induced by multiplication by `μ`.
* `AlgHom.map_mul_eq_zero_of_ker_eq_span`, `AlgHom.mk_mul_eq_mk_mul_iff`,
  `AlgHom.kerSquareMul_eq_mk_mul_iff`: kernel-generator characterization of `AlgHom.kerSquareMul`
  when `ker θ = Ideal.span {ξ}` with `ξ` regular.

## References

* Mathlib's `Algebra.Extension.Cotangent.finite` provides the generic cotangent-space finiteness
  result used here.

## Provenance

The `AlgHom.kerSquareMul` section is adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/PadicComparison/HodgeTate/GenericFibre.lean`
(`New.Variety.thickeningOver.mulMu`, `New.Variety.thickeningOver.mulMu_proj_mul`,
`New.Variety.thickeningOver.exact_mulMu_proj`).
-/

public section

namespace Ideal

section

variable {R : Type*} [CommRing R] {I : Ideal R} {ι : Type*}

/-- If the elements `f i` generate `I`, their classes span the conormal module `I ⧸ I²` over
`R ⧸ I`. -/
theorem span_range_toCotangent_eq_top {f : ι → I}
    (hf : Ideal.span (Set.range fun i ↦ (f i : R)) = I) :
    Submodule.span (R ⧸ I) (Set.range fun i ↦ I.toCotangent (f i)) = ⊤ := by
  have hspan : Submodule.span R (Set.range f) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff I fun i ↦ (f i).property).mpr hf
  refine Submodule.span_eq_top_of_span_eq_top (S := R ⧸ I) R _ ?_
  rw [Set.range_comp' I.toCotangent f, ← Submodule.map_span, hspan, Submodule.map_top,
    I.toCotangent_range]

end

section

variable {R : Type*} [CommRing R] (I : Ideal R) [Module.Finite R I]

/-- The conormal module of a finitely generated ideal is finite. -/
instance : Module.Finite R I.Cotangent :=
  .of_surjective I.toCotangent I.toCotangent_surjective

/-- The conormal module of a finitely generated ideal `I` is finite over `R ⧸ I`. -/
instance : Module.Finite (R ⧸ I) I.Cotangent :=
  .of_restrictScalars_finite R _ _

end

section

variable {A : Type*} [CommRing A]

/-- Elements of an ideal `I` whose images span the cotangent space `I ⧸ I ^ 2` over `A` generate
`I` modulo `I ^ 2`. -/
theorem le_span_sup_sq_of_span_toCotangent_eq_top (I : Ideal A) {ι : Type*} {f : ι → I}
    (h : Submodule.span A (Set.range (I.toCotangent ∘ f)) = ⊤) :
    I ≤ span (Set.range fun i ↦ (f i : A)) ⊔ I ^ 2 := by
  set J := span (Set.range fun i ↦ (f i : A)) ⊔ I ^ 2
  -- The image of `J ∩ I` in the cotangent space contains every generator, so is everything.
  let P : Submodule A I.Cotangent := (Submodule.comap I.subtype J).map I.toCotangent
  have hP : P = ⊤ := by
    refine eq_top_iff.2 (h ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, mem_sup_left (subset_span ⟨i, rfl⟩), rfl⟩
  intro y hy
  obtain ⟨z, hzJ, hz⟩ : I.toCotangent ⟨y, hy⟩ ∈ P := hP ▸ Submodule.mem_top
  rw [toCotangent_eq] at hz
  rw [← sub_sub_cancel (z : A) y]
  exact J.sub_mem hzJ (mem_sup_right hz)

end

section SqEqBot

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- For a square-zero ideal `I`, the quotient map `I → I ⧸ I²` is an isomorphism of `R`-modules.
Through it a square-zero ideal is a module over `R ⧸ I`. -/
noncomputable def toCotangentEquivOfSqEqBot (hI : I ^ 2 = ⊥) : I ≃ₗ[R] I.Cotangent :=
  .ofBijective I.toCotangent
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      simpa [hI] using (I.toCotangent_eq_zero x).mp hx, I.toCotangent_surjective⟩

@[simp]
theorem toCotangentEquivOfSqEqBot_apply (hI : I ^ 2 = ⊥) (x : I) :
    I.toCotangentEquivOfSqEqBot hI x = I.toCotangent x :=
  LinearEquiv.ofBijective_apply _ _

@[simp]
theorem toCotangentEquivOfSqEqBot_symm_apply (hI : I ^ 2 = ⊥) (x : I) :
    (I.toCotangentEquivOfSqEqBot hI).symm (I.toCotangent x) = x :=
  (LinearEquiv.symm_apply_eq _).mpr (by simp)

end SqEqBot

end Ideal

namespace Algebra.Extension

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (E : Algebra.Extension R S)
  {I : Ideal E.Ring} (hI : I = E.ker)

/-- The conormal module `I ⧸ I²` of an ideal equal to the kernel of an extension `E` is the conormal
module of `E`. The map is the identity on classes of elements of the ideal. -/
noncomputable def cotangentEquivOfEqKer : I.Cotangent ≃ₗ[E.Ring] E.Cotangent :=
  Ideal.Cotangent.equivOfEq I E.ker hI ≪≫ₗ E.cotangentEquivCotangentKer.symm

@[simp]
theorem cotangentEquivOfEqKer_toCotangent (x : I) :
    E.cotangentEquivOfEqKer hI (I.toCotangent x) = Cotangent.mk ⟨x, hI.le x.property⟩ :=
  congrArg E.cotangentEquivCotangentKer.symm (Ideal.Cotangent.equivOfEq_toCotangent I E.ker hI x)

@[simp]
theorem cotangentEquivOfEqKer_symm_mk (x : E.ker) :
    (E.cotangentEquivOfEqKer hI).symm (Cotangent.mk x) = I.toCotangent ⟨x, hI.ge x.property⟩ :=
  (LinearEquiv.symm_apply_eq _).2 (E.cotangentEquivOfEqKer_toCotangent hI ⟨x, _⟩).symm

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The conormal module `I ⧸ I²` of an ideal equal to the kernel of an extension `E` of `S` is the
conormal module of `E`, compatibly with the actions of `E.Ring ⧸ I` and `S`: the equivalence
`cotangentEquivOfEqKer` is semilinear along the isomorphism `E.Ring ⧸ I ≃+* S`. -/
noncomputable def cotangentEquivOfEqKerₛₗ :
    I.Cotangent ≃ₛₗ[(RingHom.quotientEquivOfEqKer E.algebraMap_surjective hI : E.Ring ⧸ I →+* S)]
      E.Cotangent where
  __ := (E.cotangentEquivOfEqKer hI).toAddEquiv
  map_smul' c x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [RingHom.coe_coe, RingHom.quotientEquivOfEqKer_mk, algebraMap_smul]
    exact map_smul (E.cotangentEquivOfEqKer hI) r x

@[simp]
theorem cotangentEquivOfEqKerₛₗ_apply (x : I.Cotangent) :
    E.cotangentEquivOfEqKerₛₗ hI x = E.cotangentEquivOfEqKer hI x := (rfl)

@[simp]
theorem cotangentEquivOfEqKerₛₗ_symm_apply (x : E.Cotangent) :
    (E.cotangentEquivOfEqKerₛₗ hI).symm x = (E.cotangentEquivOfEqKer hI).symm x := (rfl)

end Algebra.Extension

namespace AlgHom

section

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
  [Module.Finite R S]

/-- The cotangent space of the kernel of a surjection onto a module-finite algebra is finite over
the base when the kernel is finitely generated. -/
theorem finite_cotangent_ker_of_fg (f : A →ₐ[R] S) (hf : Function.Surjective f)
    (h : (RingHom.ker (f : A →+* S)).FG) :
    Module.Finite R (RingHom.ker (f : A →+* S)).Cotangent := by
  -- The extension `P` has ring `A` and structure map `f`, so `P.ker` is `RingHom.ker f` by
  -- definition of `Algebra.Extension.ofSurjective`.
  let P : Algebra.Extension R S := .ofSurjective f hf
  have : Module.Finite S P.Cotangent := Algebra.Extension.Cotangent.finite h
  have : Module.Finite R P.Cotangent := .trans S _
  exact .equiv (P.cotangentEquivCotangentKer.restrictScalars R)

/-- The cotangent space of the kernel of a surjection from a noetherian algebra onto a
module-finite algebra is finite over the base. -/
theorem finite_cotangent_ker [IsNoetherianRing A] (f : A →ₐ[R] S) (hf : Function.Surjective f) :
    Module.Finite R (RingHom.ker (f : A →+* S)).Cotangent :=
  finite_cotangent_ker_of_fg f hf (RingHom.ker (f : A →+* S)).fg_of_isNoetherianRing

end

section Augmentation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (s : A →ₐ[R] R)

/-- On the cotangent space of the kernel of an augmentation `s : A →ₐ[R] R`, an element `a` of
`A` acts as the scalar `s a` of `R`. -/
theorem smul_cotangent_ker (a : A) (x : (RingHom.ker (s : A →+* R)).Cotangent) :
    a • x = s a • x := by
  rw [← algebraMap_smul A (s a) x, ← sub_eq_zero, ← sub_smul]
  exact Ideal.Cotangent.smul_eq_zero_of_mem (by simp [RingHom.mem_ker]) x

/-- The cotangent space of a finitely generated augmentation ideal is finite over the base. -/
instance finite_cotangent_ker_of_finite [Module.Finite A (RingHom.ker (s : A →+* R))] :
    Module.Finite R (RingHom.ker (s : A →+* R)).Cotangent :=
  finite_cotangent_ker_of_fg s s.augmentation_surjective
    (Module.Finite.iff_fg.1 inferInstance)

end Augmentation

section KerSquareMul

variable {A R B : Type*} [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra A B]

section Mul

variable (θ : R →ₐ[A] B) (hθ : Function.Surjective θ) (μ : R) (hμ : θ μ = 0)

/-- For surjective `θ : R →ₐ[A] B` and `μ ∈ ker θ`, the map `B →+ R ⧸ (ker θ)²`, `θ x ↦ ⟦μ * x⟧`. -/
noncomputable def kerSquareMul : B →+ R ⧸ RingHom.ker (θ : R →+* B) ^ 2 :=
  θ.kerSquareLift.toRingHom.squareZeroMul
    (by exact Ideal.Quotient.lift_surjective_of_surjective _ _ hθ)
    (by rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square])
    (Ideal.Quotient.mk _ μ)
    ((AlgHom.kerSquareLift_mk θ μ).trans hμ)

@[simp]
theorem kerSquareMul_apply (x : R) :
    θ.kerSquareMul hθ μ hμ (θ x) = Ideal.Quotient.mk _ (μ * x) := by
  rw [kerSquareMul, ← AlgHom.kerSquareLift_mk θ x, ← AlgHom.coe_toRingHom θ.kerSquareLift,
    ← AlgHom.toRingHom_eq_coe θ.kerSquareLift]
  exact (RingHom.squareZeroMul_apply _ _ _ _ _ (Ideal.Quotient.mk _ x)).trans (map_mul _ μ x).symm

-- Cannot be `@[simp]` for the same reason as `AlgHom.kerSquareLift_mk`: `RingHom.ker θ.toRingHom`
-- in the type of `AlgHom.kerSquareLift` simplifies via `AlgHom.toRingHom_eq_coe`, failing `simpNF`.
/-- The image of `kerSquareMul` lies in the kernel of `AlgHom.kerSquareLift`. -/
theorem kerSquareLift_kerSquareMul (t : B) :
    θ.kerSquareLift (θ.kerSquareMul hθ μ hμ t) = 0 := by
  rw [kerSquareMul, ← AlgHom.coe_toRingHom θ.kerSquareLift,
    ← AlgHom.toRingHom_eq_coe θ.kerSquareLift]
  exact RingHom.map_squareZeroMul _ _ _ _ _ t

/-- Multiplication in `R ⧸ (ker θ)²` acts on `kerSquareMul` through `AlgHom.kerSquareLift`. -/
@[simp]
theorem mul_kerSquareMul (b : R ⧸ RingHom.ker (θ : R →+* B) ^ 2) (t : B) :
    b * θ.kerSquareMul hθ μ hμ t = θ.kerSquareMul hθ μ hμ (θ.kerSquareLift b * t) := by
  rw [kerSquareMul, ← AlgHom.coe_toRingHom θ.kerSquareLift,
    ← AlgHom.toRingHom_eq_coe θ.kerSquareLift]
  exact RingHom.mul_squareZeroMul _ _ _ _ _ b t

end Mul

/-- If `ker θ = (ξ)`, then `θ` annihilates every multiple `ξ * τ`. -/
theorem map_mul_eq_zero_of_ker_eq_span {θ : R →ₐ[A] B} {ξ : R}
    (hker : RingHom.ker (θ : R →+* B) = Ideal.span {ξ}) (τ : R) : θ (ξ * τ) = 0 := by
  rw [map_mul, ← RingHom.coe_coe θ,
    RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_span_singleton_self ξ), zero_mul]

/-- When `ker θ = (ξ)` with `ξ` regular, `ξ * x` and `ξ * y` have the same image in
`R ⧸ (ker θ)²` if and only if `θ x = θ y`. -/
theorem mk_mul_eq_mk_mul_iff {θ : R →ₐ[A] B} {ξ : R}
    (hker : RingHom.ker (θ : R →+* B) = Ideal.span {ξ}) (hξ : IsRegular ξ) (x y : R) :
    Ideal.Quotient.mk (RingHom.ker (θ : R →+* B) ^ 2) (ξ * x) =
      Ideal.Quotient.mk _ (ξ * y) ↔ θ x = θ y := by
  have hsub : Ideal.Quotient.mk (RingHom.ker (θ : R →+* B) ^ 2) (ξ * x) =
      Ideal.Quotient.mk _ (ξ * y) ↔ ξ ∣ x - y := by
    rw [Ideal.Quotient.eq, hker, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, pow_two, ← mul_sub, hξ.left.dvd_cancel_left]
  rw [hsub, ← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, map_sub, sub_eq_zero,
    RingHom.coe_coe]

/-- When `ker θ = (ξ)` with `ξ` regular, `kerSquareMul` for `ξ * τ` sends `a` to the class of
`ξ * y` if and only if `θ τ * a = θ y`. -/
theorem kerSquareMul_eq_mk_mul_iff {θ : R →ₐ[A] B} (hθ : Function.Surjective θ) {ξ τ : R}
    (hker : RingHom.ker (θ : R →+* B) = Ideal.span {ξ}) (hξ : IsRegular ξ) (y : R) (a : B) :
    θ.kerSquareMul hθ (ξ * τ) (θ.map_mul_eq_zero_of_ker_eq_span hker τ) a =
      Ideal.Quotient.mk _ (ξ * y) ↔ θ τ * a = θ y := by
  obtain ⟨x, rfl⟩ := hθ a
  rw [kerSquareMul_apply, mul_assoc, mk_mul_eq_mk_mul_iff hker hξ, map_mul]

end KerSquareMul

end AlgHom
