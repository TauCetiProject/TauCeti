/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import TauCeti.RingTheory.HochschildCohomology.SquareZeroExtension.Twisted
import Mathlib.Algebra.FiveLemma
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# `HH²` classifies the linearly split square-zero extensions

Let `A` be an algebra over a commutative ring `R`, not necessarily commutative, and `M` an
`A`-bimodule. A linearly split square-zero extension of `A` by `M` is an `R`-algebra `E` with an
algebra homomorphism `π : E → A` that has an `R`-linear section, and an injective `R`-linear map
`ι : M → E` onto the kernel of `π` which identifies the multiplication of `E` on the kernel with
the bimodule structure of `M`: `x * ι m = ι (π x • m)` and `ι m * x = ι (m • π x)`. In particular
the kernel has square zero.

An `R`-linear section `s` of `π` has the cocycle `f_s` with `ι (f_s(a, b)) = s a * s b - s (a b)`,
which measures the failure of `s` to be multiplicative, and `(a, m) ↦ s a + ι m` is an isomorphism
from the twisted extension `A ⊕_{f_s} M` to `E`. Another section changes `f_s` by a Hochschild
coboundary, so `E` has a well-defined class in the Hochschild cohomology `HH²(A, M)`. The class
determines `E` up to isomorphism and every class occurs, so that `HH²(A, M)` is in bijection with
the isomorphism classes of linearly split square-zero extensions of `A` by `M`. The class is zero
exactly when `π` has a section that is an algebra homomorphism.

The structure `TauCeti.SquareZeroExtension` is the notion for commutative rings, without the
condition on a linear section. The two are compared in
`TauCeti.RingTheory.HochschildCohomology.SquareZeroExtension.Commutative`.

## Main definitions

* `TauCeti.LinearlySplitSqZeroExt R A M`: the linearly split square-zero extensions of `A` by `M`,
  with their morphisms `TauCeti.LinearlySplitSqZeroExt.Hom` and the groupoid structure.
* `TauCeti.LinearlySplitSqZeroExt.sectionCocycle`: the `2`-cocycle of a linear section.
* `TauCeti.LinearlySplitSqZeroExt.twistedEquiv`: the isomorphism from the extension twisted by the
  cocycle of a section.
* `TauCeti.LinearlySplitSqZeroExt.ofCocycle`: the extension twisted by a cocycle.
* `TauCeti.LinearlySplitSqZeroExt.trivial`: the trivial extension `TrivSqZeroExt A M`.
* `TauCeti.LinearlySplitSqZeroExt.cohomologyClass`: the class in `HH²(A, M)` of an extension.
* `TauCeti.LinearlySplitSqZeroExt.equivHochschildBimoduleCohomology`: the bijection between
  isomorphism classes of extensions and `HH²(A, M)`.

## Main results

* `TauCeti.LinearlySplitSqZeroExt.sectionCocycle_sub_sectionCocycle`: the cocycles of two sections
  differ by an explicit coboundary.
* `TauCeti.LinearlySplitSqZeroExt.cohomologyClass_eq_cohomologyClass_iff`: two extensions have the
  same class exactly when they are isomorphic.
* `TauCeti.LinearlySplitSqZeroExt.cohomologyClass_eq_zero_iff`: the class is zero exactly when the
  projection has an algebra section.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §5.5.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.3.
-/

public section

noncomputable section

universe w u v t

open CategoryTheory MulOpposite

namespace TauCeti

/-- A linearly split square-zero extension of the `R`-algebra `A` by the `A`-bimodule `M`: an
`R`-algebra homomorphism `π : E → A` with an `R`-linear section, and an injective `R`-linear map
`ι : M → E` onto the kernel of `π`, through which `E` acts on `M` by `x * ι m = ι (π x • m)` and
`ι m * x = ι (op (π x) • m)`. In particular the kernel of `π` has square zero
(`TauCeti.LinearlySplitSqZeroExt.ι_mul_ι`). -/
structure LinearlySplitSqZeroExt (R : Type u) (A : Type v) (M : Type t) [CommSemiring R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] where
  /-- The underlying type of the algebra `E` of the extension. -/
  Carrier : Type w
  [ring : Ring Carrier]
  [algebra : Algebra R Carrier]
  /-- The projection `E → A`. -/
  π : Carrier →ₐ[R] A
  /-- The identification of `M` with the kernel of the projection. -/
  ι : M →ₗ[R] Carrier
  ι_injective : Function.Injective ι
  exact : Function.Exact ι π
  mul_ι (x : Carrier) (m : M) : x * ι m = ι (π x • m)
  ι_mul (m : M) (x : Carrier) : ι m * x = ι (op (π x) • m)
  exists_linear_section : ∃ s : A →ₗ[R] Carrier, ∀ a, π (s a) = a

namespace LinearlySplitSqZeroExt

attribute [instance] ring algebra

attribute [simp] mul_ι ι_mul

section Basic

variable {R : Type u} {A : Type v} {M : Type t} [CommSemiring R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  (E : LinearlySplitSqZeroExt.{w} R A M)

@[simp]
theorem π_ι (m : M) : E.π (E.ι m) = 0 :=
  E.exact.apply_apply_eq_zero m

/-- The kernel of the projection has square zero. -/
theorem ι_mul_ι (m n : M) : E.ι m * E.ι n = 0 := by
  simp

@[simp]
theorem ι_eq_zero_iff (m : M) : E.ι m = 0 ↔ m = 0 :=
  map_eq_zero_iff E.ι E.ι_injective

theorem π_surjective : Function.Surjective E.π :=
  let ⟨s, hs⟩ := E.exists_linear_section
  fun a ↦ ⟨s a, hs a⟩

/-! ### Morphisms -/

/-- A morphism of linearly split square-zero extensions of `A` by `M`: an `R`-algebra homomorphism
compatible with the projections to `A` and the inclusions of `M`. Every morphism is bijective
(`TauCeti.LinearlySplitSqZeroExt.Hom.bijective`). -/
structure Hom (E F : LinearlySplitSqZeroExt.{w} R A M) where
  /-- The underlying `R`-algebra homomorphism. -/
  toAlgHom : E.Carrier →ₐ[R] F.Carrier
  π_toAlgHom (x : E.Carrier) : F.π (toAlgHom x) = E.π x
  toAlgHom_ι (m : M) : toAlgHom (E.ι m) = F.ι m

attribute [simp] Hom.π_toAlgHom Hom.toAlgHom_ι

namespace Hom

variable {E} {F : LinearlySplitSqZeroExt.{w} R A M}

theorem toAlgHom_injective :
    Function.Injective (toAlgHom : Hom E F → E.Carrier →ₐ[R] F.Carrier) := by
  rintro ⟨f, _, _⟩ ⟨g, _, _⟩ rfl
  rfl

/-- The five lemma for square-zero extensions: a morphism of extensions of `A` by `M` is
bijective. -/
theorem bijective (f : Hom E F) : Function.Bijective f.toAlgHom :=
  -- The rows are `M →0→ M →ι→ E →π→ A →0→ A`, with identity maps on the outer four terms.
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    0 E.ι.toAddMonoidHom E.π.toAddMonoidHom 0 0 F.ι.toAddMonoidHom F.π.toAddMonoidHom 0
    (.id M) (.id M) f.toAlgHom.toAddMonoidHom (.id A) (.id A)
    (by ext; simp) (by ext; simp) (by ext; simp) (by ext; simp) (fun _ ↦ by simp) E.exact
    (fun a ↦ iff_of_true rfl (E.π_surjective a)) (fun _ ↦ by simp) F.exact
    (fun a ↦ iff_of_true rfl (F.π_surjective a))
    Function.surjective_id Function.bijective_id Function.bijective_id Function.injective_id

/-- The `R`-algebra isomorphism underlying a morphism of extensions. -/
def toAlgEquiv (f : Hom E F) : E.Carrier ≃ₐ[R] F.Carrier :=
  AlgEquiv.ofBijective f.toAlgHom f.bijective

@[simp]
theorem toAlgEquiv_apply (f : Hom E F) (x : E.Carrier) : f.toAlgEquiv x = f.toAlgHom x :=
  (rfl)

@[simp]
theorem toAlgHom_toAlgEquiv_symm_apply (f : Hom E F) (y : F.Carrier) :
    f.toAlgHom (f.toAlgEquiv.symm y) = y :=
  f.toAlgEquiv.apply_symm_apply y

@[simp]
theorem toAlgEquiv_symm_toAlgHom_apply (f : Hom E F) (x : E.Carrier) :
    f.toAlgEquiv.symm (f.toAlgHom x) = x :=
  f.toAlgEquiv.symm_apply_apply x

end Hom

/-- The groupoid of linearly split square-zero extensions of `A` by `M`: every morphism of
extensions is an isomorphism by `TauCeti.LinearlySplitSqZeroExt.Hom.bijective`. -/
instance extensionCategory : Groupoid (LinearlySplitSqZeroExt.{w} R A M) where
  Hom := Hom
  id E := ⟨AlgHom.id R E.Carrier, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g := ⟨g.toAlgHom.comp f.toAlgHom, by simp, by simp⟩
  inv f :=
    { toAlgHom := f.toAlgEquiv.symm
      π_toAlgHom y := by simpa using (f.π_toAlgHom (f.toAlgEquiv.symm y)).symm
      toAlgHom_ι m := by simp [AlgEquiv.symm_apply_eq] }
  inv_comp f := Hom.toAlgHom_injective <| AlgHom.ext fun y ↦ by simp
  comp_inv f := Hom.toAlgHom_injective <| AlgHom.ext fun x ↦ by simp

variable {E} {F G : LinearlySplitSqZeroExt.{w} R A M}

@[ext]
theorem hom_ext {f g : E ⟶ F} (h : ∀ x, f.toAlgHom x = g.toAlgHom x) : f = g :=
  Hom.toAlgHom_injective (AlgHom.ext h)

@[simp]
theorem id_toAlgHom : Hom.toAlgHom (𝟙 E) = AlgHom.id R E.Carrier :=
  (rfl)

@[simp]
theorem comp_toAlgHom (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).toAlgHom = g.toAlgHom.comp f.toAlgHom :=
  (rfl)

/-! ### The cocycle of a linear section -/

section Section

variable (E) (s : A →ₗ[R] E.Carrier) (hs : ∀ a, E.π (s a) = a)

/-- The `R`-linear retraction of `ι : M → E` given by a linear section `s` of the projection: the
element `x` goes to the `m` with `ι m = x - s (π x)`. -/
def retraction : E.Carrier →ₗ[R] M :=
  (LinearEquiv.ofInjective E.ι E.ι_injective).symm ∘ₗ
    (LinearMap.id - s ∘ₗ E.π.toLinearMap).codRestrict (LinearMap.range E.ι)
      fun x ↦ LinearMap.mem_range.2 ((E.exact _).1 (by simp [hs]))

@[simp]
theorem ι_retraction (x : E.Carrier) : E.ι (E.retraction s hs x) = x - s (E.π x) := by
  rw [retraction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ofInjective_symm_apply, LinearMap.codRestrict_apply]
  simp

@[simp]
theorem retraction_ι (m : M) : E.retraction s hs (E.ι m) = m :=
  E.ι_injective (by simp)

@[simp]
theorem retraction_section (a : A) : E.retraction s hs (s a) = 0 :=
  E.ι_injective (by simp [hs])

/-- The `2`-cochain `f_s` of a linear section `s` of the projection, determined by
`ι (f_s(a, b)) = s a * s b - s (a * b)`. -/
def sectionCochain : (Fin 2 → A) →ₘₗ[R] M :=
  (E.retraction s hs).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin R 2 E.Carrier).compLinearMap fun _ ↦ s)

@[simp]
theorem ι_sectionCochain (a b : A) :
    E.ι (E.sectionCochain s hs ![a, b]) = s a * s b - s (a * b) := by
  simp [sectionCochain, hs]

/-- The cochain of a section is the only cochain `f` with `ι (f(a, b)) = s a * s b - s (a * b)`. -/
theorem sectionCochain_eq_iff {f : (Fin 2 → A) →ₘₗ[R] M} :
    E.sectionCochain s hs = f ↔ ∀ a b, E.ι (f ![a, b]) = s a * s b - s (a * b) := by
  refine ⟨by rintro rfl; simp, fun h ↦ MultilinearMap.ext_vecCons fun a b ↦ ?_⟩
  exact E.ι_injective ((E.ι_sectionCochain s hs a b).trans (h a b).symm)

variable [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The cochain of a linear section is a Hochschild `2`-cocycle. -/
theorem sectionCochain_mem_hochschildBimoduleCocycles :
    E.sectionCochain s hs ∈ hochschildBimoduleCocycles R A M 2 := by
  rw [mem_hochschildBimoduleCocycles_two_iff]
  intro a b c
  have hl (m : M) : E.ι (a • m) = s a * E.ι m := by simp [hs]
  have hr (m : M) : E.ι (op c • m) = E.ι m * s c := by simp [hs]
  apply E.ι_injective
  simp only [map_sub, map_add, map_zero, hl, hr, ι_sectionCochain, mul_sub, sub_mul, mul_assoc]
  abel

/-- The Hochschild `2`-cocycle `f_s` of a linear section `s` of the projection, determined by
`ι (f_s(a, b)) = s a * s b - s (a * b)`. -/
def sectionCocycle : hochschildBimoduleCocycles R A M 2 :=
  ⟨E.sectionCochain s hs, E.sectionCochain_mem_hochschildBimoduleCocycles s hs⟩

@[simp]
theorem coe_sectionCocycle : (E.sectionCocycle s hs).val = E.sectionCochain s hs :=
  (rfl)

/-- **Changing the linear section changes its cocycle by a coboundary**, namely by the coboundary
of `s - t`, read as a map to `M`. -/
theorem sectionCocycle_sub_sectionCocycle (t : A →ₗ[R] E.Carrier) (ht : ∀ a, E.π (t a) = a) :
    (E.sectionCocycle s hs).val - (E.sectionCocycle t ht).val =
      hochschildBimoduleCoboundary R A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 (E.retraction t ht ∘ₗ s)) := by
  refine MultilinearMap.ext_vecCons fun a b ↦ E.ι_injective ?_
  have hl (a : A) (m : M) : E.ι (a • m) = s a * E.ι m := by simp [hs]
  have hr (a : A) (m : M) : E.ι (op a • m) = E.ι m * t a := by simp [ht]
  simp only [coe_sectionCocycle, sub_apply, hochschildBimoduleCoboundary_ofSubsingleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, hl, hr, ι_sectionCochain,
    LinearMap.comp_apply, ι_retraction, hs, mul_sub, sub_mul]
  abel

variable [SMulCommClass A Aᵐᵒᵖ M]

/-- **A linearly split extension is the twisted extension of the cocycle of a section**: the
isomorphism `(a, m) ↦ s a + ι m` from `A ⊕_{f_s} M` to `E`. -/
def twistedEquiv : TwistedSqZeroExt (E.sectionCocycle s hs).val ≃ₐ[R] E.Carrier :=
  { toFun x := s x.fst + E.ι x.snd
    invFun x := ⟨E.π x, E.retraction s hs x⟩
    left_inv x := by ext <;> simp [hs]
    right_inv x := by simp
    map_mul' x y := by
      simp only [TwistedSqZeroExt.fst_mul, TwistedSqZeroExt.snd_mul, coe_sectionCocycle, map_add,
        ι_sectionCochain, mul_add, add_mul, mul_ι, ι_mul, hs, π_ι, zero_smul, map_zero]
      abel
    map_add' x y := by
      simp only [TwistedSqZeroExt.fst_add, TwistedSqZeroExt.snd_add, map_add]
      abel
    map_smul' r x := by simp }

@[simp]
theorem twistedEquiv_apply (x : TwistedSqZeroExt (E.sectionCocycle s hs).val) :
    E.twistedEquiv s hs x = s x.fst + E.ι x.snd :=
  (rfl)

@[simp]
theorem fst_twistedEquiv_symm (x : E.Carrier) : ((E.twistedEquiv s hs).symm x).fst = E.π x :=
  (rfl)

@[simp]
theorem snd_twistedEquiv_symm (x : E.Carrier) :
    ((E.twistedEquiv s hs).symm x).snd = E.retraction s hs x :=
  (rfl)

end Section

variable [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- The linearly split square-zero extension `A ⊕_φ M` twisted by a Hochschild `2`-cocycle. -/
-- The body is exposed so that the carrier is known to be `TwistedSqZeroExt φ.val`.
@[expose] def ofCocycle (φ : hochschildBimoduleCocycles R A M 2) :
    LinearlySplitSqZeroExt.{max v t} R A M where
  Carrier := TwistedSqZeroExt φ.val
  π := TwistedSqZeroExt.fstHom φ
  ι := TwistedSqZeroExt.inr φ.val
  ι_injective := TwistedSqZeroExt.inr_injective φ.val
  exact := TwistedSqZeroExt.exact_inr_fstHom φ
  mul_ι x m := by simp
  ι_mul m x := by simp
  exists_linear_section := ⟨TwistedSqZeroExt.inl φ.val, TwistedSqZeroExt.fstHom_inl φ⟩

@[simp]
theorem ofCocycle_π (φ : hochschildBimoduleCocycles R A M 2) :
    (ofCocycle φ).π = TwistedSqZeroExt.fstHom φ :=
  rfl

@[simp]
theorem ofCocycle_ι (φ : hochschildBimoduleCocycles R A M 2) :
    (ofCocycle φ).ι = TwistedSqZeroExt.inr φ.val :=
  rfl

/-- The cocycle of the section `a ↦ (a, 0)` of `A ⊕_φ M` is `φ`. -/
theorem sectionCocycle_ofCocycle (φ : hochschildBimoduleCocycles R A M 2) :
    (ofCocycle φ).sectionCocycle (TwistedSqZeroExt.inl φ.val) (TwistedSqZeroExt.fstHom_inl φ) = φ :=
  Subtype.ext <| (sectionCochain_eq_iff ..).2 fun a b ↦
    eq_sub_of_add_eq' (TwistedSqZeroExt.inl_mul_inl a b).symm

variable (R A M) in
/-- The trivial square-zero extension `TrivSqZeroExt A M` of `A` by `M`. -/
-- The body is exposed so that the carrier is known to be `TrivSqZeroExt A M`.
@[expose] def trivial : LinearlySplitSqZeroExt.{max v t} R A M where
  Carrier := TrivSqZeroExt A M
  π := TrivSqZeroExt.fstHom R A M
  ι := (TrivSqZeroExt.inrHom A M).restrictScalars R
  ι_injective := TrivSqZeroExt.inr_injective
  exact x := ⟨fun h ↦ ⟨x.snd, TrivSqZeroExt.ext (by simpa using h.symm) rfl⟩, by
    rintro ⟨m, rfl⟩; simp⟩
  mul_ι x m := by ext <;> simp
  ι_mul m x := by ext <;> simp
  exists_linear_section :=
    ⟨(TrivSqZeroExt.inlAlgHom R A M).toLinearMap, TrivSqZeroExt.fst_inl M⟩

@[simp]
theorem trivial_π : (trivial R A M).π = TrivSqZeroExt.fstHom R A M :=
  rfl

@[simp]
theorem trivial_ι (m : M) : (trivial R A M).ι m = TrivSqZeroExt.inr m :=
  rfl

end Basic

/-! ### The class in Hochschild cohomology -/

section Cohomology

variable {R : Type u} {A : Type v} {M : Type t} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M]
  [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- The class in `HH²(A, M)` of a linearly split square-zero extension: the class of the cocycle
of any linear section of the projection (`TauCeti.LinearlySplitSqZeroExt.cohomologyClass_eq_mk`). -/
def cohomologyClass (E : LinearlySplitSqZeroExt.{w} R A M) : hochschildBimoduleCohomology R A M 2 :=
  hochschildBimoduleCohomology.mk R A M 2
    (E.sectionCocycle E.exists_linear_section.choose E.exists_linear_section.choose_spec)

/-- The class of an extension is the class of the cocycle of any linear section. -/
theorem cohomologyClass_eq_mk (E : LinearlySplitSqZeroExt.{w} R A M) (s : A →ₗ[R] E.Carrier)
    (hs : ∀ a, E.π (s a) = a) :
    E.cohomologyClass = hochschildBimoduleCohomology.mk R A M 2 (E.sectionCocycle s hs) :=
  (hochschildBimoduleCohomology.mk_eq_mk_iff ..).2 <|
    mem_hochschildBimoduleCoboundaries_succ_iff.2
      ⟨_, (E.sectionCocycle_sub_sectionCocycle _ _ s hs).symm⟩

/-- The class of the extension twisted by a cocycle is the class of the cocycle. -/
@[simp]
theorem cohomologyClass_ofCocycle (φ : hochschildBimoduleCocycles R A M 2) :
    (ofCocycle φ).cohomologyClass = hochschildBimoduleCohomology.mk R A M 2 φ := by
  rw [cohomologyClass_eq_mk _ (TwistedSqZeroExt.inl φ.val) (TwistedSqZeroExt.fstHom_inl φ),
    sectionCocycle_ofCocycle]

/-- **The class of a linearly split square-zero extension vanishes exactly when the projection has
an algebra section.** -/
theorem cohomologyClass_eq_zero_iff (E : LinearlySplitSqZeroExt.{w} R A M) :
    E.cohomologyClass = 0 ↔ ∃ s : A →ₐ[R] E.Carrier, ∀ a, E.π (s a) = a := by
  constructor
  · obtain ⟨s, hs⟩ := E.exists_linear_section
    rw [E.cohomologyClass_eq_mk s hs, hochschildBimoduleCohomology.mk_eq_zero_iff,
      ← TwistedSqZeroExt.exists_section_iff]
    rintro ⟨σ, hσ⟩
    exact ⟨(E.twistedEquiv s hs).toAlgHom.comp σ, fun a ↦ by simp [hs, hσ]⟩
  · rintro ⟨s, hs⟩
    have hs' (a : A) : E.π (s.toLinearMap a) = a := hs a
    have h : E.sectionCochain s.toLinearMap hs' = 0 :=
      (E.sectionCochain_eq_iff _ hs').2 fun a b ↦ by simp
    rw [E.cohomologyClass_eq_mk s.toLinearMap hs', hochschildBimoduleCohomology.mk_eq_zero_iff,
      coe_sectionCocycle, h]
    exact zero_mem _

/-- The trivial square-zero extension has class zero. -/
@[simp]
theorem cohomologyClass_trivial : (trivial R A M).cohomologyClass = 0 :=
  (cohomologyClass_eq_zero_iff _).2 ⟨TrivSqZeroExt.inlAlgHom R A M, TrivSqZeroExt.fst_inl M⟩

/-- **Two linearly split square-zero extensions have the same class in `HH²(A, M)` exactly when
they are isomorphic**, compatibly with the projections to `A` and the inclusions of `M`. -/
theorem cohomologyClass_eq_cohomologyClass_iff {E F : LinearlySplitSqZeroExt.{w} R A M} :
    E.cohomologyClass = F.cohomologyClass ↔ Nonempty (E ⟶ F) := by
  obtain ⟨s, hs⟩ := E.exists_linear_section
  constructor
  · obtain ⟨t, ht⟩ := F.exists_linear_section
    rw [E.cohomologyClass_eq_mk s hs, F.cohomologyClass_eq_mk t ht,
      hochschildBimoduleCohomology.mk_eq_mk_iff, ← TwistedSqZeroExt.exists_algEquiv_iff]
    rintro ⟨e, hfst, hinr⟩
    have hι (m : M) : (E.twistedEquiv s hs).symm (E.ι m) = TwistedSqZeroExt.inr _ m := by
      rw [AlgEquiv.symm_apply_eq]
      simp
    exact ⟨⟨((E.twistedEquiv s hs).symm.trans (e.trans (F.twistedEquiv t ht))).toAlgHom,
      fun x ↦ by simp [ht, hfst], fun m ↦ by simp [hι, hinr]⟩⟩
  · rintro ⟨f⟩
    -- The image under `f` of a section of `E` is a section of `F` with the same cocycle.
    have ht (a : A) : F.π ((f.toAlgHom.toLinearMap ∘ₗ s) a) = a := by simp [hs]
    rw [E.cohomologyClass_eq_mk s hs, F.cohomologyClass_eq_mk _ ht]
    refine congrArg _ (Subtype.ext ((F.sectionCochain_eq_iff _ ht).2 fun a b ↦ ?_).symm)
    rw [coe_sectionCocycle, ← f.toAlgHom_ι, ι_sectionCochain]
    simp

/-- Every class in `HH²(A, M)` is the class of an extension. -/
theorem cohomologyClass_surjective : Function.Surjective
    (cohomologyClass : LinearlySplitSqZeroExt.{max v t} R A M →
      hochschildBimoduleCohomology R A M 2) := fun c ↦
  let ⟨φ, hφ⟩ := hochschildBimoduleCohomology.mk_surjective R A M 2 c
  ⟨ofCocycle φ, by rw [cohomologyClass_ofCocycle, hφ]⟩

variable (R A M) in
/-- **`HH²(A, M)` classifies the linearly split square-zero extensions of `A` by `M`**: sending an
extension to its class is a bijection from the isomorphism classes of extensions, whose algebras
lie in the universe of `A` and `M`, to `HH²(A, M)`. -/
def equivHochschildBimoduleCohomology :
    Quotient (isIsomorphicSetoid (LinearlySplitSqZeroExt.{max v t} R A M)) ≃
      hochschildBimoduleCohomology R A M 2 :=
  (Quotient.congrRight fun _ _ ↦ Groupoid.isIsomorphic_iff_nonempty_hom.trans
    cohomologyClass_eq_cohomologyClass_iff.symm).trans
    (Setoid.quotientKerEquivOfSurjective cohomologyClass cohomologyClass_surjective)

@[simp]
theorem equivHochschildBimoduleCohomology_mk (E : LinearlySplitSqZeroExt.{max v t} R A M) :
    equivHochschildBimoduleCohomology R A M (Quotient.mk _ E) = E.cohomologyClass :=
  (rfl)

/-- The isomorphism class of extensions with the class of a cocycle `φ` is that of `A ⊕_φ M`. -/
@[simp]
theorem equivHochschildBimoduleCohomology_symm_mk (φ : hochschildBimoduleCocycles R A M 2) :
    (equivHochschildBimoduleCohomology R A M).symm (hochschildBimoduleCohomology.mk R A M 2 φ) =
      Quotient.mk _ (ofCocycle φ) := by
  rw [Equiv.symm_apply_eq, equivHochschildBimoduleCohomology_mk, cohomologyClass_ofCocycle]

/-- The class `0` corresponds to the trivial extension `TrivSqZeroExt A M`. -/
@[simp]
theorem equivHochschildBimoduleCohomology_symm_zero :
    (equivHochschildBimoduleCohomology R A M).symm 0 = Quotient.mk _ (trivial R A M) := by
  rw [Equiv.symm_apply_eq, equivHochschildBimoduleCohomology_mk, cohomologyClass_trivial]

end Cohomology

end LinearlySplitSqZeroExt

end TauCeti
