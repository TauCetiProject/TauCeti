/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.Flat.CompletelyFlat
public import TauCeti.RingTheory.Prismatic.Hom
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.RingTheory.Flat.FaithfullyFlat.Reduction
import TauCeti.RingTheory.Ideal.Operations

/-!
# Flat maps of prisms

A map of prisms `f : (A, I) → (B, J)` is *flat*, resp. *faithfully flat* (Bhatt and Scholze,
Definition 3.2 (3)), when `B`, as an `A`-module through `f`, is `(p, I)`-completely flat, resp.
`(p, I)`-completely faithfully flat: its derived reduction modulo `(p, I)` is a flat, resp.
faithfully flat, `A/(p, I)`-module in degree zero (`TauCeti.DerivedDeRham.IsCompletelyFlatModule`).

A map whose underlying ring homomorphism is flat, resp. faithfully flat, is flat, resp. faithfully
flat, as a map of prisms. In particular the identity map of a prism is faithfully flat, and so is
every map of prisms whose ring homomorphism is bijective.

Since `(p, I)` lies in the Jacobson radical of `A`, a flat map of prisms is faithfully flat exactly
when every maximal ideal of `A` generates a proper ideal of `B`.

## Main definitions

* `TauCeti.Prism.Hom.module`: the target ring of a map of prisms as a module over the source.
* `TauCeti.Prism.Hom.moduleIso`: this module is the target algebra, if the underlying ring
  homomorphism is the structure map of an algebra.
* `TauCeti.Prism.Hom.IsFlat`, `TauCeti.Prism.Hom.IsFaithfullyFlat`: flat and faithfully flat maps
  of prisms.

## Main results

* `TauCeti.Prism.Hom.isDerivedComplete_module`: the target is derived `(p, I)`-complete over `A`.
* `TauCeti.Prism.Hom.isFlat_iff_of_toRingHom_eq_algebraMap`,
  `TauCeti.Prism.Hom.isFaithfullyFlat_iff_of_toRingHom_eq_algebraMap`: flatness in terms of the
  target algebra.
* `TauCeti.Prism.Hom.IsFaithfullyFlat.isFlat`: faithfully flat maps are flat.
* `TauCeti.Prism.Hom.isFlat_of_flat`, `TauCeti.Prism.Hom.isFaithfullyFlat_of_faithfullyFlat`:
  flatness of the underlying ring homomorphism suffices.
* `TauCeti.Prism.Hom.isFaithfullyFlat_of_bijective`, `TauCeti.Prism.Hom.isFaithfullyFlat_id`:
  bijective maps, and identities, are faithfully flat.
* `TauCeti.Prism.Hom.isFaithfullyFlat_iff_forall_isMaximal`: the criterion by maximal ideals.
* `TauCeti.Prism.Hom.IsFaithfullyFlat.map_ne_top`: a faithfully flat map sends proper ideals to
  proper ideals.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2.
-/

public section

universe u

namespace TauCeti.Prism.Hom

open DerivedDeRham

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B] [DeltaRing p A]
  [DeltaRing p B] {P : Prism p A} {Q : Prism p B}

/-- The target ring `B` of a map of prisms `f : (A, I) → (B, J)`, as an `A`-module through `f`. -/
noncomputable abbrev module (f : Hom P Q) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars f.toRingHom).obj (ModuleCat.of B B)

section Algebra

variable [Algebra A B]

/-- If a map of prisms `f` has the structure map of the `A`-algebra `B` as its underlying ring
homomorphism, the target of `f` as a module over the source is the `A`-module `B`. -/
noncomputable def moduleIso (f : Hom P Q) (h : f.toRingHom = algebraMap A B) :
    f.module ≅ .of A B :=
  (ModuleCat.restrictScalarsCongr h).app (.of B B) ≪≫
    ModuleCat.restrictScalarsAlgebraMapIso (R := A) (S := B) B

/-- `moduleIso` is the identity on elements. -/
@[simp]
theorem moduleIso_hom_apply (f : Hom P Q) (h : f.toRingHom = algebraMap A B) (b : B) :
    (f.moduleIso h).hom b = b :=
  -- both factors of `moduleIso` are the identity on elements
  (ModuleCat.comp_apply _ _ _).trans <|
    (congrArg (ModuleCat.restrictScalarsAlgebraMapIso (R := A) (S := B) B).hom
      (ModuleCat.restrictScalarsCongr_hom_app h (.of B B) b)).trans
      (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := A) (S := B) B b)

/-- The inverse of `moduleIso` is the identity on elements. -/
@[simp]
theorem moduleIso_inv_apply (f : Hom P Q) (h : f.toRingHom = algebraMap A B) (b : B) :
    (f.moduleIso h).inv b = b :=
  -- both factors of `moduleIso` are the identity on elements
  (ModuleCat.comp_apply _ _ _).trans <|
    (congrArg ((ModuleCat.restrictScalarsCongr h).inv.app (.of B B))
      (ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (R := A) (S := B) B b)).trans
      (ModuleCat.restrictScalarsCongr_inv_app h (.of B B) b)

end Algebra

/-- The target of a map of prisms `(A, I) → (B, J)` is derived `(p, I)`-complete as an
`A`-module. -/
theorem isDerivedComplete_module (f : Hom P Q) :
    IsDerivedComplete (Ideal.span {(p : A)} ⊔ P.ideal) f.module := by
  let := f.toRingHom.toAlgebra
  have h : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B := by
    rw [RingHom.algebraMap_toAlgebra, f.map_ideal_eq]
    exact Q.isDerivedComplete
  exact ((isDerivedComplete_span_natCast_sup_map_iff p).1 h).of_linearEquiv
    (f.moduleIso (RingHom.algebraMap_toAlgebra f.toRingHom).symm).toLinearEquiv.symm

/-- A map of prisms `f : (A, I) → (B, J)` is **flat** (Bhatt and Scholze, Definition 3.2 (3)) when
`B` is a `(p, I)`-completely flat `A`-module through `f`. -/
def IsFlat (f : Hom P Q) : Prop :=
  IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) f.module

/-- A map of prisms `f : (A, I) → (B, J)` is **faithfully flat** (Bhatt and Scholze,
Definition 3.2 (3)) when `B` is a `(p, I)`-completely faithfully flat `A`-module through `f`. -/
def IsFaithfullyFlat (f : Hom P Q) : Prop :=
  IsCompletelyFaithfullyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) f.module

theorem isFlat_iff (f : Hom P Q) :
    f.IsFlat ↔ IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) f.module :=
  Iff.rfl

theorem isFaithfullyFlat_iff (f : Hom P Q) :
    f.IsFaithfullyFlat ↔
      IsCompletelyFaithfullyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) f.module :=
  Iff.rfl

section Algebra

variable [Algebra A B]

/-- A map of prisms whose underlying ring homomorphism is the structure map of an `A`-algebra `B` is
flat exactly when `B` is `(p, I)`-completely flat over `A`. -/
theorem isFlat_iff_of_toRingHom_eq_algebraMap (f : Hom P Q) (h : f.toRingHom = algebraMap A B) :
    f.IsFlat ↔ IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (.of A B) :=
  ⟨fun hf ↦ (f.isFlat_iff.1 hf).of_iso (f.moduleIso h),
    fun hB ↦ f.isFlat_iff.2 (hB.of_iso (f.moduleIso h).symm)⟩

/-- A map of prisms whose underlying ring homomorphism is the structure map of an `A`-algebra `B` is
faithfully flat exactly when `B` is `(p, I)`-completely faithfully flat over `A`. -/
theorem isFaithfullyFlat_iff_of_toRingHom_eq_algebraMap (f : Hom P Q)
    (h : f.toRingHom = algebraMap A B) :
    f.IsFaithfullyFlat ↔
      IsCompletelyFaithfullyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (.of A B) :=
  ⟨fun hf ↦ (f.isFaithfullyFlat_iff.1 hf).of_iso (f.moduleIso h),
    fun hB ↦ f.isFaithfullyFlat_iff.2 (hB.of_iso (f.moduleIso h).symm)⟩

end Algebra

/-- `B` is flat as an `A`-module through a map of prisms `f` exactly when the underlying ring
homomorphism is flat. This holds by `Iff.rfl`: the module structure that
`ModuleCat.restrictScalars` puts on `B` is `Module.compHom B f`, which is definitionally the module
structure of `f.toRingHom.toAlgebra` used in `RingHom.Flat`. -/
theorem flat_module_iff (f : Hom P Q) : Module.Flat A f.module ↔ f.toRingHom.Flat :=
  Iff.rfl

/-- `B` is faithfully flat as an `A`-module through a map of prisms `f` exactly when the
underlying ring homomorphism is faithfully flat. As for `flat_module_iff`, this holds by `Iff.rfl`
because the two module structures on `B` agree definitionally. -/
theorem faithfullyFlat_module_iff (f : Hom P Q) :
    Module.FaithfullyFlat A f.module ↔ f.toRingHom.FaithfullyFlat :=
  Iff.rfl

/-- A faithfully flat map of prisms is flat. -/
theorem IsFaithfullyFlat.isFlat {f : Hom P Q} (hf : f.IsFaithfullyFlat) : f.IsFlat :=
  IsCompletelyFaithfullyFlatModule.isCompletelyFlatModule hf

/-- A map of prisms whose underlying ring homomorphism is flat is flat. -/
theorem isFlat_of_flat (f : Hom P Q) (hf : f.toRingHom.Flat) : f.IsFlat := by
  have := (flat_module_iff f).2 hf
  exact isCompletelyFlatModule_of_flat f.module

/-- A map of prisms whose underlying ring homomorphism is faithfully flat is faithfully flat. -/
theorem isFaithfullyFlat_of_faithfullyFlat (f : Hom P Q) (hf : f.toRingHom.FaithfullyFlat) :
    f.IsFaithfullyFlat := by
  have := (faithfullyFlat_module_iff f).2 hf
  exact isCompletelyFaithfullyFlatModule_of_faithfullyFlat f.module

/-- A map of prisms whose underlying ring homomorphism is bijective is faithfully flat. -/
theorem isFaithfullyFlat_of_bijective (f : Hom P Q) (hf : Function.Bijective f) :
    f.IsFaithfullyFlat :=
  f.isFaithfullyFlat_of_faithfullyFlat (RingHom.FaithfullyFlat.of_bijective hf)

/-- The identity map of a prism is faithfully flat. -/
theorem isFaithfullyFlat_id (P : Prism p A) : (Hom.id P).IsFaithfullyFlat :=
  (Hom.id P).isFaithfullyFlat_of_bijective (coe_id P ▸ Function.bijective_id)

/-- The identity map of a prism is flat. -/
theorem isFlat_id (P : Prism p A) : (Hom.id P).IsFlat :=
  (isFaithfullyFlat_id P).isFlat

/-- For a map of prisms `f : (A, I) → (B, J)` and an ideal `𝔪` of `A`, one has `𝔪 B = B` as
`A`-modules exactly when `𝔪` generates the unit ideal of `B`. -/
theorem smul_top_module_eq_top_iff (f : Hom P Q) (𝔪 : Ideal A) :
    𝔪 • (⊤ : Submodule A f.module) = ⊤ ↔ 𝔪.map f.toRingHom = ⊤ := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let e := (f.moduleIso (RingHom.algebraMap_toAlgebra f.toRingHom).symm).toLinearEquiv
  have he : 𝔪 • (⊤ : Submodule A f.module) = ⊤ ↔ 𝔪 • (⊤ : Submodule A B) = ⊤ :=
    ⟨𝔪.smul_top_eq_top_of_surjective e.toLinearMap e.surjective,
      𝔪.smul_top_eq_top_of_surjective e.symm.toLinearMap e.symm.surjective⟩
  rw [he, Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff,
    RingHom.algebraMap_toAlgebra]

/-- A map of prisms `(A, I) → (B, J)` is faithfully flat exactly when it is flat and every maximal
ideal of `A` generates a proper ideal of `B`. -/
theorem isFaithfullyFlat_iff_forall_isMaximal {f : Hom P Q} : f.IsFaithfullyFlat ↔
    f.IsFlat ∧ ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → 𝔪.map f.toRingHom ≠ ⊤ := by
  rw [isFaithfullyFlat_iff, isCompletelyFaithfullyFlatModule_iff, ← isFlat_iff]
  refine and_congr_right fun hflat ↦ ?_
  rw [Module.faithfullyFlat_quotient_tensorProduct_iff_of_le_jacobson
      P.isDerivedComplete.le_jacobson,
    and_iff_right (isCompletelyFlatModule_iff.1 (f.isFlat_iff.1 hflat)).2]
  simp only [ne_eq, smul_top_module_eq_top_iff]

/-- A faithfully flat map of prisms `(A, I) → (B, J)` takes every proper ideal of `A` to a
proper ideal of `B`: if `𝔞 ≠ A`, then `𝔞 B ≠ B`. -/
theorem IsFaithfullyFlat.map_ne_top {f : Hom P Q} (hf : f.IsFaithfullyFlat) {𝔞 : Ideal A}
    (h𝔞 : 𝔞 ≠ ⊤) : 𝔞.map f.toRingHom ≠ ⊤ := by
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal 𝔞 h𝔞
  exact ne_top_of_le_ne_top ((isFaithfullyFlat_iff_forall_isMaximal.1 hf).2 𝔪 h𝔪)
    (Ideal.map_mono hle)

end TauCeti.Prism.Hom
