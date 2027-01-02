/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal
public import TauCeti.CategoryTheory.Action.EssentiallySmall
public import TauCeti.CategoryTheory.Exact.Monoidal
public import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# Representations on finitely generated projective modules

Let `k` be a ring and `G` a monoid. The `k`-linear representations of `G` whose underlying
`k`-module is finitely generated and projective form a full subcategory of `Rep k G`, closed under
extensions. It inherits from the abelian category `Rep k G` an exact structure, whose conflations
are the equivariant sequences that are short exact as sequences of modules. The sequences of
underlying modules split, as their last terms are projective, but an equivariant splitting need not
exist. So this exact structure is in general not the split one. It is the structure used to define
the exact representation ring of `G` over `k`.

If `k` is commutative, the subcategory is also closed under tensor products and contains the
trivial representation `k`. Its tensor product is biexact, because the underlying modules are flat.
A representation in the subcategory need not be a projective object of `Rep k G`.

## Main definitions

* `Rep.isFiniteProjective k G`: the property of having a finitely generated projective underlying
  module.
* `Rep.finiteProjective ρ`: a representation `ρ` on a finitely generated projective module, as an
  object of the full subcategory.
* `Rep.finiteProjectiveIso e`: the isomorphism of such objects given by an equivalence `e` of
  representations.
* `Rep.finiteProjectiveExactStructure k G`: the exact structure.

## Main results

* `Rep.finiteProjectiveExactStructure_conflation_iff`: the conflations are the sequences of
  representations that are short exact; `Rep.finiteProjectiveExactStructure_conflation_iff_exact`
  expresses this by the underlying linear maps.
* `Rep.conflation_finiteProjective`: a short exact sequence of representations on finitely generated
  projective modules gives a conflation.
* `Rep.finiteProjectiveExactStructure_isMonoidal`: the tensor product is biexact.
* `Rep.essentiallySmall_isFiniteProjective`: the subcategory is essentially small.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter II, Exercise 4.2.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti

universe u v

namespace Rep

section Ring

variable (k : Type u) [Ring k] (G : Type v) [Monoid G]

/-- The property of a representation that its underlying module is finitely generated and
projective. -/
def isFiniteProjective : ObjectProperty (Rep.{u} k G) :=
  (finiteProjectiveModules k).inverseImage (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))

variable {k G} in
/-- A representation has the property `Rep.isFiniteProjective` when its underlying module is
finitely generated and projective. -/
@[simp]
theorem isFiniteProjective_iff {V : Rep.{u} k G} :
    isFiniteProjective k G V ↔ Module.Finite k V ∧ Module.Projective k V :=
  finiteProjectiveModules_iff

instance (V : (isFiniteProjective k G).FullSubcategory) : Module.Finite k V.obj :=
  (isFiniteProjective_iff.1 V.property).1

instance (V : (isFiniteProjective k G).FullSubcategory) : Module.Projective k V.obj :=
  (isFiniteProjective_iff.1 V.property).2

/-! ### Closure properties -/

instance : (isFiniteProjective k G).IsStableUnderRetracts where
  of_retract h hW := ObjectProperty.prop_of_retract (finiteProjectiveModules k) (h.map _) hW

instance : (isFiniteProjective k G).ContainsZero where
  exists_zero := ⟨Rep.trivial k G PUnit, (isZero_iff _).2 inferInstance,
    isFiniteProjective_iff.2 ⟨inferInstance, inferInstance⟩⟩

instance : (isFiniteProjective k G).IsClosedUnderExtensions := by
  unfold isFiniteProjective
  infer_instance

instance : (isFiniteProjective k G).IsClosedUnderBinaryProducts := by
  unfold isFiniteProjective
  rw [ObjectProperty.IsClosedUnderBinaryProducts]
  infer_instance

/-- The underlying finitely generated projective module of a representation, with the action of `G`
on it. -/
private def finiteProjectiveToAction :
    (isFiniteProjective k G).FullSubcategory ⥤ Action (finiteProjectiveModules k).FullSubcategory G
    where
  obj V := ⟨⟨ModuleCat.of k V.obj, V.property⟩,
    { toFun g := .of (ObjectProperty.homMk (ModuleCat.ofHom (V.obj.ρ g)))
      map_one' := by ext; simp
      map_mul' g h := by ext; simp }⟩
  map f := ⟨ObjectProperty.homMk ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map f.hom), fun g ↦
    ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      hom_comm_apply f.hom g x⟩

/-- Representations on finitely generated projective modules form an essentially small category. -/
instance essentiallySmall_isFiniteProjective :
    EssentiallySmall.{max u v} (isFiniteProjective k G).FullSubcategory := by
  have : (finiteProjectiveToAction k G).Faithful := ⟨fun {V W f g} h ↦ by
    ext x
    exact congr(($h).hom.hom.hom x)⟩
  have : (finiteProjectiveToAction k G).Full := ⟨fun {V W} f ↦
    ⟨ObjectProperty.homMk (ofHom ⟨f.hom.hom.hom, fun g ↦ LinearMap.ext fun x ↦
      congr(($(f.comm g)).hom.hom x)⟩), rfl⟩⟩
  have := CategoryTheory.Action.essentiallySmall.{_, v, _, u}
    (V := (finiteProjectiveModules k).FullSubcategory) G
  exact essentiallySmall_of_fully_faithful (finiteProjectiveToAction k G)

/-! ### Objects and isomorphisms from representations -/

section Objects

variable {k G} {V W : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [Module.Projective k V] [AddCommGroup W] [Module k W] [Module.Finite k W] [Module.Projective k W]

/-- A representation on a finitely generated projective module, as an object of the category of such
representations. -/
abbrev finiteProjective (ρ : Representation k G V) : (isFiniteProjective k G).FullSubcategory :=
  ⟨Rep.of ρ, isFiniteProjective_iff.2 ⟨inferInstance, inferInstance⟩⟩

/-- Equivalent representations on finitely generated projective modules are isomorphic objects. -/
def finiteProjectiveIso {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    finiteProjective ρ ≅ finiteProjective σ :=
  (isFiniteProjective k G).isoMk (Rep.mkIso e)

end Objects

/-! ### The exact structure -/

/-- The exact structure on representations with finitely generated projective underlying module
induced from the abelian category of all representations. -/
def finiteProjectiveExactStructure : ExactStructure (isFiniteProjective k G).FullSubcategory :=
  (ExactStructure.abelian (Rep.{u} k G)).fullSubcategory _
    ((ExactStructure.isExtensionClosed_abelian_iff _).mpr inferInstance)

variable {k G}

/-- A sequence of representations on finitely generated projective modules is a conflation precisely
when it is a short exact sequence of representations. -/
theorem finiteProjectiveExactStructure_conflation_iff
    {S : ShortComplex (isFiniteProjective k G).FullSubcategory} :
    (finiteProjectiveExactStructure k G).Conflation S ↔
      (S.map (isFiniteProjective k G).ι).ShortExact := by
  rw [finiteProjectiveExactStructure, ExactStructure.fullSubcategory_conflation_iff,
    ExactStructure.abelian_conflation]

/-- A sequence of representations on finitely generated projective modules is a conflation precisely
when its underlying linear maps form a short exact sequence. -/
theorem finiteProjectiveExactStructure_conflation_iff_exact
    {S : ShortComplex (isFiniteProjective k G).FullSubcategory} :
    (finiteProjectiveExactStructure k G).Conflation S ↔
      Function.Injective S.f.hom.hom ∧ Function.Exact S.f.hom.hom S.g.hom.hom ∧
        Function.Surjective S.g.hom.hom := by
  rw [finiteProjectiveExactStructure_conflation_iff]
  exact ⟨fun h ↦ ⟨(mono_iff_injective _).1 h.mono_f, (exact_iff_function_exact _).1 h.exact,
    (epi_iff_surjective _).1 h.epi_g⟩, fun h ↦
      { exact := (exact_iff_function_exact _).2 h.2.1
        mono_f := (mono_iff_injective _).2 h.1
        epi_g := (epi_iff_surjective _).2 h.2.2 }⟩

/-- A short exact sequence of representations on finitely generated projective modules, given by
intertwining maps, is a conflation. -/
theorem conflation_finiteProjective {V₁ V₂ V₃ : Type u}
    [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁] [Module.Projective k V₁]
    [AddCommGroup V₂] [Module k V₂] [Module.Finite k V₂] [Module.Projective k V₂]
    [AddCommGroup V₃] [Module k V₃] [Module.Finite k V₃] [Module.Projective k V₃]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} {ρ₃ : Representation k G V₃}
    (f : ρ₁.IntertwiningMap ρ₂) (g : ρ₂.IntertwiningMap ρ₃) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (finiteProjectiveExactStructure k G).Conflation
      (ShortComplex.mk (X₁ := finiteProjective ρ₁) (X₂ := finiteProjective ρ₂)
        (X₃ := finiteProjective ρ₃)
        (ObjectProperty.homMk (ofHom f)) (ObjectProperty.homMk (ofHom g))
        (by ext x; exact hfg.apply_apply_eq_zero x)) :=
  finiteProjectiveExactStructure_conflation_iff_exact.2 ⟨hf, hfg, hg⟩

end Ring

/-! ### Tensor products -/

section CommRing

variable {k : Type u} [CommRing k] {G : Type v} [Monoid G]

instance : (isFiniteProjective k G).IsMonoidal where
  prop_unit := isFiniteProjective_iff.2
    ⟨inferInstanceAs (Module.Finite k k), inferInstanceAs (Module.Projective k k)⟩
  prop_tensor V W hV hW := by
    obtain ⟨_, _⟩ := isFiniteProjective_iff.1 hV
    obtain ⟨_, _⟩ := isFiniteProjective_iff.1 hW
    exact isFiniteProjective_iff.2 ⟨inferInstanceAs (Module.Finite k (TensorProduct k V W)),
      inferInstanceAs (Module.Projective k (TensorProduct k V W))⟩

/-- The tensor product of representations on finitely generated projective modules is biexact. -/
instance finiteProjectiveExactStructure_isMonoidal :
    (finiteProjectiveExactStructure k G).IsMonoidal where
  isConflationExact_tensorLeft X := ⟨fun {_} hS ↦
    finiteProjectiveExactStructure_conflation_iff.2 <|
      shortExact_map_tensorLeft_of_flat (finiteProjectiveExactStructure_conflation_iff.1 hS) X.obj⟩
  isConflationExact_tensorRight X := ⟨fun {_} hS ↦
    finiteProjectiveExactStructure_conflation_iff.2 <|
      shortExact_map_tensorRight_of_flat (finiteProjectiveExactStructure_conflation_iff.1 hS) X.obj⟩

end CommRing

end Rep
