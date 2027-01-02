/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Trivial

/-!
# Continuous sections of variable-rank vector bundles

The continuous sections of a variable-rank vector bundle `A` over `X`, given by a bundle atlas, form
a module `TauCeti.FiniteRankAtlas.Section A` over the ring `C(X, 𝕜)` of continuous functions, and a
bundle morphism acts on sections by a `C(X, 𝕜)`-linear map. This is the section functor
`TauCeti.FiniteRankAtlas.sectionFunctor`, from bundles over `X` to `C(X, 𝕜)`-modules.

The sections of the trivial bundle of rank `n` are free on the `n` constant coordinate sections, and
a morphism out of that bundle is the same thing as an `n`-tuple of sections of the target. It
follows that taking sections is bijective on the morphisms out of a trivial bundle. No compactness
is used here.

For a bundle with one fixed model fibre, presented by a Mathlib `VectorBundle`, the module of
continuous sections is `TauCeti.ContinuousSection`.

## Main definitions

* `TauCeti.FiniteRankAtlas.Section`: the continuous sections of a bundle atlas, with their
  `C(X, 𝕜)`-module structure and the compatible `𝕜`-module structure.
* `TauCeti.FiniteRankAtlas.Section.map`: the action of a bundle morphism on sections.
* `TauCeti.FiniteRankAtlas.sectionFunctor`: the section functor to `ModuleCat C(X, 𝕜)`.
* `TauCeti.FiniteRankAtlas.trivialConstSectionEquiv`: the sections of the trivial bundle of rank `n`
  are the `n`-tuples of continuous functions, with basis
  `TauCeti.FiniteRankAtlas.trivialConstSectionBasis`.
* `TauCeti.FiniteRankAtlas.trivialConstHomEquivSection`: morphisms out of the trivial bundle of rank
  `n` are `n`-tuples of sections.

## Main results

* `TauCeti.FiniteRankAtlas.sectionFunctor_map_bijective_trivial`: the section functor is bijective
  on morphisms out of a trivial bundle of constant rank.

## References

* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264–277.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.4.
-/

public section

open Bundle CategoryTheory

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-- A continuous section of a variable-rank bundle atlas `A`: a choice of a vector in every fibre
which is continuous as a map to the reconstructed total space. -/
structure Section (A : FiniteRankAtlas 𝕜 X) where
  /-- The value of the section in each fibre. -/
  toFun (x : X) : A.Fiber x
  /-- The section is continuous into the total space. -/
  continuous_toFun : Continuous fun x ↦ (⟨x, toFun x⟩ : TotalSpace Unit A.Fiber)

namespace Section

variable {A D C : FiniteRankAtlas 𝕜 X}

instance : DFunLike A.Section X A.Fiber where
  coe := toFun
  coe_injective s t h := by cases s; cases t; congr

/-- A section is continuous as a map to the total space. -/
protected theorem continuous (s : A.Section) :
    Continuous fun x ↦ (⟨x, s x⟩ : TotalSpace Unit A.Fiber) :=
  s.continuous_toFun

@[ext] theorem ext {s t : A.Section} (h : ∀ x, s x = t x) : s = t :=
  DFunLike.ext _ _ h

@[simp] theorem coe_mk (s : ∀ x, A.Fiber x) (hs) : ⇑(mk s hs : A.Section) = s := (rfl)

/-! ### The module of sections -/

-- The zero, negation and integer-multiple instances are given separately so that the additive group
-- structure is pulled back from the pointwise one along the coercion to functions.
instance : Zero A.Section := ⟨0, A.continuous_zeroSection⟩

instance : Add A.Section := ⟨fun s t ↦ ⟨s + t, A.continuous_add s.continuous t.continuous⟩⟩

instance : SMul C(X, 𝕜) A.Section :=
  ⟨fun c s ↦ ⟨fun x ↦ c x • s x, A.continuous_smul c.continuous s.continuous⟩⟩

@[simp] theorem coe_zero : ⇑(0 : A.Section) = 0 := (rfl)

@[simp] theorem coe_add (s t : A.Section) : ⇑(s + t) = s + t := (rfl)

@[simp] theorem continuousMap_smul_apply (c : C(X, 𝕜)) (s : A.Section) (x : X) :
    (c • s) x = c x • s x := (rfl)

instance : Neg A.Section where
  neg s := ⟨-s, by simpa using ((-1 : C(X, 𝕜)) • s).continuous⟩

@[simp] theorem coe_neg (s : A.Section) : ⇑(-s) = -s := (rfl)

instance : Sub A.Section where
  sub s t := ⟨s - t, by simpa [sub_eq_add_neg] using (s + -t).continuous⟩

instance : SMul ℕ A.Section where
  smul n s := ⟨n • ⇑s, by simpa [Nat.cast_smul_eq_nsmul] using ((n : C(X, 𝕜)) • s).continuous⟩

instance : SMul ℤ A.Section where
  smul n s := ⟨n • ⇑s, by simpa [Int.cast_smul_eq_zsmul] using ((n : C(X, 𝕜)) • s).continuous⟩

@[simp] theorem coe_sub (s t : A.Section) : ⇑(s - t) = s - t := (rfl)

@[simp] theorem coe_nsmul (n : ℕ) (s : A.Section) : ⇑(n • s) = n • ⇑s := (rfl)

@[simp] theorem coe_zsmul (n : ℤ) (s : A.Section) : ⇑(n • s) = n • ⇑s := (rfl)

instance : AddCommGroup A.Section :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun s n ↦ coe_nsmul n s) fun s n ↦ coe_zsmul n s

/-- Continuous sections form a module over the continuous functions on the base, with the pointwise
action. -/
instance : Module C(X, 𝕜) A.Section where
  one_smul s := by ext; simp
  mul_smul c d s := by ext; simp [mul_assoc]
  smul_zero c := by ext; simp
  smul_add c s t := by ext; simp [mul_add]
  add_smul c d s := by ext; simp [add_mul]
  zero_smul s := by ext; simp

instance : SMul 𝕜 A.Section :=
  ⟨fun c s ↦ ⟨c • ⇑s, A.continuous_smul continuous_const s.continuous⟩⟩

@[simp] theorem coe_smul (c : 𝕜) (s : A.Section) : ⇑(c • s) = c • ⇑s := (rfl)

/-- Continuous sections form a vector space over the scalars, with the pointwise action. -/
instance : Module 𝕜 A.Section :=
  DFunLike.coe_injective.module 𝕜 ⟨⟨_, coe_zero⟩, coe_add⟩ coe_smul

/-- The action of the scalars is the action of the constant functions. -/
instance : IsScalarTower 𝕜 C(X, 𝕜) A.Section where
  smul_assoc c f s := by ext; simp [mul_assoc]

variable (A) in
/-- Evaluation of sections at a point, as a linear map. -/
def evalₗ (x : X) : A.Section →ₗ[𝕜] A.Fiber x where
  toFun s := s x
  map_add' := by simp
  map_smul' := by simp

@[simp] theorem evalₗ_apply (x : X) (s : A.Section) : evalₗ A x s = s x := (rfl)

@[simp] theorem sum_apply {ι : Type*} (I : Finset ι) (s : ι → A.Section) (x : X) :
    (∑ i ∈ I, s i) x = ∑ i ∈ I, s i x :=
  map_sum (evalₗ A x) s I

/-! ### Functoriality -/

/-- A bundle morphism acts on continuous sections, linearly over the continuous functions. -/
def map (f : A ⟶ D) : A.Section →ₗ[C(X, 𝕜)] D.Section where
  toFun s := ⟨fun x ↦ f.fiberMap x (s x), f.continuous_totalSpaceMap.comp s.continuous⟩
  map_add' s t := by ext; simp
  map_smul' c s := by ext; simp

@[simp] theorem map_apply (f : A ⟶ D) (s : A.Section) (x : X) :
    map f s x = f.fiberMap x (s x) := (rfl)

@[simp] theorem map_id : map (𝟙 A) = LinearMap.id := by ext; simp

theorem map_comp (f : A ⟶ D) (g : D ⟶ C) : map (f ≫ g) = map g ∘ₗ map f := by ext; simp

/-- The two ways round a commutative square of bundle morphisms act in the same way on sections. -/
theorem map_map_of_comp_eq_comp {D' : FiniteRankAtlas 𝕜 X} {f : A ⟶ D} {g : D ⟶ C} {f' : A ⟶ D'}
    {g' : D' ⟶ C} (h : f ≫ g = f' ≫ g') (s : A.Section) :
    map g (map f s) = map g' (map f' s) := by
  rw [← LinearMap.comp_apply, ← map_comp, h, map_comp, LinearMap.comp_apply]

/-- The action of an isomorphism of bundles on sections is undone by that of its inverse. -/
@[simp]
theorem map_inv_map_hom (e : A ≅ D) (s : A.Section) : map e.inv (map e.hom s) = s := by
  rw [← LinearMap.comp_apply, ← map_comp, e.hom_inv_id, map_id, LinearMap.id_apply]

/-- The action of the inverse of an isomorphism of bundles on sections is undone by that of the
isomorphism. -/
@[simp]
theorem map_hom_map_inv (e : A ≅ D) (s : D.Section) : map e.hom (map e.inv s) = s :=
  map_inv_map_hom e.symm s

@[simp] theorem map_add (f g : A ⟶ D) : map (f + g) = map f + map g := by ext; simp

end Section

variable (𝕜 X) in
/-- The section functor, sending a variable-rank bundle over `X` to the `C(X, 𝕜)`-module of its
continuous sections. -/
@[expose, simps obj map]
def sectionFunctor : FiniteRankAtlas 𝕜 X ⥤ ModuleCat.{max u v} C(X, 𝕜) where
  obj A := ModuleCat.of C(X, 𝕜) A.Section
  map f := ModuleCat.ofHom (Section.map f)
  map_comp f g := by rw [Section.map_comp, ModuleCat.ofHom_comp]

instance : (sectionFunctor 𝕜 X).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (Section.map_add f g)

/-! ### Trivial bundles of constant rank -/

/-- The sections of the trivial bundle of rank `n` are the `n`-tuples of continuous functions. -/
def trivialConstSectionEquiv (n : ℕ) :
    (trivial 𝕜 X (.const X n)).Section ≃ₗ[C(X, 𝕜)] (Fin n → C(X, 𝕜)) where
  toFun s i := ⟨fun x ↦ s x i,
    (continuous_apply i).comp (continuous_mk_trivial_const_iff.1 s.continuous).2⟩
  invFun c := ⟨fun x i ↦ c i x,
    continuous_mk_trivial_const_iff.2 ⟨continuous_id, continuous_pi fun i ↦ (c i).continuous⟩⟩
  map_add' s t := funext fun i ↦ ContinuousMap.ext fun x ↦ Pi.add_apply (s x) (t x) i
  map_smul' c s := funext fun i ↦ ContinuousMap.ext fun x ↦ Pi.smul_apply (c x) (s x) i
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem trivialConstSectionEquiv_apply_apply {n : ℕ}
    (s : (trivial 𝕜 X (.const X n)).Section) (i : Fin n) (x : X) :
    trivialConstSectionEquiv n s i x = s x i := (rfl)

@[simp] theorem trivialConstSectionEquiv_symm_apply_apply {n : ℕ} (c : Fin n → C(X, 𝕜)) (x : X)
    (i : Fin n) : (trivialConstSectionEquiv n).symm c x i = c i x := (rfl)

variable (𝕜 X) in
/-- The constant coordinate sections form a basis of the sections of a trivial bundle of constant
rank. -/
noncomputable def trivialConstSectionBasis (n : ℕ) :
    Module.Basis (Fin n) C(X, 𝕜) (trivial 𝕜 X (.const X n)).Section :=
  .ofEquivFun (trivialConstSectionEquiv n)

@[simp] theorem trivialConstSectionBasis_apply {n : ℕ} (i : Fin n) (x : X) :
    trivialConstSectionBasis 𝕜 X n i x = (Pi.single i 1 : Fin n → 𝕜) := by
  refine funext fun j : Fin n ↦ ?_
  rw [trivialConstSectionBasis, Module.Basis.coe_ofEquivFun,
    trivialConstSectionEquiv_symm_apply_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp] theorem equivFun_trivialConstSectionBasis (n : ℕ) :
    (trivialConstSectionBasis 𝕜 X n).equivFun = trivialConstSectionEquiv n :=
  Module.Basis.equivFun_ofEquivFun _

instance (n : ℕ) : Module.Finite C(X, 𝕜) (trivial 𝕜 X (.const X n)).Section :=
  .of_basis (trivialConstSectionBasis 𝕜 X n)

instance (n : ℕ) : Module.Free C(X, 𝕜) (trivial 𝕜 X (.const X n)).Section :=
  .of_basis (trivialConstSectionBasis 𝕜 X n)

/-- The morphism `v ↦ v i • s x` out of the trivial bundle of rank `n` determined by a coordinate
`i` and a section `s` of the target. -/
private def coordSMul {n : ℕ} {D : FiniteRankAtlas 𝕜 X} (i : Fin n) (s : D.Section) :
    trivial 𝕜 X (.const X n) ⟶ D where
  fiberMap x := (LinearMap.proj i : (Fin n → 𝕜) →ₗ[𝕜] 𝕜).smulRight (s x)
  continuous_totalSpaceMap := D.continuous_smul
    ((continuous_apply i).comp (continuous_mk_trivial_const_iff.1 continuous_id).2)
    (s.continuous.comp (continuous_proj _))

private theorem fiberMap_sum_coordSMul {n : ℕ} {D : FiniteRankAtlas 𝕜 X} (s : Fin n → D.Section)
    (x : X) (v : Fin n → 𝕜) :
    (∑ i, coordSMul i (s i)).fiberMap x v = ∑ i, v i • s i x := by
  rw [fiberMap_sum]
  -- The value of `coordSMul i s` at `v` is `v i • s x` by definition.
  exact LinearMap.sum_apply _ _ _

private theorem fiberMap_sum_coordSMul_single {n : ℕ} {D : FiniteRankAtlas 𝕜 X}
    (s : Fin n → D.Section) (x : X) (j : Fin n) :
    (∑ i, coordSMul i (s i)).fiberMap x (Pi.single j 1 : Fin n → 𝕜) = s j x := by
  rw [fiberMap_sum_coordSMul, Fintype.sum_single_smul, one_smul]

/-- Morphisms from the trivial bundle of rank `n` to `D` are the `n`-tuples of sections of `D`: a
morphism corresponds to the images of the constant coordinate sections. -/
noncomputable def trivialConstHomEquivSection (n : ℕ) (D : FiniteRankAtlas 𝕜 X) :
    (trivial 𝕜 X (.const X n) ⟶ D) ≃+ (Fin n → D.Section) where
  toFun f i := Section.map f (trivialConstSectionBasis 𝕜 X n i)
  invFun s := ∑ i, coordSMul i (s i)
  left_inv f := hom_ext fun x ↦ (Pi.basisFun 𝕜 (Fin n)).ext fun j ↦ by
    rw [Pi.basisFun_apply]
    exact (fiberMap_sum_coordSMul_single _ x j).trans
      (congrArg (f.fiberMap x) (trivialConstSectionBasis_apply j x))
  right_inv s := funext fun j ↦ Section.ext fun x ↦ by
    rw [Section.map_apply, trivialConstSectionBasis_apply, fiberMap_sum_coordSMul_single]
  map_add' f g := by simp [funext_iff]

@[simp] theorem trivialConstHomEquivSection_apply {n : ℕ} {D : FiniteRankAtlas 𝕜 X}
    (f : trivial 𝕜 X (.const X n) ⟶ D) (i : Fin n) :
    trivialConstHomEquivSection n D f i = Section.map f (trivialConstSectionBasis 𝕜 X n i) :=
  (rfl)

/-- The morphism determined by a tuple `s` of sections is `v ↦ ∑ i, v i • s i x` in the fibre at
`x`. -/
@[simp] theorem fiberMap_trivialConstHomEquivSection_symm {n : ℕ} {D : FiniteRankAtlas 𝕜 X}
    (s : Fin n → D.Section) (x : X) (v : Fin n → 𝕜) :
    ((trivialConstHomEquivSection n D).symm s).fiberMap x v = ∑ i, v i • s i x :=
  fiberMap_sum_coordSMul s x v

/-- The section functor is bijective on the morphisms out of a trivial bundle of constant rank. -/
theorem sectionFunctor_map_bijective_trivial (n : ℕ) (D : FiniteRankAtlas 𝕜 X) :
    Function.Bijective ((sectionFunctor 𝕜 X).map : (trivial 𝕜 X (.const X n) ⟶ D) → _) := by
  let b := trivialConstSectionBasis 𝕜 X n
  refine ⟨fun f g h ↦ (trivialConstHomEquivSection n D).injective <| funext fun i ↦
    congr($(h).hom (b i)), fun φ ↦ ⟨(trivialConstHomEquivSection n D).symm fun i ↦ φ.hom (b i), ?_⟩⟩
  refine ModuleCat.hom_ext (b.ext fun i ↦ ?_)
  exact congr_fun ((trivialConstHomEquivSection n D).apply_symm_apply fun i ↦ φ.hom (b i)) i

end TauCeti.FiniteRankAtlas
