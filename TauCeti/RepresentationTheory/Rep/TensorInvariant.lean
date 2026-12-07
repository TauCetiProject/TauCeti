/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
public import TauCeti.RepresentationTheory.Rep.TrivialAlgebra

/-!
# Tensoring a representation with an invariant

For an invariant `y` of a representation `N`, this file constructs the morphism of
representations `M ⟶ M ⊗ N` that sends `m` to `m ⊗ₜ y`. It also records its additivity,
linearity, naturality in both representations, and compatibility with the associator and
braiding, as well as restriction along arbitrary homomorphisms of groups.

For a `k`-algebra `R` with the trivial action, tensoring with the invariant `1 ∈ R` is a two-sided
unit of multiplication (`Rep.tensorInvariant_one_trivialMul`,
`Rep.tensorInvariant_one_braiding_trivialMul`), and tensoring a scalar with `1` followed by the
left unitor is the algebra map (`Rep.tensorInvariant_one_leftUnitor`).
-/

public noncomputable section

universe u v w

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- For an invariant `y` of the representation `N`, the morphism of representations
`M ⟶ M ⊗ N`, `m ↦ m ⊗ₜ y`. -/
def tensorInvariant (M : Rep k G) {N : Rep k G} (y : N.ρ.invariants) : M ⟶ M ⊗ N :=
  Rep.ofHom <| ((TensorProduct.mk k M.V N.V).flip y).intertwiningMap_of_isIntertwiningMap
    (ρ := M.ρ) (σ := (M ⊗ N).ρ) fun g m ↦ by
      simp [Representation.tprod_apply, y.property g]

-- `simp` rewrites the carrier `(M ⊗ N).V` to `M.V ⊗[k] N.V` in the implicit arguments of the
-- left-hand side before it looks a term up, so the left-hand side is stated in that form through
-- `dsimp%`, as in #8315.
/-- The morphism `m ↦ m ⊗ₜ y` evaluated at `m`. -/
@[simp]
theorem tensorInvariant_hom_apply (M : Rep k G) {N : Rep k G} (y : N.ρ.invariants) (m : M.V) :
    (dsimp% ((tensorInvariant M y).hom m)) = m ⊗ₜ[k] (y : N.V) :=
  (rfl)

/-- Restricting the map `m ↦ m ⊗ y` along a homomorphism of groups gives the map defined by
the restricted invariant. -/
@[simp]
theorem resMap_tensorInvariant (M N : Rep k G) {H : Type w} [Group H] (f : H →* G)
    (y : N.ρ.invariants) :
    Rep.resMap f (tensorInvariant M y) =
      tensorInvariant (N := Rep.res f N) (Rep.res f M)
        ((Submodule.inclusion (N.ρ.invariants_le_invariants_comp f)) y) := by
  ext m
  simp only [resMap_hom_toLinearMap]
  exact (tensorInvariant_hom_apply M y m).trans
    (tensorInvariant_hom_apply (N := Rep.res f N) (Rep.res f M)
      ((Submodule.inclusion (N.ρ.invariants_le_invariants_comp f)) y) m).symm

variable (M : Rep k G) {N : Rep k G}

/-- `m ↦ m ⊗ 0` is the zero morphism. -/
@[simp]
theorem tensorInvariant_zero : tensorInvariant M (0 : N.ρ.invariants) = 0 := by
  ext m
  simp

/-- `m ↦ m ⊗ y` is additive in `y`. -/
@[simp]
theorem tensorInvariant_add (y z : N.ρ.invariants) :
    tensorInvariant M (y + z) = tensorInvariant M y + tensorInvariant M z := by
  ext m
  simp [Rep.add_hom, TensorProduct.tmul_add]

/-- `m ↦ m ⊗ y` is `k`-linear in `y`. -/
@[simp]
theorem tensorInvariant_smul (c : k) (y : N.ρ.invariants) :
    tensorInvariant M (c • y) = c • tensorInvariant M y := by
  ext m
  simp [Rep.smul_hom]

/-- `m ↦ m ⊗ y` is natural in `M`. -/
@[reassoc]
theorem hom_comp_tensorInvariant {M' : Rep k G} (f : M ⟶ M') (y : N.ρ.invariants) :
    f ≫ tensorInvariant M' y = tensorInvariant M y ≫ f ▷ N := by
  ext m
  simp

/-- After braiding, tensoring with an invariant is natural in the other factor. -/
@[reassoc]
theorem hom_comp_tensorInvariant_braiding {M' : Rep k G} (f : M ⟶ M')
    {P : Rep k G} (x : P.ρ.invariants) :
    f ≫ tensorInvariant M' x ≫ (β_ M' P).hom =
      tensorInvariant M x ≫ (β_ M P).hom ≫ P ◁ f := by
  rw [← Category.assoc, hom_comp_tensorInvariant, Category.assoc,
    BraidedCategory.braiding_naturality_left]

/-- `m ↦ m ⊗ y` is natural in `N`: composing with `M ◁ g` gives `m ↦ m ⊗ g y`. -/
theorem tensorInvariant_comp_whiskerLeft {N' : Rep k G} (g : N ⟶ N') (y : N.ρ.invariants)
    (y' : N'.ρ.invariants) (hy : g.hom y = y') :
    tensorInvariant M y ≫ M ◁ g = tensorInvariant M y' := by
  ext m
  simp [hy]

/-- Tensoring `M ⊗ N` with an invariant and then reassociating is tensoring the second factor
`N` with that invariant. -/
@[reassoc]
theorem tensorInvariant_comp_associator (N : Rep k G) {P : Rep k G}
    (z : P.ρ.invariants) :
    tensorInvariant (M ⊗ N) z ≫ (α_ M N P).hom = M ◁ tensorInvariant N z := by
  ext m
  induction m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n =>
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
      Rep.hom_hom_associator, Rep.hom_whiskerLeft]
    rw [tensorInvariant_hom_apply, Representation.IntertwiningMap.lTensor_apply,
      tensorInvariant_hom_apply]
    exact Representation.TensorProduct.assoc_apply M.ρ N.ρ P.ρ m n z

/-- Tensoring `M` with an invariant of `N`, tensoring the result on the right by `P`, and
reassociating puts that invariant between the two original factors. -/
@[reassoc]
theorem tensorInvariant_whiskerRight_comp_associator (P : Rep k G)
    (y : N.ρ.invariants) :
    (tensorInvariant M y ▷ P) ≫ (α_ M N P).hom =
      M ◁ (tensorInvariant P y ≫ (β_ P N).hom) := by
  ext v
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m p =>
    simp [Rep.hom_comp, Rep.hom_hom_associator, Rep.hom_braiding]

end Rep

namespace TauCeti.Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G] {M N : _root_.Rep k G}

/-- Braiding the tensor of a vector with an invariant puts the invariant first. -/
theorem tensorInvariant_braiding_hom_apply (x : M.ρ.invariants) (y : N.V) :
    (((_root_.Rep.tensorInvariant N x) ≫ (β_ N M).hom).hom y) =
      (x : M.V) ⊗ₜ[k] y := by
  simp [_root_.Rep.hom_braiding]

-- As for `Rep.tensorInvariant_hom_apply`, the left-hand side is stated through `dsimp%` in the form
-- `simp` reaches after unfolding the composite, so that the lemma fires.
/-- Tensoring a scalar of the trivial representation with an invariant `x`, braiding, and applying
the right unitor sends `c` to `c • x`. -/
@[simp]
theorem tensorInvariant_braiding_rightUnitor_hom_apply (x : M.ρ.invariants) (c : k) :
    (dsimp% ((_root_.Rep.tensorInvariant (_root_.Rep.trivial k G k) x ≫ (β_ _ M).hom ≫
      (ρ_ M).hom).hom c)) = c • (x : M.V) := by
  have h := tensorInvariant_braiding_hom_apply (N := _root_.Rep.trivial k G k) x c
  simp only [_root_.Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    _root_.Rep.hom_braiding, Representation.Equiv.coe_toIntertwiningMap] at h
  simp [h]

end TauCeti.Rep

namespace Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- Tensoring with the invariant `1` of the trivial representation, then braiding and applying
the left unitor, is the identity. -/
@[simp]
theorem tensorInvariant_one_braiding_leftUnitor (M : Rep k G) :
    tensorInvariant M (⟨1, by simp [Representation.invariants]⟩ :
      (Rep.trivial k G k).ρ.invariants) ≫
      (β_ M (Rep.trivial k G k)).hom ≫ (λ_ M).hom = 𝟙 M := by
  have h : tensorInvariant M (⟨1, by simp [Representation.invariants]⟩ :
      (Rep.trivial k G k).ρ.invariants) = (ρ_ M).inv := by
    ext x
    rw [Rep.hom_inv_rightUnitor]
    exact tensorInvariant_hom_apply M _ x
  rw [h]
  -- `braiding_leftUnitor` is stated for the monoidal unit. Mathlib's `Rep` monoidal instance
  -- defines that unit as `Rep.trivial k G k`; `change` checks precisely this definitional equality.
  change (ρ_ M).inv ≫ (β_ M (𝟙_ (Rep k G))).hom ≫ (λ_ M).hom = 𝟙 M
  rw [braiding_leftUnitor, Iso.inv_hom_id]

/-- Restricting `y ↦ x ⊗ₜ y` along a monoid homomorphism gives the same map for the restricted
representations, tensoring with `x` viewed as an invariant of the restriction. -/
theorem resMap_tensorInvariant_braiding {M : Rep k G} (N : Rep k G) {H : Type w} [Group H]
    (f : H →* G) (x : M.ρ.invariants) (x' : (Rep.res f M).ρ.invariants) (hx : (x' : M.V) = x) :
    Rep.resMap f (tensorInvariant N x ≫ (β_ N M).hom) =
      tensorInvariant (Rep.res f N) x' ≫ (β_ (Rep.res f N) (Rep.res f M)).hom := by
  ext y
  simp only [resMap_hom_toLinearMap]
  exact (TauCeti.Rep.tensorInvariant_braiding_hom_apply x y).trans
    ((congrArg (· ⊗ₜ[k] y) hx.symm).trans
      (TauCeti.Rep.tensorInvariant_braiding_hom_apply x' y).symm)

end Rep

namespace Rep

section TrivialAlgebra

variable (k : Type u) (G : Type v) [CommRing k] [Group G] (R : Type u) [Ring R] [Algebra k R]

variable {k G R} in
/-- Precomposing a morphism `f` out of `M ⊗ R` with `m ↦ m ⊗ 1` evaluates `f` at `m ⊗ 1`. -/
private theorem tensorInvariant_one_comp_hom_apply {M P : Rep k G} (f : M ⊗ trivial k G R ⟶ P)
    (m : M) :
    (tensorInvariant M (⟨1, fun _ ↦ rfl⟩ : (trivial k G R).ρ.invariants) ≫ f).hom m =
      f.hom (m ⊗ₜ[k] (1 : R)) :=
  congrArg f.hom (tensorInvariant_hom_apply M _ m)

/-- `1` is a right unit of multiplication: tensoring on the right with the invariant `1` and then
multiplying is the identity. -/
@[reassoc (attr := simp)]
theorem tensorInvariant_one_trivialMul :
    tensorInvariant (trivial k G R) (⟨1, fun _ ↦ rfl⟩ : (trivial k G R).ρ.invariants) ≫
      trivialMul k G R = 𝟙 _ := by
  ext a
  exact (tensorInvariant_one_comp_hom_apply (trivialMul k G R) a).trans (by simp)

/-- `1` is a left unit of multiplication: tensoring on the left with the invariant `1` and then
multiplying is the identity. -/
@[reassoc (attr := simp)]
theorem tensorInvariant_one_braiding_trivialMul :
    tensorInvariant (trivial k G R) (⟨1, fun _ ↦ rfl⟩ : (trivial k G R).ρ.invariants) ≫
      (β_ _ _).hom ≫ trivialMul k G R = 𝟙 _ := by
  ext a
  exact (tensorInvariant_one_comp_hom_apply ((β_ _ _).hom ≫ trivialMul k G R) a).trans
    (by simp)

/-- Tensoring a scalar with `1 ∈ R` and multiplying out the left unitor is the algebra map. -/
@[reassoc (attr := simp)]
theorem tensorInvariant_one_leftUnitor :
    tensorInvariant (trivial k G k) (⟨1, fun _ ↦ rfl⟩ : (trivial k G R).ρ.invariants) ≫
      (λ_ (trivial k G R)).hom = trivialAlgebraMap k G R := by
  rw [← whiskerRight_trivialAlgebraMap_trivialMul, ← Category.assoc,
    ← hom_comp_tensorInvariant, Category.assoc, tensorInvariant_one_trivialMul, Category.comp_id]

end TrivialAlgebra

end Rep
