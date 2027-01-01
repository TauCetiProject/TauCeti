/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.RatAddCircle
public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.RepresentationTheory.Rep.Tensor.Invariant
import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Trivial representations: short exact sequences, elements and algebras

Equipping a module with the trivial action of a monoid `G` is a functor
`Rep.trivialFunctor k G : ModuleCat k ⥤ Rep k G`. It is additive, and linear when `k` is
commutative. It carries a short exact sequence of `k`-modules to a short exact sequence of trivial
representations, because exactness, injectivity and surjectivity in `Rep k G` are tested on
underlying modules.

Two cases are recorded. The first is the sequence `0 → ℤ → ℚ → ℚ/ℤ → 0` with `ℚ/ℤ` realized as the
rational circle `AddCircle (1 : ℚ)`. With trivial action of a group `G`, its connecting maps in
group cohomology send a character `G → ℚ/ℤ` to a class in `H²(G, ℤ)`. The second is the Bockstein
sequence `0 → ℤ/n → ℤ/n² → ℤ/n → 0` of multiplication by `n` and reduction modulo `n`, for
`n ≠ 0`, whose connecting maps in Tate cohomology are the Bockstein operations
(`TauCeti.TateCohomology.bockstein`).

An element `a` of a `k`-module `A` with trivial action gives the morphism `r ↦ r • a` from the
trivial representation `k` to `A` (`Rep.trivialToSpanSingleton`).

For a commutative ring `k` and a `k`-algebra `R` on which `G` acts trivially, multiplication
`R ⊗ R → R` and the algebra map `k → R` are morphisms of trivial representations
(`Rep.trivialMul`, `Rep.trivialAlgebraMap`). Multiplication is associative, and commutative when
`R` is; multiplying by the image of a scalar is a unitor of the monoidal category `Rep k G`; and
for a group `G`, tensoring with the invariant `1 ∈ R` is a two-sided unit of multiplication.

## Main definitions

* `Rep.ratAddCircleShortComplex`: the short complex `ℤ → ℚ → ℚ/ℤ` of trivial integral
  representations of `G`.
* `Rep.bocksteinShortComplex`: the short complex `ℤ/n → ℤ/n² → ℤ/n` of trivial integral
  representations of `G`.
* `Rep.trivialToSpanSingleton`: the morphism `k ⟶ A`, `r ↦ r • a`, of trivial representations.
* `Rep.trivialMul`: multiplication `R ⊗ R ⟶ R` as a morphism of trivial representations.
* `Rep.trivialAlgebraMap`: the algebra map `k ⟶ R` as a morphism of trivial representations.

## Main results

* `Rep.shortExact_map_trivialFunctor`: the trivial-action functor preserves short exactness.
* `Rep.ratAddCircleShortComplex_shortExact`: `0 → ℤ → ℚ → ℚ/ℤ → 0` is short exact as a sequence of
  trivial representations.
* `Rep.ratAddCircleShortComplex_f_hom_apply`, `Rep.ratAddCircleShortComplex_g_hom_apply`: its maps
  are the inclusion of the integers and reduction modulo `1`.
* `Rep.bocksteinShortComplex_shortExact`: for `n ≠ 0`, `0 → ℤ/n → ℤ/n² → ℤ/n → 0` is short exact
  as a sequence of trivial representations.
* `Rep.bocksteinShortComplex_f_hom_apply`, `Rep.bocksteinShortComplex_g_hom_apply`: its maps are
  multiplication by `n` and reduction modulo `n`.
* `Rep.trivialToSpanSingleton_comp_trivialFunctor_map`: the morphism `r ↦ r • a` is
  compatible with linear maps.
* `Rep.whiskerRight_trivialMul_trivialMul`, `Rep.braiding_hom_trivialMul`: multiplication is
  associative, and commutative for commutative `R`.
* `Rep.whiskerLeft_trivialAlgebraMap_trivialMul`, `Rep.whiskerRight_trivialAlgebraMap_trivialMul`:
  multiplying by the image of a scalar is the scalar action.
* `Rep.tensorInvariant_one_trivialMul`, `Rep.tensorInvariant_one_braiding_trivialMul`: tensoring
  with the invariant `1` is a two-sided unit of multiplication.
* `Rep.tensorInvariant_one_leftUnitor`: tensoring a scalar with `1` and applying the left unitor
  is the algebra map.
-/

public noncomputable section

universe w u v

open CategoryTheory

namespace Rep

variable {k : Type u} [Ring k] {G : Type v} [Monoid G]

/-- The trivial-action functor is additive. -/
instance : (trivialFunctor.{w} k G).Additive where

/-- The trivial-action functor over a commutative ring is linear. -/
instance {k : Type u} [CommRing k] : (trivialFunctor.{w} k G).Linear k where

/-- The trivial-action functor carries a short exact sequence of modules to a short exact sequence
of trivial representations. -/
theorem shortExact_map_trivialFunctor {S : ShortComplex (ModuleCat.{w} k)} (hS : S.ShortExact) :
    (S.map (trivialFunctor k G)).ShortExact :=
  -- the forgetful functor to `ModuleCat k` is faithful and sends the mapped complex back to `S`
  -- definitionally, so short exactness is reflected from `hS`
  ShortExact.reflects_shortExact_of_faithful (forget₂ (Rep k G) (ModuleCat k)) hS

variable (G)

-- The objects are stated as `Rep.trivial` and the definition is reducible, so that the connecting
-- maps of this sequence are syntactically maps out of and into `Rep.trivial`, where Mathlib's
-- lemmas about trivial coefficients (`groupCohomology.H1IsoOfIsTrivial`, ...) apply. It is
-- definitionally the image of `ModuleCat.ratAddCircleShortComplex` under `trivialFunctor`.
/-- The short complex `ℤ → ℚ → ℚ/ℤ` of trivial integral representations of `G`, with `ℚ/ℤ` the
rational circle `AddCircle (1 : ℚ)`: the inclusion of the integers followed by reduction
modulo `1`. -/
abbrev ratAddCircleShortComplex : ShortComplex (Rep ℤ G) where
  X₁ := Rep.trivial ℤ G ℤ
  X₂ := Rep.trivial ℤ G ℚ
  X₃ := Rep.trivial ℤ G (AddCircle (1 : ℚ))
  f := (trivialFunctor ℤ G).map ModuleCat.ratAddCircleShortComplex.f
  g := (trivialFunctor ℤ G).map ModuleCat.ratAddCircleShortComplex.g
  zero := (ModuleCat.ratAddCircleShortComplex.map (trivialFunctor ℤ G)).zero

/-- The sequence `0 → ℤ → ℚ → ℚ/ℤ → 0` of trivial integral representations is short exact. -/
theorem ratAddCircleShortComplex_shortExact : (ratAddCircleShortComplex G).ShortExact :=
  shortExact_map_trivialFunctor ModuleCat.ratAddCircleShortComplex_shortExact

-- Not `@[simp]`: `simp` already evaluates both maps through `Rep.trivialFunctor_map_hom` and
-- `ModuleCat.hom_ofHom`, so the `simpNF` linter rejects these as simp lemmas.
/-- The first map of `ℤ → ℚ → ℚ/ℤ` is the inclusion of the integers. -/
theorem ratAddCircleShortComplex_f_hom_apply (n : ℤ) :
    (ratAddCircleShortComplex G).f.hom n = (n : ℚ) :=
  rfl

/-- The second map of `ℤ → ℚ → ℚ/ℤ` is reduction modulo `1`. -/
theorem ratAddCircleShortComplex_g_hom_apply (q : ℚ) :
    (ratAddCircleShortComplex G).g.hom q = (q : AddCircle (1 : ℚ)) :=
  rfl

section Bockstein

variable (n : ℕ)

-- The objects are stated as `Rep.trivial` and the definition is reducible, so that the Bockstein
-- maps are syntactically maps out of and into the trivial representation `ℤ/n`.
/-- The Bockstein short complex `ℤ/n → ℤ/n² → ℤ/n` of trivial integral representations of `G`:
multiplication by `n` followed by reduction modulo `n`. -/
abbrev bocksteinShortComplex : ShortComplex (Rep ℤ G) where
  X₁ := Rep.trivial ℤ G (ZMod n)
  X₂ := Rep.trivial ℤ G (ZMod (n * n))
  X₃ := Rep.trivial ℤ G (ZMod n)
  f := (trivialFunctor ℤ G).map (ModuleCat.ofHom (ZMod.mulCastHom n rfl).toIntLinearMap)
  g := (trivialFunctor ℤ G).map
    (ModuleCat.ofHom (ZMod.castHom (Dvd.intro_left n rfl) (ZMod n)).toAddMonoidHom.toIntLinearMap)
  zero := by
    ext x
    exact ZMod.castHom_mulCastHom n rfl x

/-- For `n ≠ 0`, the sequence `0 → ℤ/n → ℤ/n² → ℤ/n → 0` of trivial representations is short
exact. -/
theorem bocksteinShortComplex_shortExact [NeZero n] : (bocksteinShortComplex G n).ShortExact :=
  -- it is the image under `trivialFunctor` of the sequence of abelian groups
  shortExact_map_trivialFunctor (S := ShortComplex.mk
      (ModuleCat.ofHom (ZMod.mulCastHom n rfl).toIntLinearMap)
      (ModuleCat.ofHom (ZMod.castHom (Dvd.intro_left n rfl) (ZMod n)).toAddMonoidHom.toIntLinearMap)
      (by ext x; exact ZMod.castHom_mulCastHom n rfl x))
    (ModuleCat.shortComplex_shortExact _ (ZMod.exact_mulCastHom_castHom n rfl)
      (ZMod.mulCastHom_injective n rfl (NeZero.ne n))
      (ZMod.castHom_surjective (Dvd.intro_left n rfl)))

-- Not `@[simp]`: `simp` already evaluates both maps through `Rep.trivialFunctor_map_hom` and
-- `ModuleCat.hom_ofHom`.
/-- The first map of `ℤ/n → ℤ/n² → ℤ/n` is multiplication by `n`. -/
theorem bocksteinShortComplex_f_hom_apply (x : ZMod n) :
    (bocksteinShortComplex G n).f.hom x = ZMod.mulCastHom n rfl x :=
  rfl

/-- The second map of `ℤ/n → ℤ/n² → ℤ/n` is reduction modulo `n`. -/
theorem bocksteinShortComplex_g_hom_apply (y : ZMod (n * n)) :
    (bocksteinShortComplex G n).g.hom y = ZMod.castHom (Dvd.intro_left n rfl) (ZMod n) y :=
  rfl

end Bockstein

section SpanSingleton

variable {A B : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

-- The definition is reducible, so that the lemmas about the image of a morphism of modules under
-- `trivialFunctor` apply to it.
/-- The morphism of trivial representations `k ⟶ A` given by `r ↦ r • a`. -/
abbrev trivialToSpanSingleton (a : A) : trivial k G k ⟶ trivial k G A :=
  (trivialFunctor k G).map (ModuleCat.ofHom (LinearMap.toSpanSingleton k A a))

-- Not `@[simp]`: `simp` already evaluates the map through `Rep.trivialFunctor_map_hom` and
-- `ModuleCat.hom_ofHom`.
/-- `Rep.trivialToSpanSingleton` sends `r` to `r • a`. -/
theorem trivialToSpanSingleton_hom_apply (a : A) (r : k) :
    (trivialToSpanSingleton G a).hom r = r • a :=
  rfl

/-- The morphism `r ↦ r • a` followed by `f` is the morphism `r ↦ r • f a`. -/
theorem trivialToSpanSingleton_comp_trivialFunctor_map (f : A →ₗ[k] B) (a : A) :
    trivialToSpanSingleton G a ≫ (trivialFunctor k G).map (ModuleCat.ofHom f) =
      trivialToSpanSingleton G (f a) := by
  symm
  rw [trivialToSpanSingleton, ← LinearMap.comp_toSpanSingleton, ModuleCat.ofHom_comp,
    Functor.map_comp]

end SpanSingleton

end Rep

/-! ### A `k`-algebra with the trivial action -/

namespace Rep

open MonoidalCategory

section Monoid

variable (k : Type u) (G : Type v) [CommRing k] [Monoid G] (R : Type u) [Ring R] [Algebra k R]

/-- Multiplication `R ⊗ R ⟶ R` of a `k`-algebra `R`, as a morphism of trivial representations. -/
def trivialMul : trivial k G R ⊗ trivial k G R ⟶ trivial k G R :=
  ofHom <| (LinearMap.mul' k R).intertwiningMap_of_isIntertwiningMap _ _ fun _ x ↦
    congrArg (LinearMap.mul' k R) (LinearMap.congr_fun TensorProduct.map_id x)

variable {k G R}

-- The left-hand side is stated through `dsimp%`, since `simp` reduces the carriers of the tensor
-- product of representations before it looks a term up.
/-- `Rep.trivialMul` multiplies the two factors of an elementary tensor. -/
@[simp]
theorem trivialMul_hom_tmul (a b : R) :
    (dsimp% ((trivialMul k G R).hom (a ⊗ₜ[k] b))) = a * b :=
  LinearMap.mul'_apply

variable (k G R)

/-- Multiplication is associative: multiplying the first two factors and then the third is
multiplying the last two factors and then the first. -/
@[reassoc]
theorem whiskerRight_trivialMul_trivialMul :
    trivialMul k G R ▷ trivial k G R ≫ trivialMul k G R =
      (α_ _ _ _).hom ≫ trivial k G R ◁ trivialMul k G R ≫ trivialMul k G R := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul x c =>
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [mul_assoc]
    | add x y hx hy => simp_all [TensorProduct.add_tmul]
  | add x y hx hy => simp_all

/-- Multiplication is commutative when `R` is: exchanging the two factors does not change the
product. -/
@[reassoc (attr := simp)]
theorem braiding_hom_trivialMul (R : Type u) [CommRing R] [Algebra k R] :
    (β_ (trivial k G R) (trivial k G R)).hom ≫ trivialMul k G R = trivialMul k G R := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp_all

/-- The algebra map `k → R`, as a morphism `k ⟶ R` of trivial representations. -/
def trivialAlgebraMap : trivial k G k ⟶ trivial k G R :=
  (trivialFunctor k G).map (ModuleCat.ofHom (Algebra.linearMap k R))

variable {k G R} in
/-- `Rep.trivialAlgebraMap` is the algebra map. -/
@[simp]
theorem trivialAlgebraMap_hom_apply (c : k) :
    (dsimp% ((trivialAlgebraMap k G R).hom c)) = algebraMap k R c := by
  simp [trivialAlgebraMap]

/-- Multiplying on the right by the image of a scalar is the scalar action: the right unitor. -/
theorem whiskerLeft_trivialAlgebraMap_trivialMul :
    trivial k G R ◁ trivialAlgebraMap k G R ≫ trivialMul k G R = (ρ_ (trivial k G R)).hom := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul a c => simp [Algebra.smul_def, Algebra.commutes]
  | add x y hx hy => simp_all

/-- Multiplying on the left by the image of a scalar is the scalar action: the left unitor. -/
theorem whiskerRight_trivialAlgebraMap_trivialMul :
    trivialAlgebraMap k G R ▷ trivial k G R ≫ trivialMul k G R = (λ_ (trivial k G R)).hom := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul c a => simp [Algebra.smul_def]
  | add x y hx hy => simp_all

end Monoid

section Group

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

end Group

end Rep
