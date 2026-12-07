/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# An algebra with the trivial action as a representation

Let `k` be a commutative ring, `G` a monoid and `R` a `k`-algebra, on which `G` acts trivially.
Multiplication `R ⊗ R → R` and the algebra map `k → R` are morphisms of trivial representations
(`Rep.trivialMul`, `Rep.trivialAlgebraMap`). Multiplication is associative, and commutative when
`R` is; multiplying by the image of a scalar is the scalar action, that is, a unitor of the
monoidal category `Rep k G`.

## Main definitions

* `Rep.trivialMul`: multiplication `R ⊗ R ⟶ R` as a morphism of trivial representations.
* `Rep.trivialAlgebraMap`: the algebra map `k ⟶ R` as a morphism of trivial representations.

## Main results

* `Rep.whiskerRight_trivialMul_trivialMul`: multiplication is associative.
* `Rep.braiding_hom_trivialMul`: multiplication is commutative for commutative `R`.
* `Rep.whiskerLeft_trivialAlgebraMap_trivialMul`, `Rep.whiskerRight_trivialAlgebraMap_trivialMul`:
  multiplying by the image of a scalar is the scalar action.
-/

public noncomputable section

universe u v

open CategoryTheory MonoidalCategory

namespace Rep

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

end Rep
