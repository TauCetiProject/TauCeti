/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Mat
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.KacMoody
public import TauCeti.RepresentationTheory.KLR.BraidPolynomial
public import TauCeti.RingTheory.MvPolynomial.OrderedEval

/-!
# Generating diagrams and relations for the Kac–Moody 2-category

A Kac–Moody family specifies the objects, raising and lowering 1-morphisms, and generating
dots, crossings, units and counits in a bicategory. We give the two sides of the quiver Hecke
and triangle relations and the matrices of 2-morphisms to be inverted.

The products of 1-morphisms in Lean are diagrammatic, so the right strand in Brundan's
notation is applied first.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §4.1.3.
* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350, Definition 1.1.
-/

public section

universe w w₁ v₁ u₁ u uX

namespace TauCeti.TwoKacMoody

open CategoryTheory Bicategory

variable {I : Type u} {X : Type uX} [AddCommGroup X] {A : SymmetrizableDatum I}

/-- A **Kac–Moody family** in a bicategory `C` specifies objects indexed by weights,
`1`-morphisms `Eᵢ1_x` and `Fᵢ1_x`, and `2`-morphisms of the types of the generating dots,
crossings, units and counits. -/
@[ext]
structure Family (D : KacMoodyRootDatum A X) (C : Type u₁) [Bicategory.{w₁, v₁} C] where
  /-- The object of weight `x`. -/
  obj : X → C
  /-- The `1`-morphism `Eᵢ1_x : x → y`, for `y = x + αᵢ`. -/
  E (i : I) {x y : X} (h : x + D.root i = y) : obj x ⟶ obj y
  /-- The `1`-morphism `Fᵢ1_y : y → x`, for `x = y - αᵢ`. -/
  F (i : I) {x y : X} (h : x + D.root i = y) : obj y ⟶ obj x
  /-- The dot `Eᵢ1_x ⟶ Eᵢ1_x`. -/
  dot (i : I) {x y : X} (h : x + D.root i = y) : E i h ⟶ E i h
  /-- The crossing `EᵢEⱼ1_x ⟶ EⱼEᵢ1_x`. -/
  crossing {i j : I} {x y y' z : X} (hj : x + D.root j = y) (hi : y + D.root i = z)
    (hi' : x + D.root i = y') (hj' : y' + D.root j = z) :
    E j hj ≫ E i hi ⟶ E i hi' ≫ E j hj'
  /-- The unit `1_x ⟶ FᵢEᵢ1_x`. -/
  unit (i : I) {x y : X} (h : x + D.root i = y) : 𝟙 (obj x) ⟶ E i h ≫ F i h
  /-- The counit `EᵢFᵢ1_y ⟶ 1_y`. -/
  counit (i : I) {x y : X} (h : x + D.root i = y) : F i h ≫ E i h ⟶ 𝟙 (obj y)

namespace Family

variable {D : KacMoodyRootDatum A X} {C : Type u₁} [Bicategory.{w₁, v₁} C] (G : Family D C)

/-- The crossing of the two leftmost of three strands, `EᵢEⱼEₗ1_x ⟶ EⱼEᵢEₗ1_x`. -/
def crossingLeft {i j l : I} {x x' y y' z : X} (hl : x + D.root l = x') (hj : x' + D.root j = y)
    (hi : y + D.root i = z) (hi' : x' + D.root i = y') (hj' : y' + D.root j = z) :
    (G.E l hl ≫ G.E j hj) ≫ G.E i hi ⟶ (G.E l hl ≫ G.E i hi') ≫ G.E j hj' :=
  (α_ _ _ _).hom ≫ G.E l hl ◁ G.crossing hj hi hi' hj' ≫ (α_ _ _ _).inv

/-- The defining formula for `crossingLeft`. -/
theorem crossingLeft_def {i j l : I} {x x' y y' z : X} (hl : x + D.root l = x')
    (hj : x' + D.root j = y) (hi : y + D.root i = z) (hi' : x' + D.root i = y')
    (hj' : y' + D.root j = z) :
    G.crossingLeft hl hj hi hi' hj' =
      (α_ _ _ _).hom ≫ G.E l hl ◁ G.crossing hj hi hi' hj' ≫ (α_ _ _ _).inv := by
  unfold crossingLeft
  rfl

/-- The sideways crossing `σ : EⱼFᵢ1_y ⟶ FᵢEⱼ1_y` is `(FᵢEⱼε) ∘ (FᵢτFᵢ) ∘ (ηEⱼFᵢ)`,
where `τ : EᵢEⱼ ⟶ EⱼEᵢ`, `η` is the unit and `ε` is the counit. -/
def sideways {i j : I} {x x' y y' : X} (hi : x + D.root i = y) (hj : x + D.root j = x')
    (hj' : y + D.root j = y') (hi' : x' + D.root i = y') :
    G.F i hi ≫ G.E j hj ⟶ G.E j hj' ≫ G.F i hi' :=
  G.F i hi ◁ ((ρ_ _).inv ≫ G.E j hj ◁ G.unit i hi' ≫ (α_ _ _ _).inv ≫
    G.crossing hj hi' hi hj' ▷ G.F i hi' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      G.counit i hi ▷ (G.E j hj' ≫ G.F i hi') ≫ (λ_ _).hom

/-- The defining formula for `sideways`. -/
theorem sideways_def {i j : I} {x x' y y' : X} (hi : x + D.root i = y) (hj : x + D.root j = x')
    (hj' : y + D.root j = y') (hi' : x' + D.root i = y') :
    G.sideways hi hj hj' hi' =
      G.F i hi ◁ ((ρ_ _).inv ≫ G.E j hj ◁ G.unit i hi' ≫ (α_ _ _ _).inv ≫
      G.crossing hj hi' hi hj' ▷ G.F i hi' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        G.counit i hi ▷ (G.E j hj' ≫ G.F i hi') ≫ (λ_ _).hom := by
  unfold sideways
  rfl

/-- The counit `EᵢFᵢ1_y ⟶ 1_y` preceded by `r` dots on the strand `Eᵢ`. -/
def dotCounit (i : I) {x y : X} (h : x + D.root i = y) (r : ℕ) :
    G.F i h ≫ G.E i h ⟶ 𝟙 (G.obj y) :=
  G.F i h ◁ (End.of (G.dot i h) ^ r).asHom ≫ G.counit i h

/-- The defining formula for `dotCounit`. -/
theorem dotCounit_def (i : I) {x y : X} (h : x + D.root i = y) (r : ℕ) :
    G.dotCounit i h r =
      G.F i h ◁ (End.of (G.dot i h) ^ r).asHom ≫ G.counit i h := by
  unfold dotCounit
  rfl

/-- The unit `1_x ⟶ FᵢEᵢ1_x` followed by `r` dots on the strand `Eᵢ`. -/
def unitDot (i : I) {x y : X} (h : x + D.root i = y) (r : ℕ) :
    𝟙 (G.obj x) ⟶ G.E i h ≫ G.F i h :=
  G.unit i h ≫ (End.of (G.dot i h) ^ r).asHom ▷ G.F i h

/-- The defining formula for `unitDot`. -/
theorem unitDot_def (i : I) {x y : X} (h : x + D.root i = y) (r : ℕ) :
    G.unitDot i h r =
      G.unit i h ≫ (End.of (G.dot i h) ^ r).asHom ▷ G.F i h := by
  unfold unitDot
  rfl

@[simp]
theorem dotCounit_zero (i : I) {x y : X} (h : x + D.root i = y) :
    G.dotCounit i h 0 = G.counit i h := by
  simp [dotCounit]

@[simp]
theorem unitDot_zero (i : I) {x y : X} (h : x + D.root i = y) :
    G.unitDot i h 0 = G.unit i h := by
  simp [unitDot]

section EvalDots

variable {k : Type w} [CommSemiring k]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]

/-- The value at the dots of the two strands of `EᵢEⱼ1_x` of a polynomial in two variables, the
first for the left strand `Eᵢ` and the second for the right strand `Eⱼ`. -/
noncomputable def evalDots₂ {i j : I} {x y z : X} (hj : x + D.root j = y) (hi : y + D.root i = z)
    (p : MvPolynomial (Fin 2) k) : G.E j hj ≫ G.E i hi ⟶ G.E j hj ≫ G.E i hi :=
  (orderedProdEval ![End.of (G.E j hj ◁ G.dot i hi), End.of (G.dot j hj ▷ G.E i hi)] p).asHom

/-- The defining formula for `evalDots₂`. -/
theorem evalDots₂_def {i j : I} {x y z : X} (hj : x + D.root j = y) (hi : y + D.root i = z)
    (p : MvPolynomial (Fin 2) k) :
    G.evalDots₂ hj hi p =
      (orderedProdEval ![End.of (G.E j hj ◁ G.dot i hi),
        End.of (G.dot j hj ▷ G.E i hi)] p).asHom := by
  unfold evalDots₂
  rfl

/-- The value at the dots of the three strands of `EᵢEⱼEₗ1_x` of a polynomial in three variables,
the first for the left strand `Eᵢ`, the second for the right strand `Eₗ` and the third for the
middle strand `Eⱼ`. This is the order of the variables of
`TauCeti.KLR.Parameters.braidPolynomial`. -/
noncomputable def evalDots₃ {i j l : I} {x y y' z : X} (hl : x + D.root l = y)
    (hj : y + D.root j = y') (hi : y' + D.root i = z) (p : MvPolynomial (Fin 3) k) :
    (G.E l hl ≫ G.E j hj) ≫ G.E i hi ⟶ (G.E l hl ≫ G.E j hj) ≫ G.E i hi :=
  (orderedProdEval ![End.of ((G.E l hl ≫ G.E j hj) ◁ G.dot i hi),
    End.of ((G.dot l hl ▷ G.E j hj) ▷ G.E i hi),
    End.of ((G.E l hl ◁ G.dot j hj) ▷ G.E i hi)] p).asHom

/-- The defining formula for `evalDots₃`. -/
theorem evalDots₃_def {i j l : I} {x y y' z : X} (hl : x + D.root l = y)
    (hj : y + D.root j = y') (hi : y' + D.root i = z) (p : MvPolynomial (Fin 3) k) :
    G.evalDots₃ hl hj hi p =
      (orderedProdEval ![End.of ((G.E l hl ≫ G.E j hj) ◁ G.dot i hi),
      End.of ((G.dot l hl ▷ G.E j hj) ▷ G.E i hi),
      End.of ((G.E l hl ◁ G.dot j hj) ▷ G.E i hi)] p).asHom := by
  unfold evalDots₃
  rfl

@[simp]
theorem evalDots₂_zero {i j : I} {x y z : X} (hj : x + D.root j = y)
    (hi : y + D.root i = z) :
    G.evalDots₂ hj hi (0 : MvPolynomial (Fin 2) k) = 0 := by
  simp [evalDots₂]

@[simp]
theorem evalDots₃_zero {i j l : I} {x y y' z : X} (hl : x + D.root l = y)
    (hj : y + D.root j = y') (hi : y' + D.root i = z) :
    G.evalDots₃ hl hj hi (0 : MvPolynomial (Fin 3) k) = 0 := by
  simp [evalDots₃]

end EvalDots

/-! ### The relations -/

section Relations

variable {k : Type w} [CommRing k] (P : KLR.Parameters A k)
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]

/-- The quiver Hecke and triangle relations, as pairs of parallel `2`-morphisms built from a
Kac–Moody family (Brundan (1.2)–(1.5)). The dot-slide and braid relations distinguish equal
from distinct colours because their correction terms have the required boundaries only for
equal colours. -/
inductive Rel : ∀ ⦃a b : C⦄ ⦃f g : a ⟶ b⦄, (f ⟶ g) → (f ⟶ g) → Prop
  /-- A dot on the left strand slides through a crossing of distinct colours. -/
  | dot_crossing_of_ne {i j : I} (hij : i ≠ j) {x y y' z : X} (hj : x + D.root j = y)
      (hi : y + D.root i = z) (hi' : x + D.root i = y') (hj' : y' + D.root j = z) :
      Rel (G.E j hj ◁ G.dot i hi ≫ G.crossing hj hi hi' hj')
        (G.crossing hj hi hi' hj' ≫ G.dot i hi' ▷ G.E j hj')
  /-- A dot on the left strand slides through a crossing of equal colours up to the identity. -/
  | dot_crossing_self (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z) :
      Rel (G.E i h ◁ G.dot i h' ≫ G.crossing h h' h h')
        (G.crossing h h' h h' ≫ G.dot i h ▷ G.E i h' + 𝟙 _)
  /-- A dot on the right strand slides through a crossing of distinct colours. -/
  | crossing_dot_of_ne {i j : I} (hij : i ≠ j) {x y y' z : X} (hj : x + D.root j = y)
      (hi : y + D.root i = z) (hi' : x + D.root i = y') (hj' : y' + D.root j = z) :
      Rel (G.crossing hj hi hi' hj' ≫ G.E i hi' ◁ G.dot j hj')
        (G.dot j hj ▷ G.E i hi ≫ G.crossing hj hi hi' hj')
  /-- A dot on the right strand slides through a crossing of equal colours up to the identity. -/
  | crossing_dot_self (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z) :
      Rel (G.crossing h h' h h' ≫ G.E i h ◁ G.dot i h')
        (G.dot i h ▷ G.E i h' ≫ G.crossing h h' h h' + 𝟙 _)
  /-- The square of a crossing is `Q i j` in the dots. -/
  | crossing_crossing {i j : I} {x y y' z : X} (hj : x + D.root j = y)
      (hi : y + D.root i = z) (hi' : x + D.root i = y') (hj' : y' + D.root j = z) :
      Rel (G.crossing hj hi hi' hj' ≫ G.crossing hi' hj' hj hi) (G.evalDots₂ hj hi (P.Q i j))
  /-- The braid relation when the two outer strands have distinct colours. -/
  | braid_of_ne {i j l : I} (hil : i ≠ l) {x xl xj xi xjl xil xij z : X}
      (hl : x + D.root l = xl) (hj : x + D.root j = xj) (hi : x + D.root i = xi)
      (hlj : xl + D.root j = xjl) (hjl : xj + D.root l = xjl)
      (hli : xl + D.root i = xil) (hil' : xi + D.root l = xil)
      (hji : xj + D.root i = xij) (hij : xi + D.root j = xij)
      (hjli : xjl + D.root i = z) (hilj : xil + D.root j = z) (hijl : xij + D.root l = z) :
      Rel (G.crossingLeft hl hlj hjli hli hilj ≫ G.crossing hl hli hi hil' ▷ G.E j hilj ≫
          G.crossingLeft hi hil' hilj hij hijl)
        (G.crossing hl hlj hj hjl ▷ G.E i hjli ≫ G.crossingLeft hj hjl hjli hji hijl ≫
          G.crossing hj hji hi hij ▷ G.E l hijl)
  /-- The braid relation when the two outer strands have the same colour, with its polynomial
  correction term. -/
  | braid_self (i j : I) {x xi xj xii xij z : X}
      (hi : x + D.root i = xi) (hj : x + D.root j = xj)
      (hii : xi + D.root i = xii) (hij : xi + D.root j = xij) (hji : xj + D.root i = xij)
      (hiij : xii + D.root j = z) (hiji : xij + D.root i = z) :
      Rel (G.crossingLeft hi hij hiji hii hiij ≫ G.crossing hi hii hi hii ▷ G.E j hiij ≫
          G.crossingLeft hi hii hiij hij hiji)
        (G.crossing hi hij hj hji ▷ G.E i hiji ≫ G.crossingLeft hj hji hiji hji hiji ≫
          G.crossing hj hji hi hij ▷ G.E i hiji +
            G.evalDots₃ hi hij hiji (P.braidPolynomial i j))
  /-- The triangle identity for `Eᵢ`. -/
  | left_triangle (i : I) {x y : X} (h : x + D.root i = y) :
      Rel (leftZigzag (G.unit i h) (G.counit i h)) ((λ_ _).hom ≫ (ρ_ _).inv)
  /-- The triangle identity for `Fᵢ`. -/
  | right_triangle (i : I) {x y : X} (h : x + D.root i = y) :
      Rel (rightZigzag (G.unit i h) (G.counit i h)) ((ρ_ _).hom ≫ (λ_ _).inv)

end Relations

/-! ### The inversion relations -/

section Matrix

variable [∀ a b : C, Preadditive (a ⟶ b)]

/-- The formal direct sum of `EᵢFᵢ1_y` and `max(-n, 0)` copies of `1_y`, for `n = ⟨hᵢ, y⟩`: the
source of the matrix `ρ`. -/
abbrev rhoSource (i : I) {x y : X} (h : x + D.root i = y) : Mat_ (G.obj y ⟶ G.obj y) where
  ι := Unit ⊕ Fin (-D.coroot i y).toNat
  X := Sum.elim (fun _ ↦ G.F i h ≫ G.E i h) (fun _ ↦ 𝟙 _)

/-- The formal direct sum of `FᵢEᵢ1_y` and `max(n, 0)` copies of `1_y`, for `n = ⟨hᵢ, y⟩`: the
target of the matrix `ρ`. -/
abbrev rhoTarget (i : I) {y z : X} (h : y + D.root i = z) : Mat_ (G.obj y ⟶ G.obj y) where
  ι := Unit ⊕ Fin (D.coroot i y).toNat
  X := Sum.elim (fun _ ↦ G.E i h ≫ G.F i h) (fun _ ↦ 𝟙 _)

/-- The matrix `ρ` at the weight `y`, for `n = ⟨hᵢ, y⟩`. If `n ≥ 0` it has a single
source summand, with entries the sideways crossing `EᵢFᵢ1_y ⟶ FᵢEᵢ1_y` and the counits
`EᵢFᵢ1_y ⟶ 1_y` with `0, …, n - 1` dots. If `n ≤ 0` it has a single target summand, with entries
the sideways crossing and the units `1_y ⟶ FᵢEᵢ1_y` with `0, …, -n - 1` dots. One of the two
families of dotted entries is always empty, so the value `0` in the last case of the definition
is never taken. -/
def rho (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z) :
    G.rhoSource i h ⟶ G.rhoTarget i h'
  | .inl _, .inl _ => G.sideways h h h' h'
  | .inl _, .inr r => G.dotCounit i h r
  | .inr r, .inl _ => G.unitDot i h' r
  | .inr _, .inr _ => 0

@[simp]
theorem rho_inl_inl (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z)
    (a b : Unit) :
    G.rho i h h' (.inl a) (.inl b) = G.sideways h h h' h' := by
  unfold rho
  rfl

@[simp]
theorem rho_inl_inr (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z) (a : Unit)
    (r : Fin (D.coroot i y).toNat) : G.rho i h h' (.inl a) (.inr r) = G.dotCounit i h r := by
  unfold rho
  rfl

@[simp]
theorem rho_inr_inl (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z)
    (r : Fin (-D.coroot i y).toNat) (b : Unit) :
    G.rho i h h' (.inr r) (.inl b) = G.unitDot i h' r := by
  unfold rho
  rfl

end Matrix

end Family

end TauCeti.TwoKacMoody
