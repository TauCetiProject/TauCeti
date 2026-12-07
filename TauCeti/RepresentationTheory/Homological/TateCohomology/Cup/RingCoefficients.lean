/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedComm

/-!
# The Tate cohomology ring of an algebra with trivial action

Let `G` be a finite group, `k` a commutative ring and `R` a `k`-algebra, on which `G` acts
trivially. Multiplication `R ⊗ R → R` is a morphism of representations (`Rep.trivialMul`),
and the Tate cup product followed by it is the product

`Ĥᵖ(G, R) × Ĥ^q(G, R) → Ĥ^(p+q)(G, R)` (`TauCeti.TateCohomology.cupMul`)

in all integer bidegrees. It has the class of `1` in degree zero as a two-sided unit
(`TauCeti.TateCohomology.cupMul_trivialOne`, `TauCeti.TateCohomology.trivialOne_cupMul`) and it
is associative (`TauCeti.TateCohomology.cupMul_assoc`), because the cup product is associative
and multiplication of `R` is unital and associative. For commutative `R` it is graded commutative
(`TauCeti.TateCohomology.cupMul_comm`); in particular, when moreover `2` is a unit of `R`, a class
of odd degree has square zero (`TauCeti.TateCohomology.cupMul_self_eq_zero`).

## Main definitions

* `Rep.trivialMul`: multiplication `R ⊗ R ⟶ R` as a morphism of trivial representations.
* `Rep.trivialAlgebraMap`: the algebra map `k ⟶ R` as a morphism of trivial representations.
* `TauCeti.TateCohomology.trivialOne`: the class of `1` in `Ĥ⁰(G, R)`.
* `TauCeti.TateCohomology.cupMul`: the product `Ĥᵖ(G, R) × Ĥ^q(G, R) → Ĥ^(p+q)(G, R)`.

## Main results

* `Rep.whiskerLeft_trivialAlgebraMap_trivialMul`, `Rep.whiskerRight_trivialAlgebraMap_trivialMul`:
  multiplying by the image of a scalar is the scalar action.
* `TauCeti.TateCohomology.cupMul_trivialOne`, `TauCeti.TateCohomology.trivialOne_cupMul`: the
  class of `1` is a two-sided unit.
* `TauCeti.TateCohomology.cupMul_assoc`: the product is associative.
* `TauCeti.TateCohomology.cupMul_comm`: for commutative `R` the product is graded commutative,
  `x y = (-1)^(p q) y x`.
* `TauCeti.TateCohomology.eq_zero_of_zsmul_eq_zero`: multiplication by an integer that is a unit
  of `R` is injective on Tate cohomology.
* `TauCeti.TateCohomology.cupMul_self_eq_zero`: if `2` is a unit of `R`, then `x x = 0` for `x`
  of odd degree.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §5.
* E. Artin and J. Tate, *Class Field Theory*, Preliminaries §2.
-/

public noncomputable section

universe u v

open CategoryTheory MonoidalCategory

namespace Rep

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

end Rep

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (R : Type u) [Ring R] [Algebra k R]

/-- The class of `1` in degree-zero Tate cohomology `Ĥ⁰(G, R)` of a `k`-algebra `R` with the
trivial action. It is the unit of `cupMul`. -/
def trivialOne : tateCohomology (Rep.trivial k G R) 0 :=
  H0π _ ⟨1, fun _ ↦ rfl⟩

/-- `trivialOne` is the degree-zero class of the invariant `1`. -/
theorem trivialOne_def :
    trivialOne (k := k) (G := G) R = H0π (Rep.trivial k G R) ⟨1, fun _ ↦ rfl⟩ :=
  (rfl)

/-- **The product of Tate cohomology with coefficients in a `k`-algebra** `R` with the trivial
action, `Ĥᵖ(G, R) × Ĥ^q(G, R) → Ĥʳ(G, R)` for `p + q = r`: the cup product
`Ĥᵖ(G, R) × Ĥ^q(G, R) → Ĥʳ(G, R ⊗ R)` followed by multiplication `R ⊗ R → R`. -/
def cupMul (p q r : ℤ) (h : p + q = r) :
    tateCohomology (Rep.trivial k G R) p →ₗ[k] tateCohomology (Rep.trivial k G R) q →ₗ[k]
      tateCohomology (Rep.trivial k G R) r :=
  (cup _ _ p q r h).compr₂ ((tateCohomologyFunctor r).map (Rep.trivialMul k G R)).hom

variable {R}

/-- `cupMul` is the cup product followed by multiplication of the coefficients. -/
theorem cupMul_apply {p q r : ℤ} (h : p + q = r) (x : tateCohomology (Rep.trivial k G R) p)
    (y : tateCohomology (Rep.trivial k G R) q) :
    cupMul R p q r h x y =
      (tateCohomologyFunctor r).map (Rep.trivialMul k G R) (cup _ _ p q r h x y) :=
  (rfl)

/-- `cupMul` is additive in the first factor, in particular for integer multiples. -/
theorem cupMul_zsmul_left {p q r : ℤ} (h : p + q = r) (m : ℤ)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    cupMul R p q r h (m • x) y = m • cupMul R p q r h x y :=
  map_zsmul ((cupMul R p q r h).flip y) m x

/-- `cupMul` is additive in the second factor, in particular for integer multiples. -/
theorem cupMul_zsmul_right {p q r : ℤ} (h : p + q = r) (m : ℤ)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    cupMul R p q r h x (m • y) = m • cupMul R p q r h x y :=
  map_zsmul (cupMul R p q r h x) m y

/-- The class of `1` is a right unit of `cupMul`. -/
@[simp]
theorem cupMul_trivialOne {p : ℤ} (h : p + 0 = p) (x : tateCohomology (Rep.trivial k G R) p) :
    cupMul R p 0 p h x (trivialOne R) = x := by
  rw [cupMul_apply, cup_zero_right, trivialOne_def, cupH0_H0π, ← ModuleCat.comp_apply,
    ← Functor.map_comp, Rep.tensorInvariant_one_trivialMul, CategoryTheory.Functor.map_id,
    ModuleCat.id_apply]

/-- The class of `1` is a left unit of `cupMul`. -/
@[simp]
theorem trivialOne_cupMul {q : ℤ} (h : 0 + q = q) (x : tateCohomology (Rep.trivial k G R) q) :
    cupMul R 0 q q h (trivialOne R) x = x := by
  rw [cupMul_apply, cup_zero_left, trivialOne_def, cup0H_H0π, ← ModuleCat.comp_apply,
    ← Functor.map_comp, Category.assoc, Rep.tensorInvariant_one_braiding_trivialMul,
    CategoryTheory.Functor.map_id, ModuleCat.id_apply]

/-- **Associativity of `cupMul`**: `(x y) z = x (y z)` for classes `x`, `y`, `z` of any integer
degrees. -/
theorem cupMul_assoc {p q s r₁ r₂ r : ℤ} (h₁ : p + q = r₁) (h₂ : q + s = r₂) (h : r₁ + s = r)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q)
    (z : tateCohomology (Rep.trivial k G R) s) :
    cupMul R r₁ s r h (cupMul R p q r₁ h₁ x y) z =
      cupMul R p r₂ r (by omega) x (cupMul R q s r₂ h₂ y z) := by
  rw [cupMul_apply, cupMul_apply, cup_map_left, ← ModuleCat.comp_apply, ← Functor.map_comp,
    Rep.whiskerRight_trivialMul_trivialMul, Functor.map_comp, ModuleCat.comp_apply, cup_assoc,
    Functor.map_comp, ModuleCat.comp_apply, ← cup_map_right, cupMul_apply, cupMul_apply]

/-- If the integer `m` is a unit of `R`, then multiplication by `m` is injective on
`Ĥʳ(G, R)`. -/
theorem eq_zero_of_zsmul_eq_zero {m : ℤ} (hm : IsUnit (m : R)) {r : ℤ}
    {x : tateCohomology (Rep.trivial k G R) r} (h : m • x = 0) : x = 0 := by
  -- Multiplication by `m⁻¹` on the coefficients induces an inverse of multiplication by `m`.
  obtain ⟨c, hc⟩ := hm
  let φ : Rep.trivial k G R ⟶ Rep.trivial k G R :=
    (Rep.trivialFunctor k G).map (ModuleCat.ofHom (LinearMap.mulLeft k (c⁻¹ : Rˣ).val))
  have hφ : m • φ = 𝟙 _ := by
    ext a
    have ha : (m : R) * ((c⁻¹ : Rˣ) * a) = a := by rw [← mul_assoc, ← hc, Units.mul_inv, one_mul]
    simpa [φ, Rep.zsmul_hom, zsmul_eq_mul] using ha
  calc x = (tateCohomologyFunctor r).map (m • φ) x := by
        rw [hφ, CategoryTheory.Functor.map_id, ModuleCat.id_apply]
    _ = (tateCohomologyFunctor r).map φ (m • x) := by
        rw [Functor.map_zsmul, map_zsmul]
        exact LinearMap.congr_fun (ModuleCat.hom_zsmul m _) _
    _ = 0 := by rw [h, map_zero]

section CommRing

variable {R : Type u} [CommRing R] [Algebra k R]

/-- **Graded commutativity of `cupMul`** for a commutative algebra `R`: for `x` of degree `p` and
`y` of degree `q`, `x y = (-1)^(p q) y x`. -/
theorem cupMul_comm {p q r : ℤ} (h : p + q = r) (x : tateCohomology (Rep.trivial k G R) p)
    (y : tateCohomology (Rep.trivial k G R) q) :
    cupMul R p q r h x y = (p * q).negOnePow • cupMul R q p r (by omega) y x := by
  rw [cupMul_apply, ← Rep.braiding_hom_trivialMul, Functor.map_comp, ModuleCat.comp_apply,
    cup_gradedComm, Units.smul_def, map_zsmul, cupMul_apply, Units.smul_def]

/-- **Odd classes square to zero** when `2` is a unit of the coefficients: `x x = 0` for every
class `x` of odd degree. -/
theorem cupMul_self_eq_zero (h2 : IsUnit (2 : R)) {p r : ℤ} (hp : Odd p) (h : p + p = r)
    (x : tateCohomology (Rep.trivial k G R) p) : cupMul R p p r h x x = 0 := by
  -- Graded commutativity gives `x x = -x x`, so `2 • x x = 0`.
  refine eq_zero_of_zsmul_eq_zero (m := 2) (by exact_mod_cast h2) ?_
  have hneg : cupMul R p p r h x x = -cupMul R p p r h x x := by
    conv_lhs => rw [cupMul_comm]
    rw [Int.negOnePow_odd _ (hp.mul hp), Units.neg_smul, one_smul]
  rw [two_zsmul]
  nth_rewrite 2 [hneg]
  exact add_neg_cancel _

end CommRing

end TauCeti.TateCohomology
