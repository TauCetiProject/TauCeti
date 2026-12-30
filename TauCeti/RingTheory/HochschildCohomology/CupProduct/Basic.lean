/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.TensorProduct
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
import Mathlib.Tactic.Module
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The cup product on Hochschild cohomology

Let `A` be an algebra over a commutative ring `R`, regarded as a bimodule over itself by left and
right multiplication. The **cup product** of Hochschild cochains `f ∈ Cᵖ(A, A)` and
`g ∈ C^q(A, A)` is the `(p + q)`-cochain

`(f ∪ g)(a₁, …, a_{p+q}) = f(a₁, …, aₚ) g(a_{p+1}, …, a_{p+q})`,

which feeds the first `p` arguments to `f` and the last `q` to `g` and multiplies the values in
`A`. It is `R`-bilinear and associative, the degree-zero cochain `1` is a two-sided unit, and a
degree-zero cochain `x` acts by left or right multiplication by `x`. To avoid casts between
`Fin (p + q)` and `Fin n`, the product is indexed by `p`, `q` and a proof of `p + q = n`.

The Hochschild coboundary `δ` is a derivation of degree one for the cup product: the **Leibniz
rule**

`δ(f ∪ g) = δf ∪ g + (-1)ᵖ f ∪ δg`

holds for every `p`-cochain `f`. Hence the cup product of two cocycles is a cocycle, and the cup
product of a cocycle with a coboundary, in either order, is a coboundary. So the cup product
descends to an associative, unital, `R`-bilinear product
`HHᵖ(A, A) × HH^q(A, A) → HH^{p+q}(A, A)` on Hochschild cohomology, which computes the class of
`f ∪ g` from the classes of the cocycles `f` and `g`; it is an instance of the general product on
the cohomology of cochain complexes of modules,
`TauCeti.CochainComplex.moduleCatHomologyMap₂`. For derivations `D₁, …, Dₙ` of a commutative
algebra, the Hochschild–Kostant–Rosenberg map `TauCeti.hkrMap` sends the polyvector field
`D₁ ∧ ⋯ ∧ Dₙ` to a cocycle in the class of `n! · (D₁ ∪ ⋯ ∪ Dₙ)`. When `n!` is invertible in `R`, the
multiple `TauCeti.normalizedHKRMap` by `1 / n!` sends it to a cocycle in the class of
`D₁ ∪ ⋯ ∪ Dₙ`.

## Main definitions

* `TauCeti.hochschildCupProduct`: the cup product of Hochschild cochains with coefficients in
  `A`, as an `R`-bilinear map.
* `TauCeti.hochschildBimoduleCohomology.cup`: the cup product on Hochschild cohomology.
* `TauCeti.hochschildBimoduleCohomology.one`: the unit class, the class of the cocycle `1`.

## Main results

* `TauCeti.hochschildCupProduct_apply`: the defining formula.
* `TauCeti.hochschildCupProduct_assoc`: associativity of the cup product of cochains.
* `TauCeti.hochschildCupProduct_constOfIsEmpty_left`,
  `TauCeti.hochschildCupProduct_constOfIsEmpty_right`: the cup product with a degree-zero
  cochain `x` is left or right multiplication of the values by `x`.
* `TauCeti.hochschildBimoduleCoboundary_hochschildCupProduct`: the Leibniz rule.
* `TauCeti.hochschildCupProduct_mem_hochschildBimoduleCocycles`: cocycles are closed under the
  cup product.
* `TauCeti.hochschildCupProduct_mem_hochschildBimoduleCoboundaries_of_left`,
  `TauCeti.hochschildCupProduct_mem_hochschildBimoduleCoboundaries_of_right`: a coboundary times a
  cocycle, in either order, is a coboundary.
* `TauCeti.hochschildBimoduleCohomology.cup_mk_mk`: the cup product of the classes of two cocycles
  is the class of their cup product.
* `TauCeti.hochschildBimoduleCohomology.cup_assoc`, `TauCeti.hochschildBimoduleCohomology.one_cup`,
  `TauCeti.hochschildBimoduleCohomology.cup_one`: the product on cohomology is associative and
  unital.

## References

* M. Gerstenhaber, *The cohomology structure of an associative ring*, Annals of Mathematics 78
  (1963), 267--288, §7.
* J.-L. Loday, *Cyclic Homology*, §1.5.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §6.6.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

section Cochain

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The **cup product** of Hochschild cochains with coefficients in `A`: for `p + q = n`, the
`R`-bilinear map sending a `p`-cochain `f` and a `q`-cochain `g` to the `n`-cochain
`(a₁, …, aₙ) ↦ f(a₁, …, aₚ) g(a_{p+1}, …, aₙ)` (`TauCeti.hochschildCupProduct_apply`). -/
def hochschildCupProduct (p q n : ℕ) (h : p + q = n) :
    ((Fin p → A) →ₘₗ[R] A) →ₗ[R] ((Fin q → A) →ₘₗ[R] A) →ₗ[R] ((Fin n → A) →ₘₗ[R] A) :=
  LinearMap.mk₂ R (fun f g ↦
      ((LinearMap.mul' R A).compMultilinearMap (f.domCoprod g)).domDomCongr
        (finSumFinEquiv.trans (finCongr h)))
    (fun f f' g ↦ by ext; simp [add_mul])
    (fun c f g ↦ by ext; simp)
    (fun f g g' ↦ by ext; simp [mul_add])
    (fun c f g ↦ by ext; simp)

variable {R A}

/-- The cup product `f ∪ g` evaluates `f` on the first `p` arguments and `g` on the last `q`, and
multiplies the values. -/
@[simp]
theorem hochschildCupProduct_apply {p q n : ℕ} (h : p + q = n) (f : (Fin p → A) →ₘₗ[R] A)
    (g : (Fin q → A) →ₘₗ[R] A) (a : Fin n → A) :
    hochschildCupProduct R A p q n h f g a =
      f (fun i ↦ a (Fin.cast h (Fin.castAdd q i))) *
        g (fun j ↦ a (Fin.cast h (Fin.natAdd p j))) := by
  simp [hochschildCupProduct]

/-- The cup product of Hochschild cochains is associative: `(f ∪ g) ∪ k = f ∪ (g ∪ k)`. -/
theorem hochschildCupProduct_assoc {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n)
    (h₃ : q + r = l) (h₄ : p + l = n) (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A)
    (k : (Fin r → A) →ₘₗ[R] A) :
    hochschildCupProduct R A m r n h₂ (hochschildCupProduct R A p q m h₁ f g) k =
      hochschildCupProduct R A p l n h₄ f (hochschildCupProduct R A q r l h₃ g k) := by
  ext a
  simp only [hochschildCupProduct_apply, mul_assoc]
  refine congrArg₂ (· * ·) (congrArg f ?_) (congrArg₂ (· * ·) (congrArg g ?_) (congrArg k ?_)) <;>
    exact funext fun i ↦ congrArg a (Fin.ext (by grind))

/-- The cup product with the degree-zero cochain `x` on the left multiplies the values by `x` on
the left. -/
@[simp]
theorem hochschildCupProduct_constOfIsEmpty_left {q : ℕ} (x : A) (g : (Fin q → A) →ₘₗ[R] A) :
    hochschildCupProduct R A 0 q q (zero_add q)
        (MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) x) g = x • g := by
  ext a
  simp only [hochschildCupProduct_apply, MultilinearMap.constOfIsEmpty_apply, Function.const_apply,
    smul_apply, smul_eq_mul]
  exact congrArg (x * g ·) (funext fun j ↦ congrArg a (Fin.ext (by simp)))

/-- The cup product with the degree-zero cochain `y` on the right multiplies the values by `y` on
the right. -/
@[simp]
theorem hochschildCupProduct_constOfIsEmpty_right {p : ℕ} (f : (Fin p → A) →ₘₗ[R] A) (y : A) :
    hochschildCupProduct R A p 0 p (add_zero p) f
        (MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) y) = op y • f := by
  ext a
  simp only [hochschildCupProduct_apply, MultilinearMap.constOfIsEmpty_apply, Function.const_apply,
    smul_apply, op_smul_eq_mul]
  exact congrArg (f · * y) (funext fun i ↦ congrArg a (Fin.ext (by simp)))

end Cochain

section Leibniz

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- **The Leibniz rule** for the cup product: `δ(f ∪ g) = δf ∪ g + (-1)ᵖ f ∪ δg` for a
`p`-cochain `f`. -/
theorem hochschildBimoduleCoboundary_hochschildCupProduct {p q n : ℕ} (h : p + q = n)
    (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A) :
    hochschildBimoduleCoboundary R A A n (hochschildCupProduct R A p q n h f g) =
      hochschildCupProduct R A (p + 1) q (n + 1) (by omega)
          (hochschildBimoduleCoboundary R A A p f) g +
        (-1 : ℤ) ^ p • hochschildCupProduct R A p (q + 1) (n + 1) (by omega) f
          (hochschildBimoduleCoboundary R A A q g) := by
  subst h
  ext a
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add, Fin.sum_univ_add]
  simp only [add_apply, smul_apply, hochschildCupProduct_apply, Fin.cast_refl, id,
    hochschildBimoduleCoboundary_apply_eq_add_sum_add,
    Fin.contractNth_castSucc_castAdd_apply_castAdd,
    Fin.contractNth_castSucc_castAdd_apply_natAdd,
    Fin.contractNth_castSucc_natAdd_apply_castAdd,
    Fin.contractNth_castSucc_natAdd_apply_natAdd]
  -- Identify the remaining restrictions of `a` to the two blocks of entries.
  have hX₀ : a (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q 0)) = a 0 :=
    congrArg a (Fin.ext (by simp))
  have hXl : a (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q (Fin.last p))) =
      a (Fin.cast (Nat.add_assoc p q 1).symm (Fin.natAdd p 0)) :=
    congrArg a (Fin.ext (by simp))
  have hYl : a (Fin.cast (Nat.add_assoc p q 1).symm (Fin.natAdd p (Fin.last q))) =
      a (Fin.last (p + q)) :=
    congrArg a (Fin.ext (by simp))
  have hT : (fun i : Fin p ↦ Fin.tail a (Fin.castAdd q i)) =
      Fin.tail fun i : Fin (p + 1) ↦ a (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q i)) :=
    funext fun i ↦ congrArg a (Fin.ext (by simp))
  have hT' : (fun j : Fin q ↦ Fin.tail a (Fin.natAdd p j)) =
      fun j ↦ a (Fin.cast (Nat.add_right_comm p 1 q) (Fin.natAdd (p + 1) j)) :=
    funext fun j ↦ congrArg a (Fin.ext (by grind))
  have hI : (fun i : Fin p ↦ Fin.init a (Fin.castAdd q i)) =
      fun i ↦ a (Fin.cast (Nat.add_assoc p q 1).symm (Fin.castAdd (q + 1) i)) :=
    funext fun i ↦ congrArg a (Fin.ext (by simp))
  have hI' : (fun j : Fin q ↦ Fin.init a (Fin.natAdd p j)) =
      Fin.init fun j : Fin (q + 1) ↦ a (Fin.cast (Nat.add_assoc p q 1).symm (Fin.natAdd p j)) :=
    funext fun j ↦ congrArg a (Fin.ext (by simp))
  have hIX : (Fin.init fun i : Fin (p + 1) ↦
      a (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q i))) =
      fun i ↦ a (Fin.cast (Nat.add_assoc p q 1).symm (Fin.castAdd (q + 1) i)) :=
    funext fun i ↦ congrArg a (Fin.ext (by simp))
  have hTY : (Fin.tail fun j : Fin (q + 1) ↦
      a (Fin.cast (Nat.add_assoc p q 1).symm (Fin.natAdd p j))) =
      fun j ↦ a (Fin.cast (Nat.add_right_comm p 1 q) (Fin.natAdd (p + 1) j)) :=
    funext fun j ↦ congrArg a (Fin.ext (by grind))
  simp only [hX₀, hXl, hYl, hT, hT', hI, hI', hIX, hTY, smul_eq_mul, op_smul_eq_mul,
    Fin.val_castAdd, Fin.val_natAdd, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_add, Finset.smul_sum, smul_smul, ← pow_add, mul_assoc,
    add_assoc]
  -- The terms `± f(a₁, …, aₚ) a_{p+1} g(a_{p+2}, …)` of `δf ∪ g` and `f ∪ δg` cancel.
  module

/-- The cup product of two Hochschild cocycles is a cocycle. -/
theorem hochschildCupProduct_mem_hochschildBimoduleCocycles {p q n : ℕ} (h : p + q = n)
    {f : (Fin p → A) →ₘₗ[R] A} {g : (Fin q → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleCocycles R A A p) (hg : g ∈ hochschildBimoduleCocycles R A A q) :
    hochschildCupProduct R A p q n h f g ∈ hochschildBimoduleCocycles R A A n := by
  rw [mem_hochschildBimoduleCocycles_iff] at hf hg ⊢
  rw [hochschildBimoduleCoboundary_hochschildCupProduct, hf, hg, map_zero, LinearMap.zero_apply,
    map_zero, smul_zero, add_zero]

/-- The cup product of a Hochschild coboundary with a cocycle is a coboundary:
`δf ∪ g = δ(f ∪ g)` for a cocycle `g`. -/
theorem hochschildCupProduct_mem_hochschildBimoduleCoboundaries_of_left {p q n : ℕ}
    (h : p + q = n) {f : (Fin p → A) →ₘₗ[R] A} {g : (Fin q → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleCoboundaries R A A p)
    (hg : g ∈ hochschildBimoduleCocycles R A A q) :
    hochschildCupProduct R A p q n h f g ∈ hochschildBimoduleCoboundaries R A A n := by
  cases p with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hf
    rw [hf, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ p =>
    obtain ⟨φ, rfl⟩ := mem_hochschildBimoduleCoboundaries_succ_iff.1 hf
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    rw [mem_hochschildBimoduleCocycles_iff] at hg
    refine mem_hochschildBimoduleCoboundaries_succ_iff.2
      ⟨hochschildCupProduct R A p q m (by omega) φ g, ?_⟩
    rw [hochschildBimoduleCoboundary_hochschildCupProduct, hg, map_zero, smul_zero, add_zero]

/-- The cup product of a Hochschild cocycle with a coboundary is a coboundary:
`f ∪ δg = (-1)ᵖ δ(f ∪ g)` for a `p`-cocycle `f`. -/
theorem hochschildCupProduct_mem_hochschildBimoduleCoboundaries_of_right {p q n : ℕ}
    (h : p + q = n) {f : (Fin p → A) →ₘₗ[R] A} {g : (Fin q → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleCocycles R A A p)
    (hg : g ∈ hochschildBimoduleCoboundaries R A A q) :
    hochschildCupProduct R A p q n h f g ∈ hochschildBimoduleCoboundaries R A A n := by
  cases q with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hg
    rw [hg, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨ψ, rfl⟩ := mem_hochschildBimoduleCoboundaries_succ_iff.1 hg
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    rw [mem_hochschildBimoduleCocycles_iff] at hf
    refine mem_hochschildBimoduleCoboundaries_succ_iff.2
      ⟨(-1 : ℤ) ^ p • hochschildCupProduct R A p q m (by omega) f ψ, ?_⟩
    rw [map_zsmul, hochschildBimoduleCoboundary_hochschildCupProduct, hf, map_zero,
      LinearMap.zero_apply, zero_add]
    simp [smul_smul, ← mul_pow]

end Leibniz

section Cohomology

open CategoryTheory HomologicalComplex

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- The cup product on the terms of the Hochschild cochain complex, transported along the
identifications `TauCeti.hochschildBimoduleCochainComplexXIso` of the terms with cochains. -/
private def cupComplex (p q n : ℕ) (h : p + q = n) :
    (hochschildBimoduleCochainComplex R A A).X p →ₗ[R]
      (hochschildBimoduleCochainComplex R A A).X q →ₗ[R]
        (hochschildBimoduleCochainComplex R A A).X n :=
  ((hochschildCupProduct R A p q n h).compl₁₂
      (hochschildBimoduleCochainComplexXIso R A A p).hom.hom
      (hochschildBimoduleCochainComplexXIso R A A q).hom.hom).compr₂
    (hochschildBimoduleCochainComplexXIso R A A n).inv.hom

variable {R A}

private theorem cupComplex_apply {p q n : ℕ} (h : p + q = n)
    (x : (hochschildBimoduleCochainComplex R A A).X p)
    (y : (hochschildBimoduleCochainComplex R A A).X q) :
    (hochschildBimoduleCochainComplexXIso R A A n).hom (cupComplex R A p q n h x y) =
      hochschildCupProduct R A p q n h ((hochschildBimoduleCochainComplexXIso R A A p).hom x)
        ((hochschildBimoduleCochainComplexXIso R A A q).hom y) := by
  simp [cupComplex]

/-- The Leibniz rule for the cup product on the terms of the Hochschild cochain complex. -/
private theorem d_cupComplex (p q n : ℕ) (h : p + q = n)
    (x : (hochschildBimoduleCochainComplex R A A).X p)
    (y : (hochschildBimoduleCochainComplex R A A).X q) :
    ((hochschildBimoduleCochainComplex R A A).d n (n + 1)).hom (cupComplex R A p q n h x y) =
      cupComplex R A (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((hochschildBimoduleCochainComplex R A A).d p (p + 1)).hom x) y +
        (-1 : ℤ) ^ p • cupComplex R A p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) x
          (((hochschildBimoduleCochainComplex R A A).d q (q + 1)).hom y) := by
  have hd (k : ℕ) (z : (hochschildBimoduleCochainComplex R A A).X k) :
      (hochschildBimoduleCochainComplexXIso R A A (k + 1)).hom
          (((hochschildBimoduleCochainComplex R A A).d k (k + 1)).hom z) =
        hochschildBimoduleCoboundary R A A k
          ((hochschildBimoduleCochainComplexXIso R A A k).hom z) :=
    hochschildBimoduleCochainComplex_d_apply R A A k z
  rw [hochschildBimoduleCochainComplex_X_ext_iff, map_add, map_zsmul, hd, cupComplex_apply,
    cupComplex_apply, cupComplex_apply, hd, hd]
  exact hochschildBimoduleCoboundary_hochschildCupProduct h _ _

private theorem cupComplex_assoc {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n)
    (h₃ : q + r = l) (h₄ : p + l = n)
    (x : (hochschildBimoduleCochainComplex R A A).X p)
    (y : (hochschildBimoduleCochainComplex R A A).X q)
    (z : (hochschildBimoduleCochainComplex R A A).X r) :
    cupComplex R A m r n h₂ (cupComplex R A p q m h₁ x y) z =
      cupComplex R A p l n h₄ x (cupComplex R A q r l h₃ y z) := by
  rw [hochschildBimoduleCochainComplex_X_ext_iff, cupComplex_apply, cupComplex_apply,
    cupComplex_apply, cupComplex_apply]
  exact hochschildCupProduct_assoc h₁ h₂ h₃ h₄ _ _ _

private def oneComplex : (hochschildBimoduleCochainComplex R A A).X 0 :=
  (hochschildBimoduleCochainComplexXIso R A A 0).inv
    (MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) 1)

private theorem d_oneComplex :
    ((hochschildBimoduleCochainComplex R A A).d 0 1).hom (oneComplex (R := R) (A := A)) = 0 := by
  rw [hochschildBimoduleCochainComplex_d_eq_zero_iff]
  simpa only [oneComplex, Iso.inv_hom_id_apply] using
    (mem_hochschildBimoduleCocycles_zero_iff
      (MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) 1)).2 (fun x ↦ by simp)

private theorem oneComplex_cupComplex {q : ℕ}
    (y : (hochschildBimoduleCochainComplex R A A).X q) :
    cupComplex R A 0 q q (zero_add q) oneComplex y = y := by
  rw [hochschildBimoduleCochainComplex_X_ext_iff, cupComplex_apply]
  simp [oneComplex]

private theorem cupComplex_oneComplex {p : ℕ}
    (x : (hochschildBimoduleCochainComplex R A A).X p) :
    cupComplex R A p 0 p (add_zero p) x oneComplex = x := by
  rw [hochschildBimoduleCochainComplex_X_ext_iff, cupComplex_apply]
  simp [oneComplex]

namespace hochschildBimoduleCohomology

variable (R A) in
/-- **The cup product on Hochschild cohomology** `HHᵖ(A, A) × HH^q(A, A) → HHⁿ(A, A)`, for
`p + q = n`: the class of the cup product of representing cocycles
(`TauCeti.hochschildBimoduleCohomology.cup_mk_mk`). -/
def cup (p q n : ℕ) (h : p + q = n) :
    hochschildBimoduleCohomology R A A p →ₗ[R] hochschildBimoduleCohomology R A A q →ₗ[R]
      hochschildBimoduleCohomology R A A n :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂ (cupComplex R A) d_cupComplex p q n h

/-- **The cup product on classes**: the cup product of the classes of two cocycles is the class of
their cup product. -/
@[simp]
theorem cup_mk_mk {p q n : ℕ} (h : p + q = n) (f : hochschildBimoduleCocycles R A A p)
    (g : hochschildBimoduleCocycles R A A q) :
    cup R A p q n h (mk R A A p f) (mk R A A q g) =
      mk R A A n ⟨hochschildCupProduct R A p q n h f g,
        hochschildCupProduct_mem_hochschildBimoduleCocycles h f.property g.property⟩ := by
  have hd {k : ℕ} (ψ : hochschildBimoduleCocycles R A A k) :
      ((hochschildBimoduleCochainComplex R A A).d k (k + 1)).hom
        ((hochschildBimoduleCochainComplexXIso R A A k).inv ψ) = 0 := by
    rw [hochschildBimoduleCochainComplex_d_eq_zero_iff, Iso.inv_hom_id_apply]
    exact ψ.property
  have hfg : ((hochschildBimoduleCochainComplex R A A).d n (n + 1)).hom
      (cupComplex R A p q n h ((hochschildBimoduleCochainComplexXIso R A A p).inv f)
        ((hochschildBimoduleCochainComplexXIso R A A q).inv g)) = 0 := by
    rw [d_cupComplex, hd, hd, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  rw [mk_eq_homologyπ R A A f ((hochschildBimoduleCochainComplex R A A).moduleCatCyclesMk _
      (p + 1) (by simp) (hd f)) (by simp),
    mk_eq_homologyπ R A A g ((hochschildBimoduleCochainComplex R A A).moduleCatCyclesMk _
      (q + 1) (by simp) (hd g)) (by simp),
    mk_eq_homologyπ R A A _ ((hochschildBimoduleCochainComplex R A A).moduleCatCyclesMk _
      (n + 1) (by simp) hfg) (by rw [iCycles_moduleCatCyclesMk, cupComplex_apply]; simp)]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk (h := h) ..

/-- **Associativity** of the cup product on Hochschild cohomology. -/
theorem cup_assoc {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l)
    (h₄ : p + l = n) (α : hochschildBimoduleCohomology R A A p)
    (β : hochschildBimoduleCohomology R A A q) (γ : hochschildBimoduleCohomology R A A r) :
    cup R A m r n h₂ (cup R A p q m h₁ α β) γ = cup R A p l n h₄ α (cup R A q r l h₃ β γ) :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
    (cupComplex_assoc h₁ h₂ h₃ h₄) α β γ

variable (R A) in
/-- The **unit class** of Hochschild cohomology: the class in `HH⁰(A, A)` of the degree-zero
cocycle `1`, which is central. -/
def one : hochschildBimoduleCohomology R A A 0 :=
  ((hochschildBimoduleCochainComplex R A A).homologyπ 0).hom
    ((hochschildBimoduleCochainComplex R A A).moduleCatCyclesMk oneComplex 1 (by simp) d_oneComplex)

variable (R A) in
/-- The unit class is the class of the cocycle `1`. -/
theorem one_def : one R A = mk R A A 0 ⟨MultilinearMap.constOfIsEmpty (RingHom.id R)
    (fun _ : Fin 0 ↦ A) 1, (mem_hochschildBimoduleCocycles_zero_iff _).2 fun x ↦ by simp⟩ := by
  symm
  exact mk_eq_homologyπ R A A _ _ (by simp [oneComplex])

/-- The unit class is a left unit for the cup product on Hochschild cohomology. -/
@[simp]
theorem one_cup {q : ℕ} (β : hochschildBimoduleCohomology R A A q) :
    cup R A 0 q q (zero_add q) (one R A) β = β :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_left _ _ _ d_oneComplex
    oneComplex_cupComplex β

/-- The unit class is a right unit for the cup product on Hochschild cohomology. -/
@[simp]
theorem cup_one {p : ℕ} (α : hochschildBimoduleCohomology R A A p) :
    cup R A p 0 p (add_zero p) α (one R A) = α :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_right _ _ _ d_oneComplex
    cupComplex_oneComplex α

end hochschildBimoduleCohomology

end Cohomology

end TauCeti
