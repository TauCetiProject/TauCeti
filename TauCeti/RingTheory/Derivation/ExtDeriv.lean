/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import TauCeti.Algebra.Homology.DG.Algebra.Hom.Adjoin
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior derivatives extending a derivation

Let `d : A → Ω` be a derivation of a commutative `R`-algebra `A` into an `A`-module `Ω`. An
*exterior derivative* extending `d` is an `R`-linear endomorphism `D` of the exterior algebra
`⋀Ω = ExteriorAlgebra A Ω` which is `d` on functions, satisfies the graded Leibniz rule
`D (x ∧ y) = D x ∧ y + (-1) ^ |x| x ∧ D y`, raises the exterior degree by one, and squares to zero
(`Derivation.IsExtDeriv`). That is, `D` makes `⋀Ω`, graded by exterior degree, a differential graded
`R`-algebra (`TauCeti.IsDGAlgebra`), and it is `d` in degree zero.
The algebraic exterior derivative on the Kähler forms of a commutative algebra and the exterior
derivative on the universally finite differential forms of a dagger algebra are both of this kind.

Stating results for any exterior derivative rather than for one construction lets a single
argument serve both the algebraic de Rham complex of a smooth algebra and the overconvergent de
Rham complex of its weak completion, for instance the de Rham complex of a module with integrable
connection.

## Main definitions

* `Derivation.IsExtDeriv d D`: `D` is an exterior derivative on `⋀Ω` extending `d`.
* `Derivation.extendOneForms`: the extension to `⋀Ω` of a derivation `d : A → Ω` and an `R`-linear
  map `d₁ : Ω → ⋀²Ω` with `d₁ (a • ω) = da ∧ ω + a • d₁ ω`.

* `Derivation.leibnizAction d`: the action `a • (ω, η) = (a • ω, da ∧ ω + a • η)` of `A` on
  `Ω × ⋀Ω`, for which `ω ↦ (ω, D ω)` is semilinear.

## Main results

* `TauCeti.ExteriorAlgebra.isDGAlgebra_restrictScalarsIntegerGrading`: an endomorphism of `⋀Ω`
  raising the exterior degree by one, squaring to zero and satisfying the graded Leibniz rule
  written with the grade involution makes `⋀Ω` a differential graded algebra.
* `ExteriorAlgebra.map_map_eq_zero_of_span_eq_top`: an endomorphism of `⋀Ω` raising the
  exterior degree by one and satisfying the graded Leibniz rule squares to zero as soon as its
  square kills functions and a spanning family of one-forms.
* `ExteriorAlgebra.map_mem_exteriorPower_two_of_span_eq_top`: a derivative of one-forms takes values
  in the two-forms as soon as it does on a spanning family.
* `Derivation.isExtDeriv_extendOneForms`: the extension is an exterior derivative as soon as `d₁`
  kills the exact one-forms and a spanning family of one-forms.
* `Derivation.exists_isExtDeriv_of_semilinearMap`: an exterior derivative killing a spanning family
  of one-forms `v i` exists as soon as some semilinear map `Ω → Ω × ⋀Ω` for `d.leibnizAction` sends
  `v i` to `(v i, 0)` and `d a` to `(d a, 0)`.
* `Derivation.IsExtDeriv.leibniz_involute`: the graded Leibniz rule
  `D (x * y) = D x * y + involute x * D y` for all `x`, not only homogeneous ones.
* `Derivation.IsExtDeriv.map_mem_exteriorPower`: `D` maps `⋀ⁿΩ` into `⋀ⁿ⁺¹Ω`.
* `Derivation.IsExtDeriv.map_ι_d`: `D` kills the exact `1`-forms `d a`.
* `Derivation.IsExtDeriv.map_ιMulti_eq_zero`: exterior products of closed one-forms are closed.
* `Derivation.IsExtDeriv.leibniz_smul`: the Leibniz rule `D (a • x) = da ∧ x + a • D x` for a
  function `a`.
* `Derivation.IsExtDeriv.apply_semilinearMap`: the map of forms `ExteriorAlgebra.semilinearMap φ`
  induced by a semilinear map of one-forms `φ` commutes with exterior derivatives as soon as it
  does on functions and on one-forms.
* `Derivation.IsExtDeriv.toDGAlgHom`: a homomorphism of algebras from `⋀Ω` to a differential graded
  algebra is a morphism of differential graded algebras as soon as it preserves degrees and
  commutes with the differentials on functions and on a spanning family of one-forms.
-/

public section

open CliffordAlgebra TauCeti.ExteriorAlgebra

variable {R A Ω : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]

namespace TauCeti.ExteriorAlgebra

/-- An `R`-linear endomorphism of `⋀Ω` which raises the exterior degree by one, squares to zero
and satisfies the graded Leibniz rule `D (x * y) = D x * y + involute x * D y` makes `⋀Ω` a
differential graded `R`-algebra. -/
theorem isDGAlgebra_restrictScalarsIntegerGrading
    {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}
    (map_mem : ∀ {n : ℕ} {x : ExteriorAlgebra A Ω}, x ∈ ⋀[A]^n Ω → D x ∈ ⋀[A]^(n + 1) Ω)
    (sq_zero : ∀ x, D (D x) = 0)
    (leibniz : ∀ x y, D (x * y) = D x * y + involute (Q := (0 : QuadraticForm A Ω)) x * D y) :
    TauCeti.IsDGAlgebra (restrictScalarsIntegerGrading R A Ω) D where
  map_mem hx := by
    simpa using map_mem_integerGrading_of_map_mem_exteriorPower D 1 map_mem
      (mem_restrictScalarsIntegerGrading_iff.mp hx)
  sq_zero := sq_zero
  leibniz hx y := by
    rw [leibniz, involute_of_mem_restrictScalarsIntegerGrading hx, smul_mul_assoc]

end TauCeti.ExteriorAlgebra

namespace ExteriorAlgebra

/-- An `R`-linear endomorphism `D` of `⋀Ω` which raises the exterior degree by one and satisfies
the graded Leibniz rule `D (x * y) = D x * y + involute x * D y` squares to zero as soon as `D ∘ D`
kills functions and a family of one-forms spanning `Ω`. -/
theorem map_map_eq_zero_of_span_eq_top {ι : Type*} {v : ι → Ω}
    (hv : Submodule.span A (Set.range v) = ⊤)
    {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}
    (map_mem : ∀ {n : ℕ} {x : ExteriorAlgebra A Ω}, x ∈ ⋀[A]^n Ω → D x ∈ ⋀[A]^(n + 1) Ω)
    (leibniz : ∀ x y, D (x * y) = D x * y + involute (Q := (0 : QuadraticForm A Ω)) x * D y)
    (map_map_algebraMap : ∀ a : A, D (D (algebraMap A _ a)) = 0)
    (map_map_ι : ∀ i, D (D (ExteriorAlgebra.ι A (v i))) = 0) (x : ExteriorAlgebra A Ω) :
    D (D x) = 0 := by
  have hD (x : ExteriorAlgebra A Ω) : D (involute (Q := (0 : QuadraticForm A Ω)) x) =
      -involute (Q := (0 : QuadraticForm A Ω)) (D x) := by
    simpa using ExteriorAlgebra.map_involute_of_map_mem_exteriorPower D 1 map_mem x
  induction x using ExteriorAlgebra.induction_of_span_eq_top hv with
  | algebraMap a => exact map_map_algebraMap a
  | ι i => exact map_map_ι i
  | mul x y hx hy =>
    simp only [leibniz, map_add, hD, involute_involute, hx, hy, zero_mul, mul_zero, neg_mul]
    abel
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- Let `d₁ : Ω → ⋀Ω` be an additive map with `d₁ (a • ω) = da ∧ ω + a • d₁ ω` for a function
`d : A → Ω`. Its values are two-forms as soon as those on a family spanning `Ω` are. -/
theorem map_mem_exteriorPower_two_of_span_eq_top {F ι : Type*} [FunLike F Ω (ExteriorAlgebra A Ω)]
    [AddMonoidHomClass F Ω (ExteriorAlgebra A Ω)] {d : A → Ω} {d₁ : F}
    (hsmul : ∀ (a : A) (ω : Ω),
      d₁ (a • ω) = ExteriorAlgebra.ι A (d a) * ExteriorAlgebra.ι A ω + a • d₁ ω)
    {v : ι → Ω} (hv : Submodule.span A (Set.range v) = ⊤) (h : ∀ i, d₁ (v i) ∈ ⋀[A]^2 Ω) (ω : Ω) :
    d₁ ω ∈ ⋀[A]^2 Ω := by
  induction (hv ▸ Submodule.mem_top : ω ∈ Submodule.span A (Set.range v)) using
    Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨i, rfl⟩ := hω
    exact h i
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a ω _ hω =>
    rw [hsmul]
    exact add_mem (SetLike.mul_mem_graded (ι_mem_exteriorPower_one _) (ι_mem_exteriorPower_one _))
      (Submodule.smul_mem _ a hω)

end ExteriorAlgebra

namespace Derivation

/-- `D` is an *exterior derivative* on `⋀Ω` extending the derivation `d : A → Ω`: it makes `⋀Ω`,
graded by exterior degree, a differential graded `R`-algebra, so it raises the degree by one,
squares to zero and satisfies the graded Leibniz rule, and it is `d` on functions. -/
structure IsExtDeriv (d : Derivation R A Ω)
    (D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω) : Prop
    extends TauCeti.IsDGAlgebra (restrictScalarsIntegerGrading R A Ω) D where
  /-- On functions the exterior derivative is `d`. -/
  map_algebraMap_eq_ι (a : A) :
    D (algebraMap A (ExteriorAlgebra A Ω) a) = ExteriorAlgebra.ι A (d a)

section Construction

/-! ### Extending a derivation and a derivative of one-forms -/

variable (d : Derivation R A Ω) (d₁ : Ω →ₗ[R] ExteriorAlgebra A Ω)
  (hsmul : ∀ (a : A) (ω : Ω),
    d₁ (a • ω) = ExteriorAlgebra.ι A (d a) * ExteriorAlgebra.ι A ω + a • d₁ ω)
  (hmem : ∀ ω, d₁ ω ∈ ⋀[A]^2 Ω)

/-- The extension to `⋀Ω` of a derivation `d : A → Ω` and an `R`-linear map `d₁ : Ω → ⋀²Ω` with
`d₁ (a • ω) = da ∧ ω + a • d₁ ω`: the `R`-linear endomorphism which is `d` on functions and `d₁` on
one-forms and satisfies the graded Leibniz rule `Derivation.extendOneForms_mul`. -/
noncomputable def extendOneForms : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω :=
  ExteriorAlgebra.liftTwistedDerivation (involute (Q := (0 : QuadraticForm A Ω)))
    ((ExteriorAlgebra.ι A).compDer d)
    (fun a ω ↦ by simpa using ExteriorAlgebra.ι_mul_eq_involute_mul (d a) (ExteriorAlgebra.ι A ω))
    d₁ (fun a ω ↦ by simpa using hsmul a ω)
    (fun ω ↦ ExteriorAlgebra.mul_ι_add_involute_ι_mul_of_mem_exteriorPower even_two (hmem ω) ω)

/-- On functions the extension is `d`. -/
@[simp]
theorem extendOneForms_algebraMap (a : A) :
    d.extendOneForms d₁ hsmul hmem (algebraMap A _ a) = ExteriorAlgebra.ι A (d a) := by
  simp [extendOneForms]

/-- The extension kills `1`. -/
@[simp]
theorem extendOneForms_one : d.extendOneForms d₁ hsmul hmem 1 = 0 := by
  simp [extendOneForms]

/-- On one-forms the extension is `d₁`. -/
@[simp]
theorem extendOneForms_ι (ω : Ω) :
    d.extendOneForms d₁ hsmul hmem (ExteriorAlgebra.ι A ω) = d₁ ω := by
  simp [extendOneForms]

/-- The graded Leibniz rule for the extension, with the sign given by the grade involution. -/
theorem extendOneForms_mul (x y : ExteriorAlgebra A Ω) :
    d.extendOneForms d₁ hsmul hmem (x * y) = d.extendOneForms d₁ hsmul hmem x * y +
      involute (Q := (0 : QuadraticForm A Ω)) x * d.extendOneForms d₁ hsmul hmem y :=
  ExteriorAlgebra.liftTwistedDerivation_mul _ _ _ _ _ _ x y

/-- The Leibniz rule for multiplication by a function: `D (a • x) = da ∧ x + a • D x`. -/
@[simp]
theorem extendOneForms_smul (a : A) (x : ExteriorAlgebra A Ω) :
    d.extendOneForms d₁ hsmul hmem (a • x) =
      ExteriorAlgebra.ι A (d a) * x + a • d.extendOneForms d₁ hsmul hmem x := by
  simp [extendOneForms]

variable {d d₁} in
/-- The extension is the only `R`-linear endomorphism of `⋀Ω` which is `d` on functions and `d₁` on
one-forms and satisfies the graded Leibniz rule. -/
theorem extendOneForms_unique {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}
    (h_algebraMap : ∀ a : A, D (algebraMap A _ a) = ExteriorAlgebra.ι A (d a))
    (h_ι : ∀ ω, D (ExteriorAlgebra.ι A ω) = d₁ ω)
    (h_mul : ∀ x y, D (x * y) = D x * y + involute (Q := (0 : QuadraticForm A Ω)) x * D y) :
    D = d.extendOneForms d₁ hsmul hmem :=
  ExteriorAlgebra.liftTwistedDerivation_unique _ _ _ _ _ _ h_algebraMap h_ι h_mul

/-- The extension raises the exterior degree by one. -/
theorem extendOneForms_mem_exteriorPower {n : ℕ} {x : ExteriorAlgebra A Ω} (hx : x ∈ ⋀[A]^n Ω) :
    d.extendOneForms d₁ hsmul hmem x ∈ ⋀[A]^(n + 1) Ω :=
  ExteriorAlgebra.liftTwistedDerivation_mem_exteriorPower _ _ _ _ _ _ (r := 1)
    (fun ω ↦ by rw [involute_ι]; exact neg_mem (ι_mem_exteriorPower_one ω))
    (fun _ ↦ ι_mem_exteriorPower_one _) hmem hx

/-- The extension of `d` and `d₁` is an exterior derivative as soon as `d₁` kills the exact
one-forms `d a` and the one-forms of a family spanning `Ω`. -/
theorem isExtDeriv_extendOneForms (hd : ∀ a, d₁ (d a) = 0) {ι : Type*} {v : ι → Ω}
    (hv : Submodule.span A (Set.range v) = ⊤) (h : ∀ i, d₁ (v i) = 0) :
    d.IsExtDeriv (d.extendOneForms d₁ hsmul hmem) where
  toIsDGAlgebra := isDGAlgebra_restrictScalarsIntegerGrading
    (d.extendOneForms_mem_exteriorPower d₁ hsmul hmem)
    (ExteriorAlgebra.map_map_eq_zero_of_span_eq_top hv
      (d.extendOneForms_mem_exteriorPower d₁ hsmul hmem) (d.extendOneForms_mul d₁ hsmul hmem)
      (fun a ↦ by simp [hd]) fun i ↦ by simp [h])
    (d.extendOneForms_mul d₁ hsmul hmem)
  map_algebraMap_eq_ι := d.extendOneForms_algebraMap d₁ hsmul hmem

end Construction

section Semilinear

/-! ### Exterior derivatives from semilinear maps

A derivative of one-forms is not linear over functions, so the universal property of a module of
differentials does not provide it directly. It provides the map `ω ↦ (ω, D ω)`, which is semilinear
for the action `Derivation.leibnizAction`. -/

variable (d : Derivation R A Ω)

/-- The action `a • (ω, η) = (a • ω, da ∧ ω + a • η)` of `A` on `Ω × ⋀Ω`. A map `D` on one-forms
satisfies the Leibniz rule `D (a • ω) = da ∧ ω + a • D ω` exactly when `ω ↦ (ω, D ω)` is semilinear
for this action. -/
noncomputable def leibnizAction : A →+* Module.End R (Ω × ExteriorAlgebra A Ω) where
  toFun a :=
    { toFun p := (a • p.1, ExteriorAlgebra.ι A (d a) * ExteriorAlgebra.ι A p.1 + a • p.2)
      map_add' p q := Prod.ext (smul_add ..) <| by simp [mul_add, add_add_add_comm]
      map_smul' r p := Prod.ext (smul_comm ..) <| by
        simp [smul_comm a r, LinearMap.map_smul_of_tower] }
  map_one' := LinearMap.ext fun p ↦ by simp
  map_zero' := LinearMap.ext fun p ↦ by simp
  map_add' a b := LinearMap.ext fun p ↦ Prod.ext (add_smul ..) <| by
    simp [add_smul, add_mul, add_add_add_comm]
  map_mul' a b := LinearMap.ext fun p ↦ Prod.ext (mul_smul ..) <| by
    simp [mul_smul, add_mul, add_assoc, add_left_comm]

@[simp]
theorem leibnizAction_apply (a : A) (p : Ω × ExteriorAlgebra A Ω) :
    d.leibnizAction a p =
      (a • p.1, ExteriorAlgebra.ι A (d a) * ExteriorAlgebra.ι A p.1 + a • p.2) :=
  (rfl)

/-- The map `a ↦ (d a, 0)` is a derivation for the action `d.leibnizAction`, since
`da ∧ db + db ∧ da = 0`. -/
theorem leibnizAction_leibniz (a b : A) :
    (d (a * b), (0 : ExteriorAlgebra A Ω)) =
      d.leibnizAction a (d b, 0) + d.leibnizAction b (d a, 0) := by
  simp

/-- **Existence of exterior derivatives.** Let `v` be a family of one-forms spanning `Ω`. If a
semilinear map `G : Ω → Ω × ⋀Ω` for the action `d.leibnizAction` sends each `v i` to `(v i, 0)` and
each `d a` to `(d a, 0)`, then there is an exterior derivative extending `d` which kills the
`v i`. -/
theorem exists_isExtDeriv_of_semilinearMap {ι : Type*} {v : ι → Ω}
    (hv : Submodule.span A (Set.range v) = ⊤)
    (G : Ω →ₛₗ[d.leibnizAction] Ω × ExteriorAlgebra A Ω) (hG : ∀ i, G (v i) = (v i, 0))
    (hd : ∀ a, G (d a) = (d a, 0)) :
    ∃ D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω,
      d.IsExtDeriv D ∧ ∀ i, D (ExteriorAlgebra.ι A (v i)) = 0 := by
  have hfst (ω : Ω) : (G ω).1 = ω := by
    induction (hv ▸ Submodule.mem_top : ω ∈ Submodule.span A (Set.range v)) using
      Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨i, rfl⟩ := hω
      rw [hG]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a ω _ hω => simp [hω]
  have hsmul (a : A) (ω : Ω) :
      (G (a • ω)).2 = ExteriorAlgebra.ι A (d a) * ExteriorAlgebra.ι A ω + a • (G ω).2 := by
    simp [hfst]
  let d₁ : Ω →ₗ[R] ExteriorAlgebra A Ω :=
    { toFun ω := (G ω).2
      map_add' x y := by simp
      map_smul' r ω := by rw [← algebraMap_smul A r ω, hsmul]; simp }
  have hv₁ (i : ι) : d₁ (v i) = 0 := congrArg Prod.snd (hG i)
  have hmem := ExteriorAlgebra.map_mem_exteriorPower_two_of_span_eq_top (d₁ := d₁) hsmul hv
    fun i ↦ by simp [hv₁]
  exact ⟨d.extendOneForms d₁ hsmul hmem,
    d.isExtDeriv_extendOneForms d₁ hsmul hmem (fun a ↦ congrArg Prod.snd (hd a)) hv hv₁,
    fun i ↦ by rw [extendOneForms_ι, hv₁]⟩

end Semilinear

namespace IsExtDeriv

variable {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}

/-- **The graded Leibniz rule** `D (x * y) = D x * y + involute x * D y`, with the sign
`(-1) ^ |x|` given by the grade involution, for every `x`. -/
theorem leibniz_involute (hD : d.IsExtDeriv D) (x y : ExteriorAlgebra A Ω) :
    D (x * y) = D x * y + involute (Q := (0 : QuadraticForm A Ω)) x * D y := by
  induction x using DirectSum.Decomposition.inductionOn (restrictScalarsIntegerGrading R A Ω) with
  | zero => simp
  | homogeneous x =>
    rw [hD.leibniz x.property, involute_of_mem_restrictScalarsIntegerGrading x.property,
      smul_mul_assoc]
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; abel

/-- An exterior derivative raises the exterior degree by one. -/
theorem map_mem_exteriorPower (hD : d.IsExtDeriv D) {n : ℕ} {x : ExteriorAlgebra A Ω}
    (hx : x ∈ ⋀[A]^n Ω) : D x ∈ ⋀[A]^(n + 1) Ω := by
  have h := hD.map_mem (p := n) (mem_restrictScalarsIntegerGrading_natCast.mpr hx)
  rwa [← Nat.cast_succ, mem_restrictScalarsIntegerGrading_natCast] at h

/-- An exterior derivative kills the exact `1`-forms `d a`. -/
theorem map_ι_d (hD : d.IsExtDeriv D) (a : A) : D (ExteriorAlgebra.ι A (d a)) = 0 := by
  rw [← hD.map_algebraMap_eq_ι, hD.sq_zero]

/-- The exterior product of closed one-forms is closed. -/
theorem map_ιMulti_eq_zero (hD : d.IsExtDeriv D) {n : ℕ} (v : Fin n → Ω)
    (hv : ∀ i, D (ExteriorAlgebra.ι A (v i)) = 0) : D (ExteriorAlgebra.ιMulti A n v) = 0 := by
  induction n with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply, hD.map_one_eq_zero]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    exact hD.toIsNonUnitalDGAlgebra.map_mul_eq_zero_of_map_eq_zero (hv 0) (ih _ fun i ↦ hv i.succ)

/-- The Leibniz rule for multiplication by a function: `D (a • x) = da ∧ x + a • D x`. -/
theorem leibniz_smul (hD : d.IsExtDeriv D) (a : A) (x : ExteriorAlgebra A Ω) :
    D (a • x) = ExteriorAlgebra.ι A (d a) * x + a • D x := by
  rw [Algebra.smul_def, hD.leibniz_involute, hD.map_algebraMap_eq_ι, AlgHom.commutes,
    ← Algebra.smul_def]

section DGAlgHom

variable {B ι : Type*} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
  {dB : B →ₗ[R] B}

/-- A homomorphism of `R`-algebras `F` from `⋀Ω`, with an exterior derivative `D` extending `d`, to
a differential graded `R`-algebra, as a morphism of differential graded algebras. It is enough that
`F` preserves degrees and commutes with the differentials on functions and on a family of one-forms
`v` spanning `Ω`. -/
noncomputable def toDGAlgHom (hD : d.IsExtDeriv D) (hB : TauCeti.IsDGAlgebra ℬ dB)
    (F : ExteriorAlgebra A Ω →ₐ[R] B) {v : ι → Ω} (hv : Submodule.span A (Set.range v) = ⊤)
    (h₀ : ∀ a, F (algebraMap A _ a) ∈ ℬ 0) (h₁ : ∀ i, F (ExteriorAlgebra.ι A (v i)) ∈ ℬ 1)
    (hd₀ : ∀ a, dB (F (algebraMap A _ a)) = F (ExteriorAlgebra.ι A (d a)))
    (hd₁ : ∀ i, dB (F (ExteriorAlgebra.ι A (v i))) = F (D (ExteriorAlgebra.ι A (v i)))) :
    TauCeti.DGAlgHom hD.toIsDGAlgebra hB :=
  TauCeti.DGAlgHom.ofAdjoinRangeEqTop (deg := Sum.elim (fun _ ↦ 0) fun _ ↦ 1) hD.toIsDGAlgebra hB F
    (ExteriorAlgebra.adjoin_range_sumElim_eq_top_of_span_eq_top R hv)
    (Sum.rec algebraMap_mem_restrictScalarsIntegerGrading_zero
      fun i ↦ ι_mem_restrictScalarsIntegerGrading_one (v i))
    (Sum.rec h₀ h₁) (Sum.rec (fun a ↦ by simp [hd₀, hD.map_algebraMap_eq_ι]) hd₁)

/-- The morphism of differential graded algebras `hD.toDGAlgHom hB F` is `F` on elements. -/
@[simp]
theorem toDGAlgHom_apply (hD : d.IsExtDeriv D) (hB : TauCeti.IsDGAlgebra ℬ dB)
    (F : ExteriorAlgebra A Ω →ₐ[R] B) {v : ι → Ω} (hv : Submodule.span A (Set.range v) = ⊤)
    (h₀ : ∀ a, F (algebraMap A _ a) ∈ ℬ 0) (h₁ : ∀ i, F (ExteriorAlgebra.ι A (v i)) ∈ ℬ 1)
    (hd₀ : ∀ a, dB (F (algebraMap A _ a)) = F (ExteriorAlgebra.ι A (d a)))
    (hd₁ : ∀ i, dB (F (ExteriorAlgebra.ι A (v i))) = F (D (ExteriorAlgebra.ι A (v i))))
    (x : ExteriorAlgebra A Ω) : hD.toDGAlgHom hB F hv h₀ h₁ hd₀ hd₁ x = F x := by
  rw [toDGAlgHom, TauCeti.DGAlgHom.coe_ofAdjoinRangeEqTop]

end DGAlgHom

section Semilinear

variable {S B Ω' : Type*} [CommRing S] [CommRing B] [Algebra S B]
  [AddCommGroup Ω'] [Module B Ω'] [Module S Ω'] [IsScalarTower S B Ω']
  {d' : Derivation S B Ω'} {D' : ExteriorAlgebra B Ω' →ₗ[S] ExteriorAlgebra B Ω'}
  {g : A →+* B} {φ : Ω →ₛₗ[g] Ω'}

/-- The map of forms `ExteriorAlgebra.semilinearMap φ` induced by a `g`-semilinear map of one-forms
`φ : Ω → Ω'` commutes with the exterior derivatives as soon as `φ (d a) = d' (g a)` for every
function `a` and the two exterior derivatives agree on the images of one-forms. Both
`D' ∘ semilinearMap φ` and `semilinearMap φ ∘ D` satisfy the graded Leibniz rule, so they agree
once they agree on generators. -/
theorem apply_semilinearMap (hD : d.IsExtDeriv D) (hD' : d'.IsExtDeriv D')
    (hφ : ∀ a, φ (d a) = d' (g a))
    (hι : ∀ ω, D' (ExteriorAlgebra.ι B (φ ω)) =
      ExteriorAlgebra.semilinearMap φ (D (ExteriorAlgebra.ι A ω)))
    (x : ExteriorAlgebra A Ω) :
    D' (ExteriorAlgebra.semilinearMap φ x) = ExteriorAlgebra.semilinearMap φ (D x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [ExteriorAlgebra.semilinearMap_algebraMap, hD'.map_algebraMap_eq_ι,
      hD.map_algebraMap_eq_ι, ExteriorAlgebra.semilinearMap_ι, hφ]
  | ι ω => rw [ExteriorAlgebra.semilinearMap_ι, hι]
  | mul x y hx hy =>
    rw [map_mul, hD'.leibniz_involute, hx, hy, ← ExteriorAlgebra.semilinearMap_involute,
      ← map_mul, ← map_mul, ← map_add, hD.leibniz_involute]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- If the exact one-forms `d a` span `Ω` over `A`, then any `g`-semilinear map `φ : Ω → Ω'` with
`φ (d a) = d' (g a)` intertwines `D` and `D'` on one-forms. -/
theorem map_ι_semilinearMap_of_span_range_eq_top (hD : d.IsExtDeriv D) (hD' : d'.IsExtDeriv D')
    (hspan : Submodule.span A (Set.range d) = ⊤) (hφ : ∀ a, φ (d a) = d' (g a)) (ω : Ω) :
    D' (ExteriorAlgebra.ι B (φ ω)) =
      ExteriorAlgebra.semilinearMap φ (D (ExteriorAlgebra.ι A ω)) := by
  refine Submodule.span_induction (p := fun ω _ ↦ D' (ExteriorAlgebra.ι B (φ ω)) =
    ExteriorAlgebra.semilinearMap φ (D (ExteriorAlgebra.ι A ω))) ?_ ?_ ?_ ?_
    (hspan.symm ▸ Submodule.mem_top : ω ∈ Submodule.span A (Set.range d))
  · rintro _ ⟨a, rfl⟩
    rw [hφ, hD'.map_ι_d, hD.map_ι_d, map_zero]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro a x _ hx
    simp only [map_smulₛₗ, RingHom.id_apply, hD'.leibniz_smul, hD.leibniz_smul, map_add,
      map_mul, ExteriorAlgebra.semilinearMap_smul, ExteriorAlgebra.semilinearMap_ι, hφ, hx]

end Semilinear

end IsExtDeriv

end Derivation
