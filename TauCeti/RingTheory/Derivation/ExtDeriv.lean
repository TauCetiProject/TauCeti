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

## Main results

* `TauCeti.ExteriorAlgebra.isDGAlgebra_restrictScalarsIntegerGrading`: an endomorphism of `⋀Ω`
  raising the exterior degree by one, squaring to zero and satisfying the graded Leibniz rule
  written with the grade involution makes `⋀Ω` a differential graded algebra.
* `ExteriorAlgebra.map_map_eq_zero_of_span_eq_top`: an endomorphism of `⋀Ω` raising the
  exterior degree by one and satisfying the graded Leibniz rule squares to zero as soon as its
  square kills functions and a spanning family of one-forms.
* `Derivation.IsExtDeriv.leibniz_involute`: the graded Leibniz rule
  `D (x * y) = D x * y + involute x * D y` for all `x`, not only homogeneous ones.
* `Derivation.IsExtDeriv.map_mem_exteriorPower`: `D` maps `⋀ⁿΩ` into `⋀ⁿ⁺¹Ω`.
* `Derivation.IsExtDeriv.map_ι_d`: `D` kills the exact `1`-forms `d a`.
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
    TauCeti.DGAlgHom hD.toIsDGAlgebra hB where
  toGradedAlgHom :=
    { toAlgHom := F, map_mem := algHom_mem_of_mem_restrictScalarsIntegerGrading F hv h₀ h₁ }
  map_d' x := by
    have hmul (x y : ExteriorAlgebra A Ω) : dB (F x * F y) =
        dB (F x) * F y + F (involute (Q := (0 : QuadraticForm A Ω)) x) * dB (F y) := by
      induction x using DirectSum.Decomposition.inductionOn
        (restrictScalarsIntegerGrading R A Ω) with
      | zero => simp
      | homogeneous x =>
        rw [hB.leibniz (algHom_mem_of_mem_restrictScalarsIntegerGrading F hv h₀ h₁ x.property),
          involute_of_mem_restrictScalarsIntegerGrading x.property, Units.smul_def,
          Units.smul_def, map_zsmul, smul_mul_assoc]
      | add x x' hx hx' =>
        simp only [map_add, add_mul, hx, hx']
        abel
    -- The graded algebra homomorphism built here has underlying function `F`.
    change dB (F x) = F (D x)
    induction x using ExteriorAlgebra.induction_of_span_eq_top hv with
    | algebraMap a => rw [hd₀, hD.map_algebraMap_eq_ι]
    | ι i => exact hd₁ i
    | mul x y hx hy => rw [map_mul, hmul, hx, hy, hD.leibniz_involute, map_add, map_mul, map_mul]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The morphism of differential graded algebras `hD.toDGAlgHom hB F` is `F` on elements. -/
@[simp]
theorem toDGAlgHom_apply (hD : d.IsExtDeriv D) (hB : TauCeti.IsDGAlgebra ℬ dB)
    (F : ExteriorAlgebra A Ω →ₐ[R] B) {v : ι → Ω} (hv : Submodule.span A (Set.range v) = ⊤)
    (h₀ : ∀ a, F (algebraMap A _ a) ∈ ℬ 0) (h₁ : ∀ i, F (ExteriorAlgebra.ι A (v i)) ∈ ℬ 1)
    (hd₀ : ∀ a, dB (F (algebraMap A _ a)) = F (ExteriorAlgebra.ι A (d a)))
    (hd₁ : ∀ i, dB (F (ExteriorAlgebra.ι A (v i))) = F (D (ExteriorAlgebra.ι A (v i))))
    (x : ExteriorAlgebra A Ω) : hD.toDGAlgHom hB F hv h₀ h₁ hd₀ hd₁ x = F x :=
  (rfl)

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
