/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading
public import TauCeti.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Kaehler.MapSemilinear
public import TauCeti.RingTheory.Derivation.ExtDeriv
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
import TauCeti.Algebra.Homology.DG.Module.Right.Defs
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The algebraic de Rham complex of a commutative algebra

For an algebra `S` over a commutative ring `R`, the exterior algebra `ExteriorAlgebra S Ω[S⁄R]` of
its module of Kähler differentials carries a unique `R`-linear exterior differential `extDeriv R S`
extending `KaehlerDifferential.D R S` in degree zero, annihilating exact `1`-forms `D R S s`, and
satisfying the graded Leibniz rule

`extDeriv R S (x * y) = extDeriv R S x * y + involute x * extDeriv R S y`.

Equipped with the cohomological `ℤ`-grading
`TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R]`, obtained by restricting
scalars from `TauCeti.ExteriorAlgebra.integerGrading S Ω[S⁄R]` to `R`, this makes
`ExteriorAlgebra S Ω[S⁄R]` a differential graded `R`-algebra (`isDGAlgebra R S`), valid in
arbitrary characteristic without smoothness or finiteness assumptions on `R → S`.

We prove the universal property (`liftDGAlgHom`, `dgAlgHom_ext`) of the algebraic de Rham complex
for `R`-algebra maps `f : S →ₐ[R] B` into a differential graded `R`-algebra `(B, ℬ, dB)` whose
values lie in degree zero, commute with the differentials `dB (f t)`, and have square-zero
differentials `dB (f s) * dB (f s) = 0`; and establish covariant functoriality (`map`) along
arbitrary `R`-algebra homomorphisms, acting on `1`-forms through
`KaehlerDifferential.mapSemilinear` (`map_ι`).

## Main definitions

* `TauCeti.KaehlerDeRham.extDeriv R S`: the algebraic exterior derivative on
  `ExteriorAlgebra S Ω[S⁄R]`, as an `R`-linear endomorphism.
* `TauCeti.KaehlerDeRham.liftDGAlgHom`: universal property lifting an `R`-algebra homomorphism
  `f : S →ₐ[R] B` into degree zero of a DG `R`-algebra `(B, ℬ, dB)` with
  `f s * dB (f t) = dB (f t) * f s` and `dB (f s) * dB (f s) = 0` to a morphism of DG `R`-algebras
  out of `ExteriorAlgebra S Ω[S⁄R]`.
* `TauCeti.KaehlerDeRham.map`: functoriality of the algebraic de Rham DG algebra along an
  `R`-algebra homomorphism `A →ₐ[R] B`.
* `TauCeti.KaehlerDeRham.linearMap R A B`: for a tower `R → A → B`, the pullback of forms from `A`
  to `B` as an `A`-linear map.

## Main results

* `TauCeti.KaehlerDeRham.inductionOn`: algebra induction on `ExteriorAlgebra S Ω[S⁄R]` from degree
  zero (`algebraMap S _ s`) and exact `1`-forms (`ι (D R S s)`).
* `TauCeti.KaehlerDeRham.extDeriv_mul`, `extDeriv_mul_of_mem_exteriorPower`,
  `extDeriv_mul_of_mem_grading`: the graded Leibniz rule for `extDeriv R S`.
* `TauCeti.KaehlerDeRham.extDeriv_extDeriv`, `extDeriv_comp_extDeriv`: `extDeriv R S` squares to
  zero.
* `TauCeti.KaehlerDeRham.extDeriv_units_inv_smul_ι_D`: the logarithmic differential `u⁻¹ du` of a
  unit is closed.
* `TauCeti.KaehlerDeRham.isDGAlgebra`: `ExteriorAlgebra S Ω[S⁄R]` is a differential graded
  `R`-algebra under the restricted integer grading and `extDeriv R S`.
* `TauCeti.KaehlerDeRham.algebraMap_mem_range_extDeriv_iff`,
  `TauCeti.KaehlerDeRham.ι_mem_range_extDeriv_iff`: the exact forms of degree zero and one are `0`
  and the differentials `ds`.
* `TauCeti.KaehlerDeRham.extDeriv_unique`, `extDeriv_unique_of_isDGAlgebra`: uniqueness of the
  algebraic exterior derivative.
* `TauCeti.KaehlerDeRham.ringHom_ext`: two ring homomorphisms out of `ExteriorAlgebra S Ω[S⁄R]`
  agree if they agree on functions and on exact `1`-forms `db`.
* `TauCeti.KaehlerDeRham.dgAlgHom_ext`, `dgAlgHom_ext_iff`, `eq_liftDGAlgHom_iff`: two DG algebra
  morphisms out of `ExteriorAlgebra S Ω[S⁄R]` agree if and only if they agree on `S`, and
  uniqueness in the universal property of `liftDGAlgHom`.

## Implementation notes

To avoid division by `2` or basis hypotheses, `extDeriv R S` is constructed in two steps:

1. Using `TauCeti.KaehlerDifferential.liftOfKerTotal`, the `R`-linear map on `S →₀ S` sending
   `single x c` to `ι (D c) * ι (D x)` descends to `extDerivOne : Ω[S⁄R] →ₗ[R] ExteriorAlgebra S
   Ω[S⁄R]`, taking values in `⋀[S]^2 Ω[S⁄R]`, vanishing on `D x`, and satisfying
   `extDerivOne (s • ω) = ι (D s) * ι ω + s • extDerivOne ω`.
2. Applying `ExteriorAlgebra.liftTwistedDerivation` with twist `σ = involute`, degree-zero
   derivation `ι ∘ D R S`, and degree-one map `extDerivOne` extends this data to the odd graded
   `R`-linear derivation `extDeriv R S` without division by `2` or `SMul S` diamonds.

## References

* A. Grothendieck, *On the de Rham cohomology of algebraic varieties*, Publ. Math. IHÉS **29**
  (1966), 95–103.
* N. Bourbaki, *Algebra*, Chapter III, §10.
-/

public section

open CliffordAlgebra
open TauCeti.ExteriorAlgebra (restrictScalarsIntegerGrading)

namespace TauCeti.KaehlerDeRham

section Induction

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **Algebra induction on the algebraic de Rham complex `ExteriorAlgebra S Ω[S⁄R]`**: to prove a
predicate on `x : ExteriorAlgebra S Ω[S⁄R]`, it suffices to check it on degree-zero scalars
`algebraMap S _ s` and exact `1`-forms `ι (D R S s)`, and show closure under multiplication and
addition. -/
@[elab_as_elim]
theorem inductionOn {motive : ExteriorAlgebra S Ω[S⁄R] → Prop} (x : ExteriorAlgebra S Ω[S⁄R])
    (algebraMap : ∀ s : S, motive (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s))
    (ι_D : ∀ s : S, motive (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)))
    (mul : ∀ x y : ExteriorAlgebra S Ω[S⁄R], motive x → motive y → motive (x * y))
    (add : ∀ x y : ExteriorAlgebra S Ω[S⁄R], motive x → motive y → motive (x + y)) :
    motive x :=
  ExteriorAlgebra.induction_of_span_eq_top (KaehlerDifferential.span_range_derivation R S)
    algebraMap ι_D mul add x

/-- **Extensionality of ring homomorphisms out of the algebraic de Rham complex**: two ring
homomorphisms out of `ExteriorAlgebra S Ω[S⁄R]` agree as soon as they agree on functions
`algebraMap S _ a` and on exact `1`-forms `ι (D R S b)`. -/
theorem ringHom_ext {A : Type*} [Semiring A] {f g : ExteriorAlgebra S Ω[S⁄R] →+* A}
    (h_algebraMap : ∀ a : S, f (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) a) =
      g (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) a))
    (h_ι_D : ∀ b : S, f (ExteriorAlgebra.ι S (KaehlerDifferential.D R S b)) =
      g (ExteriorAlgebra.ι S (KaehlerDifferential.D R S b))) :
    f = g :=
  ExteriorAlgebra.ringHom_ext_of_span_eq_top (KaehlerDifferential.span_range_derivation R S)
    h_algebraMap h_ι_D

end Induction

/-! ### Construction of the exterior derivative -/

section Construction

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- Auxiliary `R`-linear map `(S →₀ S) →ₗ[R] ExteriorAlgebra S Ω[S⁄R]` sending `single x c` to
`ι (D c) * ι (D x)`. -/
private noncomputable def preExtDerivOne : (S →₀ S) →ₗ[R] ExteriorAlgebra S Ω[S⁄R] :=
  Finsupp.lsum R fun x : S ↦
    (LinearMap.mulRight R (ExteriorAlgebra.ι S (KaehlerDifferential.D R S x))).comp
      (((ExteriorAlgebra.ι S).restrictScalars R).comp (KaehlerDifferential.D R S).toLinearMap)

private theorem preExtDerivOne_single (x c : S) :
    preExtDerivOne R S (Finsupp.single x c) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D R S c) *
        ExteriorAlgebra.ι S (KaehlerDifferential.D R S x) := by
  simp [preExtDerivOne]

private theorem preExtDerivOne_smul (s : S) (v : S →₀ S) :
    preExtDerivOne R S (s • v) =
      s • preExtDerivOne R S v +
        ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) *
          ExteriorAlgebra.ι S (Finsupp.linearCombination S (KaehlerDifferential.D R S) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ ih₁ ih₂ =>
    simp only [smul_add, map_add, mul_add, ih₁, ih₂]
    abel
  | single x c =>
    simp [Finsupp.smul_single, preExtDerivOne_single, Derivation.leibniz, add_mul]

private theorem preExtDerivOne_eq_zero_of_mem_kerTotal {v : S →₀ S}
    (hv : v ∈ KaehlerDifferential.kerTotal R S) : preExtDerivOne R S v = 0 :=
  TauCeti.KaehlerDifferential.map_eq_zero_of_mem_kerTotal (preExtDerivOne R S)
    (fun _ _ ↦ by simp [preExtDerivOne_single])
    (fun _ _ ↦ by
      simp only [map_sub, map_add, preExtDerivOne_single, Derivation.map_one_eq_zero, map_zero,
        zero_mul, sub_zero]
      exact ExteriorAlgebra.ι_add_mul_swap _ _)
    (fun _ ↦ by simp [preExtDerivOne_single])
    (fun s v hker ih ↦ by simp [preExtDerivOne_smul, ih, hker])
    hv

/-- Auxiliary degree-one exterior derivative `Ω[S⁄R] →ₗ[R] ExteriorAlgebra S Ω[S⁄R]`. -/
private noncomputable def extDerivOne : Ω[S⁄R] →ₗ[R] ExteriorAlgebra S Ω[S⁄R] :=
  TauCeti.KaehlerDifferential.liftOfKerTotal R (preExtDerivOne R S)
    fun _ hv ↦ preExtDerivOne_eq_zero_of_mem_kerTotal R S hv

private theorem extDerivOne_D (x : S) :
    extDerivOne R S (KaehlerDifferential.D R S x) = 0 := by
  simp [extDerivOne, preExtDerivOne_single]

private theorem extDerivOne_smul (s : S) (ω : Ω[S⁄R]) :
    extDerivOne R S (s • ω) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) * ExteriorAlgebra.ι S ω +
        s • extDerivOne R S ω := by
  obtain ⟨v, rfl⟩ := KaehlerDifferential.linearCombination_surjective R S ω
  rw [← LinearMap.map_smul, extDerivOne,
    TauCeti.KaehlerDifferential.liftOfKerTotal_linearCombination,
    TauCeti.KaehlerDifferential.liftOfKerTotal_linearCombination, preExtDerivOne_smul, add_comm]

private theorem extDerivOne_mem_exteriorPower_two (ω : Ω[S⁄R]) :
    extDerivOne R S ω ∈ ⋀[S]^2 Ω[S⁄R] := by
  induction ω using KaehlerDifferential.inductionOn with
  | D x =>
    rw [extDerivOne_D]
    exact zero_mem _
  | smul s ω ih =>
    rw [extDerivOne_smul]
    exact add_mem
      (SetLike.mul_mem_graded (ExteriorAlgebra.ι_mem_exteriorPower_one _)
        (ExteriorAlgebra.ι_mem_exteriorPower_one _))
      (Submodule.smul_mem _ s ih)
  | add _ _ ih₁ ih₂ =>
    rw [map_add]
    exact add_mem ih₁ ih₂

/-- **The algebraic exterior derivative** on the algebraic de Rham algebra
`ExteriorAlgebra S Ω[S⁄R]`, the unique `R`-linear endomorphism extending
`KaehlerDifferential.D R S` in degree zero, annihilating exact `1`-forms `ι (D R S s)`, and
satisfying `extDeriv R S (x * y) = extDeriv R S x * y + involute x * extDeriv R S y`. -/
noncomputable def extDeriv : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra S Ω[S⁄R] :=
  ExteriorAlgebra.liftTwistedDerivation
    (involute (Q := (0 : QuadraticForm S Ω[S⁄R])))
    ((ExteriorAlgebra.ι S).compDer (KaehlerDifferential.D R S))
    (fun s ω ↦ by
      simpa using ExteriorAlgebra.ι_mul_eq_involute_mul (KaehlerDifferential.D R S s)
        (ExteriorAlgebra.ι S ω))
    (extDerivOne R S)
    (fun s ω ↦ by simpa using extDerivOne_smul R S s ω)
    (fun ω ↦ ExteriorAlgebra.mul_ι_add_involute_ι_mul_of_mem_exteriorPower even_two
      (extDerivOne_mem_exteriorPower_two R S ω) ω)

variable {R S}

private theorem extDeriv_ι_eq_extDerivOne (ω : Ω[S⁄R]) :
    extDeriv R S (ExteriorAlgebra.ι S ω) = extDerivOne R S ω := by
  simp [extDeriv]

/-- On degree-zero elements `algebraMap S _ s`, the exterior derivative is the universal Kähler
differential `ι (D R S s)`. -/
@[simp]
theorem extDeriv_algebraMap (s : S) :
    extDeriv R S (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) := by
  simp [extDeriv]

/-- The exterior derivative of a `0`-form power `s ^ n` is `n • s ^ (n - 1) • ds`. -/
theorem extDeriv_algebraMap_pow (s : S) (n : ℕ) :
    extDeriv R S (algebraMap S _ (s ^ n)) =
      n • s ^ (n - 1) • ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) := by
  rw [extDeriv_algebraMap, Derivation.leibniz_pow, map_nsmul, map_smul]

/-- When `(n : S) = 0`, every `n`-th power `s ^ n` is closed: `d (s ^ n) = 0`. -/
theorem extDeriv_algebraMap_pow_eq_zero_of_natCast_eq_zero {n : ℕ} (hn : (n : S) = 0) (s : S) :
    extDeriv R S (algebraMap S _ (s ^ n)) = 0 := by
  rw [extDeriv_algebraMap_pow, ← Nat.cast_smul_eq_nsmul S, hn, zero_smul]

/-- The exterior derivative annihilates `1`. -/
@[simp]
theorem extDeriv_one : extDeriv R S 1 = 0 := by
  simp [extDeriv]

/-- The exterior derivative annihilates scalars from the base ring `R`. -/
@[simp]
theorem extDeriv_algebraMap_base (r : R) :
    extDeriv R S (algebraMap R (ExteriorAlgebra S Ω[S⁄R]) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, extDeriv_one, smul_zero]

/-- Exact `1`-forms `ι (D R S s)` are closed under the exterior derivative. -/
@[simp]
theorem extDeriv_ι_D (s : S) :
    extDeriv R S (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) = 0 := by
  rw [extDeriv_ι_eq_extDerivOne, extDerivOne_D]

/-- **The graded Leibniz rule** for `extDeriv R S`, expressed uniformly via the grade involution. -/
theorem extDeriv_mul (x y : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (x * y) =
      extDeriv R S x * y +
        involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x * extDeriv R S y :=
  ExteriorAlgebra.liftTwistedDerivation_mul _ _ _ _ _ _ x y

/-- Scalar multiplication by `s : S` satisfies the Leibniz rule
`extDeriv R S (s • x) = ι (D R S s) * x + s • extDeriv R S x`. -/
@[simp]
theorem extDeriv_smul (s : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (s • x) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) * x + s • extDeriv R S x := by
  simp [extDeriv]

/-- The exterior derivative commutes with multiplication by a scalar whose Kähler differential
vanishes. -/
theorem extDeriv_smul_of_D_eq_zero {s : S} (hs : KaehlerDifferential.D R S s = 0)
    (x : ExteriorAlgebra S Ω[S⁄R]) : extDeriv R S (s • x) = s • extDeriv R S x := by
  rw [extDeriv_smul, hs, map_zero, zero_mul, zero_add]

/-- The logarithmic differential `u⁻¹ du` of a unit `u` is closed: its exterior derivative is
`du⁻¹ ∧ du = -u⁻² du ∧ du = 0`. -/
theorem extDeriv_units_inv_smul_ι_D (u : Sˣ) :
    extDeriv R S ((↑u⁻¹ : S) • ExteriorAlgebra.ι S (KaehlerDifferential.D R S u)) = 0 := by
  simp [extDeriv_smul, (KaehlerDifferential.D R S).leibniz_of_mul_eq_one u.inv_mul]

/-- The graded Leibniz rule for a left factor in the `n`-th exterior power `⋀[S]^n Ω[S⁄R]`. -/
theorem extDeriv_mul_of_mem_exteriorPower {n : ℕ} {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ ⋀[S]^n Ω[S⁄R]) (y : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (x * y) = extDeriv R S x * y + (-1 : S) ^ n • (x * extDeriv R S y) := by
  rw [extDeriv_mul, TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hx, smul_mul_assoc]

/-- `extDeriv R S` carries `⋀[S]^n Ω[S⁄R]` into `⋀[S]^(n + 1) Ω[S⁄R]`. -/
theorem extDeriv_mem_exteriorPower {n : ℕ} {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ ⋀[S]^n Ω[S⁄R]) : extDeriv R S x ∈ ⋀[S]^(n + 1) Ω[S⁄R] :=
  ExteriorAlgebra.liftTwistedDerivation_mem_exteriorPower _ _ _ _ _ _ (r := 1)
    (fun ω ↦ by rw [involute_ι]; exact neg_mem (ExteriorAlgebra.ι_mem_exteriorPower_one ω))
    (fun s ↦ ExteriorAlgebra.ι_mem_exteriorPower_one _)
    (extDerivOne_mem_exteriorPower_two R S) hx

/-- `extDeriv R S` raises the integer degree by one. -/
theorem extDeriv_mem_grading {p : ℤ} {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ restrictScalarsIntegerGrading R S Ω[S⁄R] p) :
    extDeriv R S x ∈ restrictScalarsIntegerGrading R S Ω[S⁄R] (p + 1) := by
  simpa using ExteriorAlgebra.map_mem_integerGrading_of_map_mem_exteriorPower (extDeriv R S) 1
    extDeriv_mem_exteriorPower (ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mp hx)

/-- `extDeriv R S` anticommutes with the grade involution on `ExteriorAlgebra S Ω[S⁄R]`. -/
theorem extDeriv_involute (x : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) =
      -involute (Q := (0 : QuadraticForm S Ω[S⁄R])) (extDeriv R S x) := by
  simpa using ExteriorAlgebra.map_involute_of_map_mem_integerGrading (extDeriv R S) 1
    (fun hx ↦ ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mp <|
      extDeriv_mem_grading (ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mpr hx)) x

/-- **The exterior derivative squares to zero** in arbitrary characteristic. -/
@[simp]
theorem extDeriv_extDeriv (x : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (extDeriv R S x) = 0 := by
  induction x using inductionOn with
  | algebraMap s => rw [extDeriv_algebraMap, extDeriv_ι_D]
  | ι_D s => rw [extDeriv_ι_D, map_zero]
  | mul x y ihx ihy =>
    simp only [extDeriv_mul, map_add, extDeriv_involute, involute_involute, ihx, ihy, zero_mul,
      mul_zero, neg_mul]
    abel
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]

/-- As an `R`-linear endomorphism, `extDeriv R S` composes with itself to zero. -/
@[simp]
theorem extDeriv_comp_extDeriv : (extDeriv R S).comp (extDeriv R S) = 0 :=
  LinearMap.ext extDeriv_extDeriv

variable (R S) in
/-- **The algebraic de Rham complex is a differential graded `R`-algebra.** -/
theorem isDGAlgebra :
    TauCeti.IsDGAlgebra (restrictScalarsIntegerGrading R S Ω[S⁄R]) (extDeriv R S) :=
  ExteriorAlgebra.isDGAlgebra_restrictScalarsIntegerGrading extDeriv_mem_exteriorPower
    extDeriv_extDeriv extDeriv_mul

/-- A function is an exact form only if it is zero, as there are no forms of degree `-1`. -/
theorem algebraMap_mem_range_extDeriv_iff {s : S} :
    algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s ∈ LinearMap.range (extDeriv R S) ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by simp⟩
  obtain ⟨x, hx, hxs⟩ := (isDGAlgebra R S).isDGRightModule.exists_mem_and_map_eq_of_mem_range
    (ExteriorAlgebra.algebraMap_mem_restrictScalarsIntegerGrading_zero s) h
  rw [ExteriorAlgebra.restrictScalarsIntegerGrading_of_neg (by norm_num), Submodule.mem_bot] at hx
  rw [hx, map_zero] at hxs
  exact (_root_.ExteriorAlgebra.algebraMap_eq_zero_iff _ _).mp hxs.symm

/-- A `1`-form is exact, as an element of the de Rham algebra, exactly when it is the differential
of a function. -/
theorem ι_mem_range_extDeriv_iff {ω : Ω[S⁄R]} :
    ExteriorAlgebra.ι S ω ∈ LinearMap.range (extDeriv R S) ↔
      ∃ s : S, KaehlerDifferential.D R S s = ω := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨algebraMap S _ s, by rw [extDeriv_algebraMap, hs]⟩⟩
  obtain ⟨x, hx, hxω⟩ := (isDGAlgebra R S).isDGRightModule.exists_mem_and_map_eq_of_mem_range
    (ExteriorAlgebra.ι_mem_restrictScalarsIntegerGrading_one ω) h
  rw [sub_self, ← Nat.cast_zero,
    ExteriorAlgebra.mem_restrictScalarsIntegerGrading_natCast] at hx
  refine ⟨exteriorPower.zeroEquiv S Ω[S⁄R] ⟨x, hx⟩, (_root_.ExteriorAlgebra.ι_inj S _ _).mp ?_⟩
  rw [← extDeriv_algebraMap, ← exteriorPower.coe_eq_algebraMap_zeroEquiv, hxω]

/-- The exterior product of closed one-forms is closed. -/
theorem extDeriv_ιMulti_eq_zero {n : ℕ} (v : Fin n → Ω[S⁄R])
    (hv : ∀ i, extDeriv R S (ExteriorAlgebra.ι S (v i)) = 0) :
    extDeriv R S (ExteriorAlgebra.ιMulti S n v) = 0 := by
  rw [ExteriorAlgebra.ιMulti_apply]
  refine (isDGAlgebra R S).mem_cycles.mp (Subalgebra.list_prod_mem _ fun w hw ↦ ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  exact (isDGAlgebra R S).mem_cycles.mpr (hv i)

/-- The graded Leibniz rule for a homogeneous left factor of integer degree `p`. -/
theorem extDeriv_mul_of_mem_grading {p : ℤ} {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ restrictScalarsIntegerGrading R S Ω[S⁄R] p) (y : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (x * y) = extDeriv R S x * y + p.negOnePow • (x * extDeriv R S y) :=
  (isDGAlgebra R S).leibniz hx y

variable (R S) in
/-- The algebraic exterior derivative is an exterior derivative extending the universal derivation
`KaehlerDifferential.D R S`. -/
theorem isExtDeriv_extDeriv : (KaehlerDifferential.D R S).IsExtDeriv (extDeriv R S) where
  toIsDGAlgebra := isDGAlgebra R S
  map_algebraMap_eq_ι := extDeriv_algebraMap

/-- **Uniqueness of the algebraic exterior derivative**: any `R`-linear map on
`ExteriorAlgebra S Ω[S⁄R]` that extends `ι ∘ D R S` on `S`, satisfies `d (d s) = 0` on `S`, and
obeys the graded Leibniz rule equals `extDeriv R S`. -/
theorem extDeriv_unique {d : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra S Ω[S⁄R]}
    (h_alg : ∀ s : S,
      d (algebraMap S _ s) = ExteriorAlgebra.ι S (KaehlerDifferential.D R S s))
    (h_sq : ∀ s : S, d (d (algebraMap S _ s)) = 0)
    (h_mul : ∀ x y : ExteriorAlgebra S Ω[S⁄R],
      d (x * y) = d x * y + involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x * d y) :
    d = extDeriv R S := by
  ext x
  induction x using inductionOn with
  | algebraMap s => rw [h_alg, extDeriv_algebraMap]
  | ι_D s => rw [← h_alg s, h_sq s, h_alg s, extDeriv_ι_D]
  | mul x y ihx ihy => rw [h_mul, extDeriv_mul, ihx, ihy]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- For any grading-preserving `R`-algebra homomorphism `F` from `ExteriorAlgebra S Ω[S⁄R]` into a
differential graded `R`-algebra `(B, ℬ, dB)`, `dB` obeys the `involute`-twisted Leibniz rule on
products `F z * b`. -/
private theorem d_mul_eq_involute {B : Type*} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B}
    (hB : TauCeti.IsDGAlgebra ℬ dB) (F : ExteriorAlgebra S Ω[S⁄R] →ₐ[R] B)
    (hF : ∀ {p : ℤ} {x : ExteriorAlgebra S Ω[S⁄R]},
      x ∈ restrictScalarsIntegerGrading R S Ω[S⁄R] p → F x ∈ ℬ p)
    (z : ExteriorAlgebra S Ω[S⁄R]) (b : B) :
    dB (F z * b) =
      dB (F z) * b + F (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) z) * dB b := by
  induction z using
    DirectSum.Decomposition.inductionOn (restrictScalarsIntegerGrading R S Ω[S⁄R]) with
  | zero => simp
  | homogeneous z =>
    rw [hB.leibniz (hF z.property),
      ExteriorAlgebra.involute_of_mem_restrictScalarsIntegerGrading z.property, Units.smul_def,
      Units.smul_def, map_zsmul, smul_mul_assoc]
  | add z z' ihz ihz' =>
    simp only [map_add, add_mul, ihz, ihz']
    abel

/-- A differential making `ExteriorAlgebra S Ω[S⁄R]`, with the restricted integer grading, a
differential graded `R`-algebra and extending `ι ∘ D R S` on `S` is necessarily `extDeriv R S`. -/
theorem extDeriv_unique_of_isDGAlgebra
    {d : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra S Ω[S⁄R]}
    (hd : TauCeti.IsDGAlgebra (restrictScalarsIntegerGrading R S Ω[S⁄R]) d)
    (h_alg : ∀ s : S,
      d (algebraMap S _ s) = ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) :
    d = extDeriv R S :=
  extDeriv_unique h_alg (fun _ ↦ hd.sq_zero _) fun x y ↦
    d_mul_eq_involute hd (AlgHom.id R _) (fun hx ↦ hx) x y

end Construction

/-! ### Universal property and functoriality -/

section UniversalProperty

variable {R S B : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring B] [Algebra R B]
  {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B}

/-- **Extensionality of DG algebra morphisms out of the algebraic de Rham complex**: two DG algebra
morphisms out of `ExteriorAlgebra S Ω[S⁄R]` agree as soon as they agree on degree zero (`S`). -/
@[ext]
theorem dgAlgHom_ext {hB : TauCeti.IsDGAlgebra ℬ dB}
    {Φ Ψ : TauCeti.DGAlgHom (isDGAlgebra R S) hB}
    (h : ∀ s : S,
      Φ (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
        Ψ (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s)) :
    Φ = Ψ := by
  ext x
  induction x using inductionOn with
  | algebraMap s => exact h s
  | ι_D s => rw [← extDeriv_algebraMap, ← Φ.map_d, ← Ψ.map_d, h s]
  | mul x y ihx ihy => rw [map_mul, map_mul, ihx, ihy]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

section LiftCentralizer

private theorem dB_mul_add_mul_dB (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (s t : S) :
    dB (f s) * dB (f t) + dB (f t) * dB (f s) = 0 := by
  have h := congrArg dB (hcomm s t)
  simp only [hB.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero (hf₀ s),
    hB.leibniz (hB.map_mem (hf₀ t)), hB.sq_zero, mul_zero, add_zero, zero_mul, zero_add,
    Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] at h
  exact eq_neg_iff_add_eq_zero.mp h

private theorem dB_mem_centralizer (f : S →ₐ[R] B)
    (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s) (t : S) :
    dB (f t) ∈ Subalgebra.centralizer R (Set.range f) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨s, rfl⟩
  exact hcomm s t

private noncomputable def liftAlgHomAuxWithSpec (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0) :
    { F : ExteriorAlgebra S Ω[S⁄R] →ₐ[R] B //
      (∀ s : S, F (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = f s) ∧
      (∀ s : S, F (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) = dB (f s)) } :=
  let C := Subalgebra.centralizer R (Set.range f)
  let fC : S →ₐ[R] C := f.codRestrict C (Subalgebra.apply_mem_centralizer_range R f)
  letI : Algebra S C :=
    fC.toRingHom.toAlgebra' fun s c ↦ Subtype.ext <|
      (Subalgebra.mem_centralizer_iff R).mp c.property (f s) ⟨s, rfl⟩
  letI : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq' fC.comp_algebraMap.symm
  let D₀ : Derivation R S C :=
    { toFun := fun s ↦ ⟨dB (f s), dB_mem_centralizer f hcomm s⟩
      map_add' := fun s t ↦ Subtype.ext <| by simp
      map_smul' := fun r s ↦ Subtype.ext <| by simp
      map_one_eq_zero' := Subtype.ext <| by simp [hB.map_one_eq_zero]
      leibniz' := fun s t ↦ Subtype.ext <| by
        simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra', fC,
          hB.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero (hf₀ s), hcomm t s, add_comm] }
  let φ : Ω[S⁄R] →ₗ[S] C := D₀.liftKaehlerDifferential
  have hanti : ∀ ω₁ ω₂ : Ω[S⁄R], φ ω₁ * φ ω₂ + φ ω₂ * φ ω₁ = 0 := by
    intro ω₁ ω₂
    induction ω₁ using KaehlerDifferential.inductionOn with
    | D s =>
      induction ω₂ using KaehlerDifferential.inductionOn with
      | D t =>
        exact Subtype.ext <| by
          simpa [φ, D₀] using dB_mul_add_mul_dB hB f hf₀ hcomm s t
      | smul t ω₂ ih =>
        rw [LinearMap.map_smul, mul_smul_comm, smul_mul_assoc, ← smul_add, ih, smul_zero]
      | add _ _ ih₁ ih₂ =>
        simp only [map_add, mul_add, add_mul]
        rw [add_add_add_comm, ih₁, ih₂, add_zero]
    | smul s ω₁ ih =>
      rw [LinearMap.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ih, smul_zero]
    | add _ _ ih₁ ih₂ =>
      simp only [map_add, add_mul, mul_add]
      rw [add_add_add_comm, ih₁, ih₂, add_zero]
  have hφ_sq : ∀ ω : Ω[S⁄R], φ ω * φ ω = 0 := by
    intro ω
    induction ω using KaehlerDifferential.inductionOn with
    | D s => exact Subtype.ext <| by simpa [φ, D₀] using hsq s
    | smul s ω ih =>
      simp only [LinearMap.map_smul, smul_mul_assoc, mul_smul_comm, ih, smul_zero]
    | add ω₁ ω₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, mul_add, ih₁, ih₂, zero_add, add_zero]
      exact hanti ω₂ ω₁
  ⟨C.val.comp ((ExteriorAlgebra.lift S ⟨φ, hφ_sq⟩).restrictScalars R),
    fun s ↦ congrArg Subtype.val (AlgHom.commutes (ExteriorAlgebra.lift S ⟨φ, hφ_sq⟩) s),
    fun s ↦ by
      rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars', ExteriorAlgebra.lift_ι_apply]
      exact congrArg Subtype.val (D₀.liftKaehlerDifferential_comp_D s)⟩

private noncomputable def liftAlgHomAux (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0) :
    ExteriorAlgebra S Ω[S⁄R] →ₐ[R] B :=
  (liftAlgHomAuxWithSpec hB f hf₀ hcomm hsq).val

private theorem liftAlgHomAux_algebraMap (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0) (s : S) :
    liftAlgHomAux hB f hf₀ hcomm hsq (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = f s :=
  (liftAlgHomAuxWithSpec hB f hf₀ hcomm hsq).property.1 s

private theorem liftAlgHomAux_ι_D (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0) (s : S) :
    liftAlgHomAux hB f hf₀ hcomm hsq (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
      dB (f s) :=
  (liftAlgHomAuxWithSpec hB f hf₀ hcomm hsq).property.2 s

private theorem liftAlgHomAux_ι_mem_one (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0) (ω : Ω[S⁄R]) :
    liftAlgHomAux hB f hf₀ hcomm hsq (ExteriorAlgebra.ι S ω) ∈ ℬ 1 := by
  induction ω using KaehlerDifferential.inductionOn with
  | D s =>
    rw [liftAlgHomAux_ι_D]
    simpa using hB.map_mem (hf₀ s)
  | smul s ω ih =>
    rw [LinearMap.map_smul, Algebra.smul_def, map_mul, liftAlgHomAux_algebraMap]
    simpa using SetLike.mul_mem_graded (hf₀ s) ih
  | add _ _ ih₁ ih₂ =>
    rw [map_add, map_add]
    exact add_mem ih₁ ih₂

private theorem liftAlgHomAux_mem (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0)
    {i : ℤ} {x : ExteriorAlgebra S Ω[S⁄R]} (hx : x ∈ restrictScalarsIntegerGrading R S Ω[S⁄R] i) :
    liftAlgHomAux hB f hf₀ hcomm hsq x ∈ ℬ i := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [ExteriorAlgebra.restrictScalarsIntegerGrading_of_neg hi, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    clear hi
    rw [ExteriorAlgebra.mem_restrictScalarsIntegerGrading_natCast] at hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap s =>
      rw [Nat.cast_zero, liftAlgHomAux_algebraMap]
      exact hf₀ s
    | add x y k _ _ ihx ihy =>
      rw [map_add]
      exact add_mem ihx ihy
    | mem_mul m hm k x _ ih =>
      obtain ⟨ω, rfl⟩ := hm
      have hk : ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) := by rw [Nat.cast_add_one, add_comm]
      rw [map_mul, hk]
      exact SetLike.mul_mem_graded (liftAlgHomAux_ι_mem_one hB f hf₀ hcomm hsq ω) ih

private theorem liftAlgHomAux_map_d (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0) (x : ExteriorAlgebra S Ω[S⁄R]) :
    dB (liftAlgHomAux hB f hf₀ hcomm hsq x) =
      liftAlgHomAux hB f hf₀ hcomm hsq (extDeriv R S x) := by
  induction x using inductionOn with
  | algebraMap s => rw [liftAlgHomAux_algebraMap, extDeriv_algebraMap, liftAlgHomAux_ι_D]
  | ι_D s => rw [liftAlgHomAux_ι_D, hB.sq_zero, extDeriv_ι_D, map_zero]
  | mul x y ihx ihy =>
    simp only [map_mul,
      d_mul_eq_involute hB (liftAlgHomAux hB f hf₀ hcomm hsq)
        (liftAlgHomAux_mem hB f hf₀ hcomm hsq),
      ihx, ihy, extDeriv_mul, map_add]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

end LiftCentralizer

/-- **Universal property of the algebraic de Rham DG algebra**: an `R`-algebra homomorphism
`f : S →ₐ[R] B` into a differential graded `R`-algebra `(B, ℬ, dB)` whose image lies in degree
zero, commutes with the differentials `dB (f t)`, and satisfies `dB (f s) * dB (f s) = 0` extends
to a morphism of differential graded `R`-algebras `ExteriorAlgebra S Ω[S⁄R] → B`. -/
noncomputable def liftDGAlgHom (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0) :
    TauCeti.DGAlgHom (isDGAlgebra R S) hB where
  toGradedAlgHom :=
    { toAlgHom := liftAlgHomAux hB f hf₀ hcomm hsq
      map_mem := liftAlgHomAux_mem hB f hf₀ hcomm hsq }
  map_d' := liftAlgHomAux_map_d hB f hf₀ hcomm hsq

/-- `liftDGAlgHom` extends `f` on degree-zero elements `algebraMap S _ s`. -/
@[simp]
theorem liftDGAlgHom_algebraMap (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0) (s : S) :
    liftDGAlgHom hB f hf₀ hcomm hsq (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = f s :=
  liftAlgHomAux_algebraMap hB f hf₀ hcomm hsq s

/-- `liftDGAlgHom` sends an exact `1`-form `ι (D R S s)` to `dB (f s)`. -/
@[simp]
theorem liftDGAlgHom_ι_D (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0) (s : S) :
    liftDGAlgHom hB f hf₀ hcomm hsq (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
      dB (f s) :=
  liftAlgHomAux_ι_D hB f hf₀ hcomm hsq s

/-- `liftDGAlgHom` turns `S`-scalar multiplication into left multiplication by `f s`. -/
@[simp]
theorem liftDGAlgHom_smul (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0) (s : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    liftDGAlgHom hB f hf₀ hcomm hsq (s • x) =
      f s * liftDGAlgHom hB f hf₀ hcomm hsq x := by
  rw [Algebra.smul_def, map_mul, liftDGAlgHom_algebraMap]

/-- **Uniqueness in the universal property of the algebraic de Rham DG algebra**: a DG algebra
morphism out of `ExteriorAlgebra S Ω[S⁄R]` equals `liftDGAlgHom hB f hf₀ hcomm hsq` if and only if
it extends `f` on degree-zero elements `algebraMap S _ s`. -/
theorem eq_liftDGAlgHom_iff (hB : TauCeti.IsDGAlgebra ℬ dB) (f : S →ₐ[R] B)
    (hf₀ : ∀ s : S, f s ∈ ℬ 0) (hcomm : ∀ s t : S, f s * dB (f t) = dB (f t) * f s)
    (hsq : ∀ s : S, dB (f s) * dB (f s) = 0)
    {Φ : TauCeti.DGAlgHom (isDGAlgebra R S) hB} :
    Φ = liftDGAlgHom hB f hf₀ hcomm hsq ↔
      ∀ s : S, Φ (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = f s := by
  simp [TauCeti.KaehlerDeRham.dgAlgHom_ext_iff]

end UniversalProperty

section Functoriality

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- **Functoriality of the algebraic de Rham DG algebra** along an `R`-algebra homomorphism
`f : A →ₐ[R] B`. -/
noncomputable def map (f : A →ₐ[R] B) : TauCeti.DGAlgHom (isDGAlgebra R A) (isDGAlgebra R B) :=
  liftDGAlgHom (isDGAlgebra R B)
    ((IsScalarTower.toAlgHom R B (ExteriorAlgebra B Ω[B⁄R])).comp f)
    (fun a ↦ ExteriorAlgebra.algebraMap_mem_restrictScalarsIntegerGrading_zero (f a))
    (fun a₁ _ ↦ Algebra.commutes (f a₁) _)
    fun a ↦ by
      simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, extDeriv_algebraMap]
      exact ExteriorAlgebra.ι_sq_zero _

/-- On degree-zero elements `algebraMap A _ a`, `map f` applies `f`. -/
@[simp]
theorem map_algebraMap (f : A →ₐ[R] B) (a : A) :
    map f (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a) =
      algebraMap B (ExteriorAlgebra B Ω[B⁄R]) (f a) :=
  liftDGAlgHom_algebraMap _ _ _ _ _ a

/-- `map f` is `f`-semilinear with respect to scalar multiplication by `A` and `B`. -/
@[simp]
theorem map_smul (f : A →ₐ[R] B) (a : A) (x : ExteriorAlgebra A Ω[A⁄R]) :
    map f (a • x) = f a • map f x := by
  rw [Algebra.smul_def, map_mul, map_algebraMap, ← Algebra.smul_def]

/-- On degree-one generators `ι ω`, `map f` acts through `KaehlerDifferential.mapSemilinear f`. -/
@[simp]
theorem map_ι (f : A →ₐ[R] B) (ω : Ω[A⁄R]) :
    map f (ExteriorAlgebra.ι A ω) =
      ExteriorAlgebra.ι B (KaehlerDifferential.mapSemilinear f ω) := by
  induction ω using KaehlerDifferential.inductionOn with
  | D a =>
    rw [KaehlerDifferential.mapSemilinear_D, ← extDeriv_algebraMap, ← (map f).map_d,
      map_algebraMap, extDeriv_algebraMap]
  | smul a ω ih =>
    simp only [LinearMap.map_smul, map_smul, ih, KaehlerDifferential.mapSemilinear_smul]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

/-- `map` carries the identity `R`-algebra homomorphism to the identity `DGAlgHom`. -/
@[simp]
theorem map_id : map (AlgHom.id R A) = TauCeti.DGAlgHom.id (isDGAlgebra R A) :=
  dgAlgHom_ext fun a ↦ by simp

/-- `map` respects composition of `R`-algebra homomorphisms. -/
@[simp]
theorem map_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    map (g.comp f) = (map g).comp (map f) :=
  dgAlgHom_ext fun a ↦ by simp

/-- An `A`-algebra homomorphism `g : B →ₐ[A] C` carries the pullback to `B` of a form of `A` to its
pullback to `C`. -/
@[simp]
theorem map_restrictScalars_map_toAlgHom [Algebra A B] [Algebra A C] [IsScalarTower R A B]
    [IsScalarTower R A C] (g : B →ₐ[A] C) (x : ExteriorAlgebra A Ω[A⁄R]) :
    map (g.restrictScalars R) (map (IsScalarTower.toAlgHom R A B) x) =
      map (IsScalarTower.toAlgHom R A C) x := by
  have h : (g.restrictScalars R).comp (IsScalarTower.toAlgHom R A B) =
      IsScalarTower.toAlgHom R A C := by ext; simp
  rw [← h, map_comp, DGAlgHom.comp_apply]

/-- `TauCeti.KaehlerDeRham.map f` agrees pointwise with
`ExteriorAlgebra.semilinearMap (KaehlerDifferential.mapSemilinear f)`. -/
theorem map_eq_semilinearMap (f : A →ₐ[R] B) (x : ExteriorAlgebra A Ω[A⁄R]) :
    map f x = ExteriorAlgebra.semilinearMap (KaehlerDifferential.mapSemilinear f) x := by
  have h : (RingHomClass.toRingHom (map f) :
      ExteriorAlgebra A Ω[A⁄R] →+* ExteriorAlgebra B Ω[B⁄R]) =
      ExteriorAlgebra.semilinearMap (KaehlerDifferential.mapSemilinear f) :=
    ExteriorAlgebra.ringHom_ext
      (fun a ↦ by
        rw [RingHom.coe_coe, map_algebraMap, ExteriorAlgebra.semilinearMap_algebraMap,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe])
      (fun ω ↦ by
        rw [RingHom.coe_coe, map_ι, ExteriorAlgebra.semilinearMap_ι])
  simpa only [RingHom.coe_coe] using RingHom.congr_fun h x

/-- `TauCeti.KaehlerDeRham.map f` commutes with the grade involution `CliffordAlgebra.involute`. -/
@[simp]
theorem map_involute (f : A →ₐ[R] B) (x : ExteriorAlgebra A Ω[A⁄R]) :
    map f (CliffordAlgebra.involute (Q := (0 : QuadraticForm A Ω[A⁄R])) x) =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm B Ω[B⁄R])) (map f x) := by
  rw [map_eq_semilinearMap, map_eq_semilinearMap, ExteriorAlgebra.semilinearMap_involute]

variable (R A B) in
/-- The pullback of forms `⋀_A Ω[A⁄R] → ⋀_B Ω[B⁄R]` along the structure map of an `A`-algebra `B`,
as an `A`-linear map. -/
noncomputable def linearMap [Algebra A B] [IsScalarTower R A B] :
    ExteriorAlgebra A Ω[A⁄R] →ₗ[A] ExteriorAlgebra B Ω[B⁄R] where
  toFun := map (IsScalarTower.toAlgHom R A B)
  map_add' := map_add _
  map_smul' a x := by
    rw [map_smul, IsScalarTower.toAlgHom_apply, algebraMap_smul, RingHom.id_apply]

/-- `TauCeti.KaehlerDeRham.linearMap R A B` agrees pointwise with `TauCeti.KaehlerDeRham.map`. -/
@[simp]
theorem linearMap_apply [Algebra A B] [IsScalarTower R A B] (x : ExteriorAlgebra A Ω[A⁄R]) :
    linearMap R A B x = map (IsScalarTower.toAlgHom R A B) x :=
  (rfl)

/-- Let `f : A → B` be a homomorphism of `R`-algebras with `f t = 0`, and suppose that some linear
form `φ` on `Ω[A⁄R]` takes at `dt` a value that is a unit in `B`. If `t α + β ∧ dt = 0`, then the
pullback of `β` along `f` vanishes. -/
theorem map_eq_zero_of_smul_add_mul_ι_D_eq_zero (f : A →ₐ[R] B) {t : A} (ht : f t = 0)
    {φ : Ω[A⁄R] →ₗ[A] A} (hφ : IsUnit (f (φ (KaehlerDifferential.D R A t))))
    {α β : ExteriorAlgebra A Ω[A⁄R]}
    (h : t • α + β * ExteriorAlgebra.ι A (KaehlerDifferential.D R A t) = 0) : map f β = 0 := by
  -- Contract the relation with `φ`, then reduce along `f`, which kills `t` and `dt`.
  have h' := congrArg (fun x : ExteriorAlgebra A Ω[A⁄R] ↦
    map f (CliffordAlgebra.contractRight x φ)) h
  simp only [_root_.map_add, _root_.map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, CliffordAlgebra.contractRight_mul_ι, map_smul, ht, zero_smul, zero_add,
    map_sub, map_mul, map_ι, KaehlerDifferential.mapSemilinear_D, mul_zero, sub_zero] at h'
  exact hφ.smul_eq_zero.1 h'

end Functoriality

end TauCeti.KaehlerDeRham
