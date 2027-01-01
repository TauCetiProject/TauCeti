/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QWitt.Initial
public import TauCeti.RingTheory.QWitt.LambdaRing

import TauCeti.Data.PNat.Basic

/-!
# Relative q-FV-systems

Let `A` be a commutative ring with an arithmetic `Λ`-structure and Adams operations `ψ_n`, and let
`R` be a commutative `A`-algebra. A *relative q-FV-system* over `R/A` is a q-FV-system `(E_m)` over
`R` in which every `E_m` is an `A`-algebra, such that the Frobenius maps are homomorphisms of
`A`-algebras, the Verschiebung maps are `A`-linear, and the composite `A → W_m(A) → W_m(R) → E_m`,
whose first map is given by the coaction, is `a ↦ ψ_m(a)`.

As `q ^ m = 1` in `E_m`, the ring `E_m` is an algebra over `A[q] / (q ^ m - 1)`. The last condition
is the restriction to `A` of the condition in the source that the square

```
  qW_m(A)  ────→  qW_m(R)
     │ c_m            │
     ↓                ↓
A[q]/(q ^ m - 1) ──→ E_m
```

commutes, where `c_m` is the comparison map `TauCeti.ArithmeticLambdaStructure.qComparison`: it
sends the coaction element `s_m(a)` to `ψ_m(a)`. In a relative q-FV-system the whole square
commutes, by
`TauCeti.RelativeQFVSystem.systemHom_app_map_algebraMap`.

## Main definitions

* `TauCeti.RelativeQFVSystem Λ S R E`: the structure of a relative q-FV-system on the family of
  `A`-algebras `E`, indexed by a truncation set `S`.
* `TauCeti.RelativeQFVSystem.scalarHom`: the map `A[q] / (q ^ m - 1) → E_m`.
* `TauCeti.RelativeQFVSystem.restrict`: restriction to a smaller truncation set.
* `TauCeti.RelativeQFVSystem.comap`: restriction along a homomorphism of `A`-algebras.
* `TauCeti.RelativeQFVSystem.Hom Φ Φ'`: morphisms of relative q-FV-systems.
* `TauCeti.ArithmeticLambdaStructure.relativeComparisonSystem Λ`: the rings `A[q] / (q ^ m - 1)` as
  a relative q-FV-system over `A/A`.

## Main results

* `TauCeti.RelativeQFVSystem.verschiebung_scalarHom_mul`: the Verschiebung maps are
  `A[q]`-linear.
* `TauCeti.RelativeQFVSystem.systemHom_app_map_algebraMap`: the square above commutes.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, §2.5, Definition 2.40.
-/

public section

noncomputable section

namespace TauCeti

open AdjoinRoot ArithmeticLambdaStructure BigWitt Polynomial QCrys TruncationSet

variable {A R R' R'' : Type*} [CommRing A] [CommRing R] [CommRing R'] [CommRing R'']
  [Algebra A R] [Algebra A R'] [Algebra A R''] {Λ : ArithmeticLambdaStructure A}
  {S T : TruncationSet}

/-- A **relative q-FV-system** over an algebra `R` over a `Λ`-ring `A`, on a family of commutative
`A`-algebras `E m` indexed by a truncation set `S`. -/
@[ext]
structure RelativeQFVSystem (Λ : ArithmeticLambdaStructure A) (S : TruncationSet) (R : Type*)
    [CommRing R] [Algebra A R] (E : S → Type*) [∀ m, CommRing (E m)] [∀ m, Algebra A (E m)]
    extends QFVSystem S R E where
  frobenius_algebraMap {d m : S} (h : (d : ℕ) ∈ divisors m) (a : A) :
    frobenius h (algebraMap A (E m) a) = algebraMap A (E d) a
  verschiebung_smul {d m : S} (h : (d : ℕ) ∈ divisors m) (a : A) (x : E d) :
    verschiebung h (a • x) = a • verschiebung h x
  structureMap_truncatedCoaction (m : S) (a : A) :
    structureMap m (BigWittVector.map (algebraMap A R) (Λ.truncatedCoaction (divisors m) a)) =
      algebraMap A (E m) (Λ.adams ((m : ℕ).toPNat (S.pos_of_mem m.property)) a)

namespace RelativeQFVSystem

variable {E E' E'' E''' : S → Type*} [∀ m, CommRing (E m)] [∀ m, CommRing (E' m)]
  [∀ m, CommRing (E'' m)] [∀ m, CommRing (E''' m)] [∀ m, Algebra A (E m)] [∀ m, Algebra A (E' m)]
  [∀ m, Algebra A (E'' m)] [∀ m, Algebra A (E''' m)]

attribute [simp] frobenius_algebraMap verschiebung_smul structureMap_truncatedCoaction

variable (Φ : RelativeQFVSystem Λ S R E)

/-- The Frobenius maps of a relative q-FV-system are `A`-linear. -/
@[simp]
theorem frobenius_smul {d m : S} (h : (d : ℕ) ∈ divisors m) (a : A) (x : E m) :
    Φ.frobenius h (a • x) = a • Φ.frobenius h x := by
  rw [Algebra.smul_def, map_mul, Φ.frobenius_algebraMap, Algebra.smul_def]

/-- `V_{m/d}(a) = [m/d]_{q ^ d} a` for `a ∈ A`. -/
@[simp]
theorem verschiebung_algebraMap {d m : S} (h : (d : ℕ) ∈ divisors m) (a : A) :
    Φ.verschiebung h (algebraMap A (E d) a) =
      qInteger (Φ.q m ^ (d : ℕ)) (m / d) * algebraMap A (E m) a := by
  rw [← Φ.frobenius_algebraMap h, Φ.verschiebung_frobenius]

/-! ### The action of `A[q] / (q ^ m - 1)` -/

/-- The homomorphism of `A`-algebras `A[q] / (q ^ m - 1) → E_m` with `q ↦ q`. -/
def scalarHom (m : S) : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X]) →ₐ[A] E m :=
  liftAlgHom _ (Algebra.ofId A (E m)) (Φ.q m) (by simp)

@[simp]
theorem scalarHom_root (m : S) : Φ.scalarHom m (root _) = Φ.q m := by
  rw [scalarHom, liftAlgHom_root]

@[simp]
theorem scalarHom_of (m : S) (a : A) : Φ.scalarHom m (of _ a) = algebraMap A (E m) a := by
  rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes]

/-- The Frobenius maps correspond to the quotient maps
`A[q] / (q ^ m - 1) → A[q] / (q ^ d - 1)`. -/
@[simp]
theorem frobenius_scalarHom {d m : S} (h : (d : ℕ) ∈ divisors m)
    (x : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) :
    Φ.frobenius h (Φ.scalarHom m x) =
      Φ.scalarHom d (algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1) x) := by
  suffices (Φ.frobenius h).comp (Φ.scalarHom m : _ →+* E m) = (Φ.scalarHom d : _ →+* E d).comp
      (algHomOfDvd A (X ^ (m : ℕ) - 1) (X ^ (d : ℕ) - 1)
        (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1)).toRingHom from
    DFunLike.congr_fun this x
  ext <;> simp

/-- The Verschiebung maps correspond to the transfers
`A[q] / (q ^ d - 1) → A[q] / (q ^ m - 1)`. -/
@[simp]
theorem verschiebung_scalarHom {d m : S} (h : (d : ℕ) ∈ divisors m)
    (x : AdjoinRoot (X ^ (d : ℕ) - 1 : A[X])) :
    Φ.verschiebung h (Φ.scalarHom d x) =
      Φ.scalarHom m (xPowSubOneTransfer (mem_divisors.1 h).1 x) := by
  obtain ⟨y, rfl⟩ := algHomOfDvd_surjective (R := A)
    (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1 : (X ^ (d : ℕ) - 1 : A[X]) ∣ X ^ (m : ℕ) - 1) x
  rw [← Φ.frobenius_scalarHom h, Φ.verschiebung_frobenius, xPowSubOneTransfer_algHomOfDvd, map_mul,
    map_qInteger, map_pow, scalarHom_root]

/-- The Verschiebung maps of a relative q-FV-system are linear over `A[q] / (q ^ m - 1)`, which acts
on `E_d` through its quotient `A[q] / (q ^ d - 1)`. -/
@[simp]
theorem verschiebung_scalarHom_mul {d m : S} (h : (d : ℕ) ∈ divisors m)
    (z : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) (x : E d) :
    Φ.verschiebung h (Φ.scalarHom d
        (algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1) z) * x) =
      Φ.scalarHom m z * Φ.verschiebung h x := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => simp only [map_add, add_mul, hp, hp']
    | monomial n a =>
      simp [← C_mul_X_pow_eq_monomial, ← Algebra.smul_def]

/-- **Compatibility with the comparison maps `c_m`.** On the image of `qW_m(A)`, the map
`qW_m(R) → E_m` is `c_m : qW_m(A) → A[q] / (q ^ m - 1)` followed by the scalar map to `E_m`. -/
theorem systemHom_app_map_algebraMap (m : ℕ+) (hm : (m : ℕ) ∈ S) (x : QWittVector m A) :
    (QWittVector.systemHom Φ.toQFVSystem).app ⟨m, hm⟩ (QWittVector.map m (algebraMap A R) x) =
      Φ.scalarHom ⟨m, hm⟩ (Λ.qComparison m x) := by
  induction x using Λ.qWittVector_induction_on with
  | q_pow_mul n d h a =>
    have hd : (d : ℕ) ∈ S := S.mem_of_dvd hm (mem_divisors.1 h).1
    have hV := Φ.verschiebung_structureMap (d := ⟨d, hd⟩) (m := ⟨m, hm⟩) h
      (BigWittVector.map (algebraMap A R) (Λ.truncatedCoaction (divisors d) a))
    rw [Φ.structureMap_truncatedCoaction ⟨d, hd⟩, Φ.verschiebung_algebraMap,
      BigWittVector.divisorsVerschiebung_map] at hV
    have hw := QWittVector.hom_app_ofWitt (QWittVector.systemHom Φ.toQFVSystem) ⟨m, hm⟩
      (BigWittVector.map (algebraMap A R)
        (BigWittVector.divisorsVerschiebung h (Λ.truncatedCoaction (divisors d) a)))
    have hq := QWittVector.hom_app_q (QWittVector.systemHom Φ.toQFVSystem) ⟨m, hm⟩
    have hq' := Φ.scalarHom_root ⟨m, hm⟩
    have ha := Φ.scalarHom_of ⟨m, hm⟩ (Λ.adams d a)
    simp only [map_mul, map_pow, QWittVector.map_q, QWittVector.map_ofWitt, hq, hw, ← hV,
      qComparison_q, qComparison_ofWitt_divisorsVerschiebung_truncatedCoaction, map_qInteger,
      hq', ha, PNat.coe_toPNat]
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Restriction and change of the algebra -/

/-- The restriction of a relative q-FV-system to a smaller truncation set. -/
@[expose, simps toQFVSystem]
def restrict (h : T ≤ S) : RelativeQFVSystem Λ T R fun m ↦ E ⟨m, h m.property⟩ where
  toQFVSystem := Φ.toQFVSystem.restrict h
  frobenius_algebraMap hd := Φ.frobenius_algebraMap hd
  verschiebung_smul hd := Φ.verschiebung_smul hd
  structureMap_truncatedCoaction m := Φ.structureMap_truncatedCoaction ⟨m, h m.property⟩

/-- A homomorphism of `A`-algebras `f : R' → R` makes a relative q-FV-system over `R/A` into one
over `R'/A`, with the same rings, Frobenius and Verschiebung maps. -/
@[expose, simps toQFVSystem]
def comap (f : R' →ₐ[A] R) : RelativeQFVSystem Λ S R' E where
  toQFVSystem := Φ.toQFVSystem.comap (f : R' →+* R)
  frobenius_algebraMap := Φ.frobenius_algebraMap
  verschiebung_smul := Φ.verschiebung_smul
  structureMap_truncatedCoaction m a := by
    simp [BigWittVector.map_map]

@[simp]
theorem scalarHom_restrict (h : T ≤ S) (m : T) :
    (Φ.restrict h).scalarHom m = Φ.scalarHom ⟨m, h m.property⟩ :=
  AdjoinRoot.algHom_ext <|
    ((Φ.restrict h).scalarHom_root m).trans (Φ.scalarHom_root ⟨m, h m.property⟩).symm

@[simp]
theorem scalarHom_comap (f : R' →ₐ[A] R) (m : S) : (Φ.comap f).scalarHom m = Φ.scalarHom m :=
  AdjoinRoot.algHom_ext <| by simp

/-- Two relative q-FV-systems on the same `A`-algebras are equal if the underlying q-FV-systems
are. -/
theorem toQFVSystem_injective : Function.Injective
    (toQFVSystem : RelativeQFVSystem Λ S R E → QFVSystem S R E) := fun Φ Φ' h ↦ by
  cases Φ; cases Φ'; cases h; rfl

-- The fields of a restriction are those of `Φ`, so the next three equalities hold by definition.
@[simp]
theorem restrict_self : Φ.restrict le_rfl = Φ :=
  rfl

@[simp]
theorem restrict_restrict {U : TruncationSet} (hUT : U ≤ T) (hTS : T ≤ S) :
    (Φ.restrict hTS).restrict hUT = Φ.restrict (hUT.trans hTS) :=
  rfl

@[simp]
theorem restrict_comap (h : T ≤ S) (f : R' →ₐ[A] R) :
    (Φ.comap f).restrict h = (Φ.restrict h).comap f :=
  rfl

@[simp]
theorem comap_id : Φ.comap (AlgHom.id A R) = Φ :=
  toQFVSystem_injective (by simp)

@[simp]
theorem comap_comap (f : R' →ₐ[A] R) (g : R'' →ₐ[A] R') :
    (Φ.comap f).comap g = Φ.comap (f.comp g) :=
  toQFVSystem_injective (by simp [AlgHom.comp_toRingHom])

/-! ### Morphisms -/

/-- A morphism of relative q-FV-systems over `R/A`: a morphism of q-FV-systems whose components are
homomorphisms of `A`-algebras. -/
structure Hom (Φ : RelativeQFVSystem Λ S R E) (Φ' : RelativeQFVSystem Λ S R E') extends
    QFVSystem.Hom Φ.toQFVSystem Φ'.toQFVSystem where
  app_algebraMap (m : S) (a : A) : app m (algebraMap A (E m) a) = algebraMap A (E' m) a

namespace Hom

attribute [simp] app_algebraMap

variable {Φ} {Φ' : RelativeQFVSystem Λ S R E'} {Φ'' : RelativeQFVSystem Λ S R E''}
  {Φ''' : RelativeQFVSystem Λ S R E'''}

/-- Morphisms of relative q-FV-systems are equal if their components are. -/
@[ext]
theorem ext {f g : Hom Φ Φ'} (h : f.app = g.app) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  obtain rfl : f = g := QFVSystem.Hom.ext h
  rfl

/-- The components of a morphism are `A`-linear. -/
@[simp]
theorem app_smul (f : Hom Φ Φ') (m : S) (a : A) (x : E m) :
    f.app m (a • x) = a • f.app m x := by
  rw [Algebra.smul_def, map_mul, f.app_algebraMap, Algebra.smul_def]

/-- The components of a morphism are linear over `A[q] / (q ^ m - 1)`. -/
@[simp]
theorem app_scalarHom (f : Hom Φ Φ') (m : S) (x : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) :
    f.app m (Φ.scalarHom m x) = Φ'.scalarHom m x := by
  suffices (f.app m).comp (Φ.scalarHom m : _ →+* E m) = (Φ'.scalarHom m : _ →+* E' m) from
    DFunLike.congr_fun this x
  ext <;> simp

variable (Φ) in
/-- The identity morphism of a relative q-FV-system. -/
@[expose, simps toHom]
protected def id : Hom Φ Φ where
  toHom := .id Φ.toQFVSystem
  app_algebraMap _ _ := rfl

/-- The composite of two morphisms of relative q-FV-systems. -/
@[expose, simps toHom]
def comp (g : Hom Φ' Φ'') (f : Hom Φ Φ') : Hom Φ Φ'' where
  toHom := g.toHom.comp f.toHom
  app_algebraMap _ _ := by simp

@[simp]
theorem id_comp (f : Hom Φ Φ') : (Hom.id Φ').comp f = f :=
  ext (funext fun _ ↦ RingHom.id_comp _)

@[simp]
theorem comp_id (f : Hom Φ Φ') : f.comp (Hom.id Φ) = f :=
  ext (funext fun _ ↦ RingHom.comp_id _)

theorem comp_assoc (h : Hom Φ'' Φ''') (g : Hom Φ' Φ'') (f : Hom Φ Φ') :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext (funext fun _ ↦ RingHom.comp_assoc _ _ _)

end Hom

end RelativeQFVSystem

variable (Λ) in
/-- The rings `A[q] / (q ^ m - 1)` as a relative q-FV-system over `A/A`. -/
def ArithmeticLambdaStructure.relativeComparisonSystem :
    RelativeQFVSystem Λ ⊤ A fun m : (⊤ : TruncationSet) ↦ AdjoinRoot (X ^ (m : ℕ) - 1 : A[X]) where
  toQFVSystem := Λ.comparisonSystem
  frobenius_algebraMap h a := by simp
  verschiebung_smul h a x := by simp [Algebra.smul_def]
  structureMap_truncatedCoaction m a := by simp

variable (Λ) in
@[simp]
theorem ArithmeticLambdaStructure.relativeComparisonSystem_toQFVSystem :
    Λ.relativeComparisonSystem.toQFVSystem = Λ.comparisonSystem :=
  (rfl)

end TauCeti
