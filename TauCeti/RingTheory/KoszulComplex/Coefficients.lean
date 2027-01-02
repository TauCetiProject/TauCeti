/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Scalar Koszul complexes with cochain complex coefficients

For a complex `C` and a scalar `g`, the total complex of the two-column Koszul complex
with horizontal differential `g` is `Cⁱ × Cⁱ⁻¹` with differential
`(x,y) ↦ (d x, g x - d y)`. Iterating, with the first scalar as the outermost column,
gives the ordered scalar Koszul complex for a finite list. The signs correspond to
placing the new exterior generator first. No boundedness of `C` is required.
-/

public section

open CategoryTheory

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] (C : CochainComplex (ModuleCat.{v} R) ℤ) (g : R)

namespace KoszulStep

/-- Degree transport for the horizontal edge from degree `i` to the shifted summand
of degree `i + 1`. -/
def cast {i j : ℤ} (h : i = j) : C.X i →ₗ[R] C.X j :=
  (C.XIsoOfEq h).hom.hom

@[simp]
lemma cast_rfl {i : ℤ} (x : C.X i) : cast C rfl x = x := (rfl)

@[simp]
lemma cast_d {i j : ℤ} (h : i = j) (k : ℤ) (x : C.X k) :
    cast C h (C.d k i x) = C.d k j x := by
  subst j
  rfl

@[simp]
lemma d_cast {i j : ℤ} (h : i = j) (k : ℤ) (x : C.X i) :
    C.d j k (cast C h x) = C.d i k x := by
  subst j
  rfl

@[simp]
lemma cast_symm {i j : ℤ} (h : i = j) (x : C.X i) :
    cast C h.symm (cast C h x) = x := by
  subst j
  rfl

/-- The total differential on the two columns. -/
def differential (i : ℤ) :
    (C.X i × C.X (i - 1)) →ₗ[R] (C.X (i + 1) × C.X (i + 1 - 1)) :=
  ((C.d i (i + 1)).hom ∘ₗ LinearMap.fst R (C.X i) (C.X (i - 1))).prod
    (g • (cast C (show i = i + 1 - 1 by omega) ∘ₗ LinearMap.fst R (C.X i) (C.X (i - 1))) -
      (C.d (i - 1) (i + 1 - 1)).hom ∘ₗ LinearMap.snd R (C.X i) (C.X (i - 1)))

lemma differential_apply (i : ℤ) (x : C.X i × C.X (i - 1)) :
    differential C g i x =
      (C.d i (i + 1) x.1, g • cast C (show i = i + 1 - 1 by omega) x.1 -
        C.d (i - 1) (i + 1 - 1) x.2) := (rfl)

lemma differential_sq (i : ℤ) (x : C.X i × C.X (i - 1)) :
    differential C g (i + 1) (differential C g i x) = 0 := by
  simp only [differential_apply, HomologicalComplex.d_comp_d_apply, cast_d, map_sub,
    map_smul, d_cast, sub_zero, sub_self]
  rfl

end KoszulStep

open KoszulStep

/-- Adjoin one scalar Koszul factor in degrees zero and one to a cochain complex. -/
noncomputable abbrev koszulStep : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun i ↦ ModuleCat.of R (C.X i × C.X (i - 1)))
    (fun i ↦ ModuleCat.ofHom (differential C g i))
    (fun i ↦ ConcreteCategory.ext_apply fun x ↦ differential_sq C g i x)

lemma koszulStep_d_apply (i j : ℤ) (h : i + 1 = j) (x : C.X i × C.X (i - 1)) :
    (C.koszulStep g).d i j x =
      (C.d i j x.1, g • KoszulStep.cast C (show i = j - 1 by omega) x.1 -
        C.d (i - 1) (j - 1) x.2) := by
  subst j
  simp only [koszulStep, CochainComplex.of_d, ModuleCat.hom_ofHom, differential_apply]

variable {C} {f : R} (hC : ∀ i, IsSMulRegular (C.X i) f)

include hC in
lemma isSMulRegular_koszulStep (i : ℤ) : IsSMulRegular ((C.koszulStep g).X i) f := by
  intro x y h
  exact Prod.ext (hC i (congrArg Prod.fst h)) (hC (i - 1) (congrArg Prod.snd h))

variable (C) in
/-- The ordered scalar Koszul total complex with coefficients in `C`. -/
@[expose] noncomputable def koszulCoefficients : List R → CochainComplex (ModuleCat.{v} R) ℤ
  | [] => C
  | r :: rs => (koszulCoefficients rs).koszulStep r

include hC in
lemma isSMulRegular_koszulCoefficients (rs : List R) (i : ℤ) :
    IsSMulRegular ((C.koszulCoefficients rs).X i) f := by
  induction rs generalizing i with
  | nil => exact hC i
  | cons r rs ih => exact isSMulRegular_koszulStep r ih i

@[simp]
lemma koszulCoefficients_nil : C.koszulCoefficients [] = C := (rfl)

lemma koszulCoefficients_cons (r : R) (rs : List R) :
    C.koszulCoefficients (r :: rs) = (C.koszulCoefficients rs).koszulStep r := (rfl)

variable {D E : CochainComplex (ModuleCat.{v} R) ℤ}

lemma KoszulStep.cast_map (φ : C ⟶ D) {i j : ℤ} (h : i = j) (x : C.X i) :
    KoszulStep.cast D h (φ.f i x) = φ.f j (KoszulStep.cast C h x) := by
  subst j
  rfl

/-- Apply a coefficient map on both columns. -/
noncomputable def koszulStepMap (φ : C ⟶ D) : C.koszulStep g ⟶ D.koszulStep g :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom ((φ.f i).hom.prodMap (φ.f (i - 1)).hom))
    fun i ↦ by
      refine ConcreteCategory.ext_apply fun x ↦ ?_
      change (φ.f (i + 1) ((C.koszulStep g).d i (i + 1) x).1,
        φ.f (i + 1 - 1) ((C.koszulStep g).d i (i + 1) x).2) =
        (D.koszulStep g).d i (i + 1) (φ.f i x.1, φ.f (i - 1) x.2)
      rw [koszulStep_d_apply C g _ _ rfl, koszulStep_d_apply D g _ _ rfl]
      simp only [map_sub, map_smul, KoszulStep.cast_map, HomologicalComplex.Hom.comm_apply]

@[simp]
lemma koszulStepMap_f_apply (φ : C ⟶ D) (i : ℤ) (x : C.X i × C.X (i - 1)) :
    (koszulStepMap g φ).f i x = (φ.f i x.1, φ.f (i - 1) x.2) := (rfl)

@[simp]
lemma koszulStepMap_id : koszulStepMap g (𝟙 C) = 𝟙 _ := by
  ext i x <;> rfl

lemma koszulStepMap_comp (φ : C ⟶ D) (ψ : D ⟶ E) :
    koszulStepMap g (φ ≫ ψ) = koszulStepMap g φ ≫ koszulStepMap g ψ := by
  ext i x <;> rfl

/-- Adjoining a scalar Koszul factor is functorial in the coefficient complex. -/
@[expose, simps]
noncomputable def koszulStepFunctor :
    CochainComplex (ModuleCat.{v} R) ℤ ⥤ CochainComplex (ModuleCat.{v} R) ℤ where
  obj K := K.koszulStep g
  map φ := koszulStepMap g φ
  map_id _ := koszulStepMap_id g
  map_comp _ _ := koszulStepMap_comp g _ _

/-- Coefficient maps on the total complex act on every column. -/
@[expose] noncomputable def koszulCoefficientsMap (φ : C ⟶ D) :
    ∀ rs : List R, C.koszulCoefficients rs ⟶ D.koszulCoefficients rs
  | [] => φ
  | r :: rs => koszulStepMap r (koszulCoefficientsMap φ rs)

@[simp]
lemma koszulCoefficientsMap_id (rs : List R) :
    koszulCoefficientsMap (𝟙 C) rs = 𝟙 _ := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact (congrArg (koszulStepMap r) ih).trans (koszulStepMap_id r)

lemma koszulCoefficientsMap_comp (φ : C ⟶ D) (ψ : D ⟶ E) (rs : List R) :
    koszulCoefficientsMap (φ ≫ ψ) rs = koszulCoefficientsMap φ rs ≫ koszulCoefficientsMap ψ rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact (congrArg (koszulStepMap r) ih).trans (koszulStepMap_comp r _ _)

end CochainComplex
