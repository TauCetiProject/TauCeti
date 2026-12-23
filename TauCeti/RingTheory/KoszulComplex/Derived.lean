/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.RingTheory.KoszulComplex.MappingCone
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Homology.Embedding.Extend
import TauCeti.Algebra.Homology.Embedding.Cofiber
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Flat.Localization

/-!
# The Koszul object in the derived category of modules

The finite family `f` defines the perfect object `TauCeti.koszulDerived f` by extending
`TauCeti.koszulComplex` along `ComplexShape.embeddingDownNat` and taking its image in the
derived category. Each entry acts by zero via `TauCeti.koszulComplex.smulHomotopy`, so
localization at that entry kills the object. The empty family gives the regular module in
degree zero. Appending an entry gives the third vertex of the distinguished triangle of
multiplication by that entry, from `TauCeti.koszulComplex.homotopyCofiberIso`.

## References

* [Stacks Project, Lemma 36.15.2](https://stacks.math.columbia.edu/tag/09IR)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  ComplexShape DerivedCategory HomologicalComplex

universe u w w'

namespace TauCeti

variable {A : Type u} [CommRing A] {r : ℕ}

local notation "e" => ComplexShape.embeddingDownNat
local notation "P(" f ")" => HomologicalComplex.extend
  (koszulComplex (Fintype.linearCombination _ f)) ComplexShape.embeddingDownNat

section

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- The Koszul complex of a finite family, placed in degrees `-r, …, 0` and viewed in
the derived category. -/
def koszulDerived (f : Fin r → A) : DerivedCategory (ModuleCat.{u} A) :=
  Q.obj P(f)

/-- The derived Koszul object is represented by the usual Koszul complex in nonpositive degrees. -/
theorem koszulDerived_def (f : Fin r → A) : koszulDerived f = Q.obj P(f) := (rfl)

namespace koszulDerived

omit [HasDerivedCategory (ModuleCat A)] in
/-- The Koszul complex of a family of length `r` has no terms below degree `-r`. -/
theorem isStrictlyGE (f : Fin r → A) :
    CochainComplex.IsStrictlyGE P(f) (-(r : ℤ)) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  let K := koszulComplex (Fintype.linearCombination A f)
  by_cases h : ∃ n, (e).f n = i
  · obtain ⟨n, hn⟩ := h
    have hz : IsZero (K.X n) := by
      rw [koszulComplex_X]
      let b := Pi.basisFun A (Fin r)
      have hdim : Nat.card (Fin r) < n := by
        simp only [Nat.card_fin, embeddingDownNat_f] at hn ⊢
        omega
      have : Subsingleton (⋀[A]^n (Fin r → A)) :=
        exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq n hdim
      exact ModuleCat.isZero_of_subsingleton _
    exact hz.of_iso (K.extendXIso e hn)
  · exact K.isZero_extend_X e i (by simpa using h)

/-- The Koszul object of a finite family is perfect. -/
theorem isPerfect (f : Fin r → A) : DerivedDeRham.IsPerfect A (koszulDerived f) := by
  let K := koszulComplex (Fintype.linearCombination A f)
  have hterm (i : ℤ) : Module.Finite A (P(f).X i) ∧ Module.Projective A (P(f).X i) := by
    by_cases h : ∃ n, (e).f n = i
    · obtain ⟨n, hn⟩ := h
      have : Module.Finite A (K.X n) := by rw [koszulComplex_X]; infer_instance
      have : Module.Projective A (K.X n) := by rw [koszulComplex_X]; infer_instance
      let l := (K.extendXIso e hn).toLinearEquiv.symm
      exact ⟨Module.Finite.equiv l, Module.Projective.of_equiv l⟩
    · have := ModuleCat.subsingleton_of_isZero (K.isZero_extend_X e i (by simpa using h))
      exact ⟨inferInstance, inferInstance⟩
  exact (DerivedCategory.isPerfect_iff _).2 ⟨P(f), -(r : ℤ), 0, isStrictlyGE f, inferInstance,
    fun i ↦ (hterm i).1, fun i ↦ (hterm i).2, ⟨Iso.refl _⟩⟩

/-- The Koszul object of the empty family is the regular module placed in degree zero. -/
def isoSingle (f : Fin 0 → A) :
    koszulDerived f ≅ (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) := by
  letI : CochainComplex.IsStrictlyGE P(f) 0 := by simpa using isStrictlyGE f
  -- `P(f)` is concentrated in degree `0`; this is the explicit isomorphism behind
  -- `CochainComplex.exists_iso_single`, kept as data so that it can be unfolded.
  let a : P(f) ≅ (single _ (.up ℤ) 0).obj (P(f).X 0) :=
    { hom := mkHomToSingle (𝟙 _) fun i (hi : i + 1 = 0) ↦
        (CochainComplex.isZero_of_isStrictlyGE P(f) 0 i (by lia)).eq_of_src _ _
      inv := mkHomFromSingle (𝟙 _) fun i (hi : 0 + 1 = i) ↦
        (CochainComplex.isZero_of_isStrictlyLE P(f) 0 i (by lia)).eq_of_tgt _ _
      hom_inv_id := by
        ext i : 1
        obtain hi | rfl | hi := lt_trichotomy i 0
        · exact (CochainComplex.isZero_of_isStrictlyGE P(f) 0 i (by lia)).eq_of_src _ _
        · simp
        · exact (CochainComplex.isZero_of_isStrictlyLE P(f) 0 i (by lia)).eq_of_tgt _ _
      inv_hom_id := by ext; simp }
  let K := koszulComplex (Fintype.linearCombination A f)
  let b : P(f).X 0 ≅ ModuleCat.of A A :=
    K.extendXIso e (i := 0) rfl ≪≫
      eqToIso (koszulComplex_X _ 0) ≪≫ (exteriorPower.zeroEquiv A (Fin 0 → A)).toModuleIso
  exact Q.mapIso (a ≪≫ (single _ _ 0).mapIso b) ≪≫ (singleFunctorIsoCompQ _ 0).symm.app _

/-- Every entry of the defining family acts by zero on the Koszul object. -/
@[simp]
theorem smul_id (f : Fin r → A) (i : Fin r) :
    f i • 𝟙 (koszulDerived f) = 0 := by
  let φ := Fintype.linearCombination A f
  have hφ : φ (Pi.single i 1) = f i := by
    simp [φ, Fintype.linearCombination_apply_single]
  have h := Q_map_eq_of_homotopy (ModuleCat A)
    ((koszulComplex.smulHomotopy φ (Pi.single i 1)).extend e)
  rw [koszulDerived_def, ← hφ]
  simpa [Q.map_smul] using h

/-- If one entry is a unit, the Koszul object vanishes. -/
theorem isZero_of_isUnit (f : Fin r → A) (i : Fin r) (hi : IsUnit (f i)) :
    IsZero (koszulDerived f) :=
  (IsZero.iff_id_eq_zero _).2 (hi.smul_eq_zero.1 (smul_id f i))

/-- Flat base change sends the Koszul object to zero if an entry becomes a unit. -/
theorem isZero_extendScalars_of_isUnit (f : Fin r → A) (i : Fin r)
    {B : Type u} [CommRing B] [Algebra A B] [Module.Flat A B]
    [HasDerivedCategory.{w'} (ModuleCat.{u} B)] (hi : IsUnit (algebraMap A B (f i))) :
    IsZero
      ((ModuleCat.extendScalars (algebraMap A B)).mapDerivedCategory.obj (koszulDerived f)) := by
  let F := ModuleCat.extendScalars (algebraMap A B)
  let g : P(f) ⟶ P(f) := f i • 𝟙 _
  let gB := (F.mapHomologicalComplex (.up ℤ)).map g
  let b := F.mapDerivedCategoryFactors.app P(f)
  have hQ : Q.map g = 0 := by
    rw [Q.map_smul, Q.map_id, ← koszulDerived_def, smul_id]
  have hz : Q.map gB = 0 := by
    apply (cancel_epi b.hom).1
    rw [comp_zero]
    have hn := F.mapDerivedCategoryFactors_hom_naturality g
    rw [hQ, Functor.map_zero, zero_comp] at hn
    exact hn.symm
  obtain ⟨v, hv⟩ := hi
  have (n : ℤ) : IsIso (gB.f n) := by
    simp only [gB, Functor.mapHomologicalComplex_map_f, g, smul_f_apply, id_f, F,
      ModuleCat.extendScalars_map_smul, CategoryTheory.Functor.map_id]
    apply Linear.isIso_of_smul_eq_id (c := (↑v⁻¹ : B))
    simp only [smul_smul, ← hv, Units.inv_mul, one_smul, Functor.mapHomologicalComplex_obj_X]
  have : IsIso gB := Hom.isIso_of_components _
  have : IsIso (Q.map gB) := inferInstance
  rw [hz, isIsoZero_iff_source_target_isZero] at this
  exact this.1.of_iso b

/-- Localizing at any entry of the family sends the Koszul object to zero. -/
theorem isZero_localization (f : Fin r → A) (i : Fin r)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (Localization.Away (f i)))] :
    IsZero
      ((ModuleCat.extendScalars (algebraMap A (Localization.Away (f i)))).mapDerivedCategory.obj
        (koszulDerived f)) :=
  isZero_extendScalars_of_isUnit f i (IsLocalization.Away.algebraMap_isUnit (f i))

private def snocMappingConeIso (f : Fin (r + 1) → A) :
    CochainComplex.mappingCone (f (Fin.last r) • 𝟙 P(Fin.init f)) ≅ P(f) := by
  let φ := Fintype.linearCombination A (Fin.init f)
  let g := f (Fin.last r)
  let l := LinearEquiv.piFinSnoc A (fun _ : Fin (r + 1) ↦ A)
  have hl : (φ.coprod (LinearMap.toSpanSingleton A A g)) ∘ₗ l.toLinearMap =
      Fintype.linearCombination A f := by
    apply LinearMap.ext
    intro x
    simp [φ, g, l, Fintype.linearCombination_apply, Fin.sum_univ_castSucc, Fin.init]
  have hg : extendMap (g • 𝟙 (koszulComplex φ)) e = f (Fin.last r) • 𝟙 P(Fin.init f) := by
    simp [g, φ]
  rw [← hg]
  exact homotopyCofiber.extendIso (g • 𝟙 (koszulComplex φ)) e ≪≫
    ((e).extendFunctor _).mapIso
      (koszulComplex.homotopyCofiberIso φ g ≪≫ (koszulComplex.mapIso l hl).symm)

/-- Appending the last entry of a nonempty family gives the cone of its action on the Koszul
object of the initial segment. -/
theorem exists_distinguished_triangle (f : Fin (r + 1) → A) :
    ∃ (a : koszulDerived (Fin.init f) ⟶ koszulDerived f)
      (b : koszulDerived f ⟶ (koszulDerived (Fin.init f))⟦(1 : ℤ)⟧),
      Triangle.mk (f (Fin.last r) • 𝟙 (koszulDerived (Fin.init f))) a b ∈ distTriang _ := by
  rw [koszulDerived_def, koszulDerived_def]
  let g := f (Fin.last r) • 𝟙 P(Fin.init f)
  let T := Q.mapTriangle.obj (CochainComplex.mappingCone.triangle g)
  let l := Q.mapIso (snocMappingConeIso f)
  refine ⟨T.mor₂ ≫ l.hom, l.inv ≫ T.mor₃, ?_⟩
  refine isomorphic_distinguished _ (mappingCone_triangle_distinguished g) _
    (Triangle.isoMk _ T (Iso.refl _) (Iso.refl _) l.symm ?_ ?_ ?_)
  · simp [T, g, Q.map_smul, Q.map_id]
  · simp [T]
  · simp [T]

end koszulDerived
end

end TauCeti
