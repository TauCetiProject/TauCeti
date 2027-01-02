/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.RingTheory.CyclicCohomology.ExactSequence
public import TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.CochainDuality

/-!
# The evaluation pairing of cyclic cohomology with cyclic homology

Let `A` be a possibly nonunital algebra over a commutative ring `R`, and let `M` be an `R`-module.
Evaluating cochains on chains gives `R`-linear maps

`H^m(Tot) → Hom_R(HC_m(A), M)`, `HH^m(A, Hom_R(A, M)) → Hom_R(HH_m(A), M)`,

where `H^m(Tot)` is the cohomology of the cyclic bicomplex of cochains, `HC_m(A)` is the homology of
the cyclic complex `CC` of the mixed cone of the precyclic bar construction of `A`, and `HH_m(A)` is
the homology of its Hochschild complex. Both are the Kronecker maps of the chain complexes, through
the identifications of cochains with morphisms out of chains of
`TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.CochainDuality`. They are bijective if `M` is an
injective `R`-module.

These maps carry the SBI sequence of cochains to the transpose of Connes' sequence of chains: the
cochain maps `S`, `I` and `B` are the transposes of the chain maps `S`, `I` and `B`, with no signs
or factors. For `S` and `I` this holds for nonunital algebras. The map `B` on Hochschild cochains
uses the unit of `A`, and the unit also identifies `HH_m(A)` with the homology of the mixed cone.

Here `S` is the shift of the columns of the bicomplex. Over `ℚ` it differs by a nonzero rational
factor from Connes' periodicity operator on the cohomology of cyclic cochains.

## Main definitions

* `TauCeti.precyclicBar.cyclicEvaluation`: the evaluation of `H^m(Tot)` on cyclic homology.
* `TauCeti.precyclicBar.hochschildEvaluation`: the evaluation of Hochschild cohomology on Hochschild
  homology.

## Main results

* `TauCeti.precyclicBar.homologyπ_cyclicEvaluation_cyclicTotalHomologyMk`,
  `TauCeti.precyclicBar.homologyπ_hochschildEvaluation_mk`: the values on classes.
* `TauCeti.precyclicBar.cyclicEvaluation_bijective`,
  `TauCeti.precyclicBar.hochschildEvaluation_bijective`: both are bijective for injective `M`.
* `TauCeti.precyclicBar.cyclicEvaluation_naturality`: naturality in the algebra.
* `TauCeti.precyclicBar.cyclicHomologyS_cyclicEvaluation`,
  `TauCeti.precyclicBar.hochschildHomologyToMixedCone_cyclicEvaluation`,
  `TauCeti.precyclicBar.cyclicHomologyB_hochschildEvaluation`: compatibility with `S`, `I` and `B`.

## References

* A. Connes, *Noncommutative Geometry*, Chapter III, §1.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §2.4.
-/

public section

noncomputable section

open CategoryTheory Limits PiTensorProduct HomologicalComplex
open ComplexShape (embeddingUpNat embeddingDownNatDownInt embeddingDownNatDownInt_f)

namespace TauCeti

universe u v

namespace precyclicBar

section NonUnital

variable {R : Type u} [CommRing R] {A : Type v} [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {M : ModuleCat.{max u v} R}

/-! ### Cyclic cohomology and cyclic homology -/

variable (R A M) in
/-- The evaluation pairing of the cohomology of the cyclic bicomplex of cochains with cyclic
homology, as an `R`-linear map `H^m(Tot) → Hom_R(HC_m(A), M)`. The degree of the chains is an
integer `n` with `m = n`. -/
def cyclicEvaluation {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) :
    (cyclicTotalComplex R A M).homology m →ₗ[R]
      ((precyclicBar R A).mixedCone.cyclic.homology n ⟶ M) :=
  ChainComplex.kronecker R (precyclicBar R A).mixedCone.cyclic M n ∘ₗ
    (((cyclicTotalComplex R A M).extendHomologyIso embeddingUpNat h).symm ≪≫
      homologyMapIso (cyclicTotalComplexExtendIso R A M) n).toLinearEquiv.toLinearMap

/-- The evaluation of the class of a total cocycle `x` on the class of a cycle is the value of `x`
on that cycle. -/
@[reassoc (attr := simp)]
theorem homologyπ_cyclicEvaluation_cyclicTotalHomologyMk {m : ℕ} {n : ℤ} (h : (m : ℤ) = n)
    (x : LinearMap.ker (cyclicTotalDifferential R A M m)) :
    (precyclicBar R A).mixedCone.cyclic.homologyπ n ≫
        cyclicEvaluation R A M h (cyclicTotalHomologyMk R A M m x) =
      (precyclicBar R A).mixedCone.cyclic.iCycles n ≫ totalDesc R A M h x.val := by
  let K := cyclicTotalComplex R A M
  let z : K.cycles m := K.moduleCatCyclesMk _ (m + 1) (CochainComplex.next ℕ m)
    ((mem_ker_cyclicTotalDifferential_iff R A M m x.val).1 x.property)
  have hz : (cyclicTotalComplexXIso R A M m).hom (K.iCycles m z) = x.val := by simp [z, K]
  rw [cyclicTotalHomologyMk_eq_homologyπ x z hz]
  have hπ := ConcreteCategory.congr_hom (K.homologyπ_extendHomologyIso_inv_assoc embeddingUpNat h
    (homologyMap (cyclicTotalComplexExtendIso R A M).hom n)) z
  rw [homologyπ_naturality] at hπ
  have hi := ConcreteCategory.congr_hom (K.extendCyclesIso_inv_iCycles_assoc embeddingUpNat h
    ((cyclicTotalComplexExtendIso R A M).hom.f n)) z
  rw [← cyclesMap_i, cyclicTotalComplexExtendIso_hom_f R A M h, Iso.inv_hom_id_assoc] at hi
  simp only [ModuleCat.comp_apply, hz] at hπ hi
  refine (congrArg (fun c ↦ _ ≫ ChainComplex.kronecker R _ M n c) hπ).trans ?_
  rw [ChainComplex.kronecker_homologyπ]
  exact congrArg (_ ≫ ·) hi

/-- **Duality of cyclic cohomology and cyclic homology.** If `M` is injective, the evaluation
pairing identifies `H^m(Tot)` with `Hom_R(HC_m(A), M)`. -/
theorem cyclicEvaluation_bijective [Injective M] {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) :
    Function.Bijective (cyclicEvaluation R A M h) :=
  (ChainComplex.kronecker_bijective n).comp (LinearEquiv.bijective _)

/-- The map `S` of the cyclic complex is the transpose of the periodicity map on total cochains. -/
@[reassoc]
lemma cyclicS_f_totalDesc {m : ℕ} {n : ℤ} (h : (m : ℤ) = n - 2) (x : cyclicTotalCochains R A M m) :
    (precyclicBar R A).mixedCone.cyclicS.f n ≫ totalDesc R A M h x =
      totalDesc R A M (m := m + 2) (by omega) (cyclicTotalPeriodicity R A M m x) := by
  refine PrecyclicObject.cyclic_mixedCone_hom_ext fun p q hpq ↦ ?_
  rw [bicomplexι_totalDesc, coe_cyclicTotalPeriodicity_apply]
  obtain hp | ⟨p, rfl⟩ := (lt_or_ge p 2).imp_right Nat.exists_eq_add_of_le'
  · rw [PrecyclicObject.bicomplexι_cyclicS_f_of_lt_two_assoc _ hp, zero_comp,
      coe_cyclicTotalCochains_apply_of_lt x (by omega), map_zero]
  · rw [PrecyclicObject.bicomplexι_add_two_cyclicS_f_assoc]
    exact bicomplexι_totalDesc h x p q _

/-- **Evaluation is compatible with `S`**: the map `S : H^m(Tot) → H^(m+2)(Tot)` is the transpose of
`S : HC_(m+2)(A) → HC_m(A)`. -/
theorem cyclicHomologyS_cyclicEvaluation {m : ℕ} {n : ℤ} (h : (m : ℤ) = n - 2)
    (c : (cyclicTotalComplex R A M).homology m) :
    (precyclicBar R A).mixedCone.cyclicHomologyS n ≫ cyclicEvaluation R A M h c =
      cyclicEvaluation R A M (m := m + 2) (by omega)
        (cyclicTotalHomologyPeriodicity R A M m c) := by
  obtain ⟨x, rfl⟩ := cyclicTotalHomologyMk_surjective m c
  rw [← cancel_epi ((precyclicBar R A).mixedCone.cyclic.homologyπ n),
    cyclicTotalHomologyPeriodicity_cyclicTotalHomologyMk,
    homologyπ_cyclicEvaluation_cyclicTotalHomologyMk,
    MixedComplex.homologyπ_cyclicHomologyS_assoc,
    homologyπ_cyclicEvaluation_cyclicTotalHomologyMk, ← cyclicS_f_totalDesc h]
  -- The term of degree `n` of `CC[2]` is by definition that of degree `n - 2` of `CC`.
  exact (liftCycles_i_assoc ..).trans (Category.assoc ..)

/-! ### Naturality -/

section Naturality

variable {B : Type v} [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  {f : precyclicBar R A ⟶ precyclicBar R B}
  {g : ∀ q : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ B) M →ₗ[R]
    MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) M}

/-- Maps of cochains which are the transposes of the components of a morphism of precyclic bar
constructions commute with the horizontal differentials of the cyclic bicomplexes. -/
lemma apply_cyclicBicomplexHorizontal (hf : ∀ q φ, f.app q ≫ desc φ = desc (g q φ)) (p q : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ B) M) :
    g q (cyclicBicomplexHorizontal R B M p q φ) = cyclicBicomplexHorizontal R A M p q (g q φ) :=
  desc.injective <| by
    rw [← hf, ← bicomplexHorizontal_comp_desc, ← bicomplexHorizontal_comp_desc, ← hf,
      PrecyclicObject.bicomplexHorizontal_naturality_assoc]

/-- Maps of cochains which are the transposes of the components of a morphism of precyclic bar
constructions commute with the vertical differentials of the cyclic bicomplexes. -/
lemma apply_cyclicBicomplexVertical (hf : ∀ q φ, f.app q ≫ desc φ = desc (g q φ)) (p q : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ B) M) :
    g (q + 1) (cyclicBicomplexVertical R B M p q φ) = cyclicBicomplexVertical R A M p q (g q φ) :=
  desc.injective <| by
    rw [← hf, ← bicomplexVertical_comp_desc, ← bicomplexVertical_comp_desc, ← hf,
      PrecyclicObject.bicomplexVertical_naturality_assoc]

/-- **Naturality of the evaluation pairing.** For a morphism `f` of precyclic bar constructions and
its transpose `g` on cochains, the map induced by `g` on `H^m(Tot)` is the transpose of the map
induced by `f` on cyclic homology. A homomorphism of nonunital algebras gives the morphism
`precyclicBarMap`, whose transpose is the pullback of cochains by `precyclicBarMap_app_comp_desc`.
-/
theorem cyclicEvaluation_naturality (hf : ∀ q φ, f.app q ≫ desc φ = desc (g q φ)) {m : ℕ} {n : ℤ}
    (h : (m : ℤ) = n) (c : (cyclicTotalComplex R B M).homology m) :
    homologyMap (MixedComplex.cyclicMap (PrecyclicObject.mixedConeMap f)) n ≫
        cyclicEvaluation R B M h c =
      cyclicEvaluation R A M h (cyclicTotalHomologyMapRows g (apply_cyclicBicomplexHorizontal hf)
        (apply_cyclicBicomplexVertical hf) m c) := by
  obtain ⟨x, rfl⟩ := cyclicTotalHomologyMk_surjective m c
  rw [← cancel_epi ((precyclicBar R A).mixedCone.cyclic.homologyπ n),
    cyclicTotalHomologyMapRows_cyclicTotalHomologyMk,
    homologyπ_cyclicEvaluation_cyclicTotalHomologyMk, homologyπ_naturality_assoc,
    homologyπ_cyclicEvaluation_cyclicTotalHomologyMk, cyclesMap_i_assoc]
  congr 1
  refine PrecyclicObject.cyclic_mixedCone_hom_ext fun p q hpq ↦ ?_
  simp [hf]

end Naturality

/-! ### Hochschild cohomology and Hochschild homology -/

variable (R A M) in
/-- The evaluation pairing of Hochschild cohomology with Hochschild homology, as an `R`-linear map
`HH^m(A, Hom_R(A, M)) → Hom_R(HH_m(A), M)`. Here `HH_m(A)` is the homology of the Hochschild complex
`(A^{⊗(m+1)}, b)`, which for nonunital `A` need not agree with the homology of the mixed cone. -/
def hochschildEvaluation (m : ℕ) :
    hochschildCohomology R A M m →ₗ[R] ((precyclicBar R A).hochschildComplex.homology m ⟶ M) :=
  ChainComplex.kronecker R (precyclicBar R A).hochschildComplex M m ∘ₗ
    (homologyMapIso (hochschildCochainComplexIso R A M) m).toLinearEquiv.toLinearMap

/-- The evaluation of the class of a Hochschild cocycle `φ` on the class of a cycle is the value of
`φ` on that cycle. -/
@[reassoc (attr := simp)]
theorem homologyπ_hochschildEvaluation_mk {m : ℕ} (φ : hochschildCocycles R A M m) :
    (precyclicBar R A).hochschildComplex.homologyπ m ≫
        hochschildEvaluation R A M m (hochschildCohomology.mk R A M m φ) =
      (precyclicBar R A).hochschildComplex.iCycles m ≫ desc φ.val := by
  let K := hochschildCochainComplex R A M
  obtain ⟨z, hz⟩ : ∃ z : K.cycles m,
      (hochschildCochainComplexXIso R A M m).hom (K.iCycles m z) = φ.val :=
    ⟨K.moduleCatCyclesMk ((hochschildCochainComplexXIso R A M m).inv φ.val) (m + 1)
      (CochainComplex.next ℕ m) (by
        apply (ModuleCat.mono_iff_injective (hochschildCochainComplexXIso R A M (m + 1)).hom).1
          inferInstance
        rw [hochschildCochainComplex_d_apply, Iso.inv_hom_id_apply, map_zero,
          mem_hochschildCocycles_iff.1 φ.property]), by simp [K]⟩
  rw [hochschildCohomology.mk_eq_homologyπ R A M φ z hz]
  have hπ := ConcreteCategory.congr_hom
    (homologyπ_naturality (hochschildCochainComplexIso R A M).hom m) z
  have hi := ConcreteCategory.congr_hom (cyclesMap_i (hochschildCochainComplexIso R A M).hom m) z
  rw [hochschildCochainComplexIso_hom_f] at hi
  simp only [ModuleCat.comp_apply] at hπ hi
  refine (congrArg (fun c ↦ _ ≫ ChainComplex.kronecker R _ M m c) hπ).trans ?_
  rw [ChainComplex.kronecker_homologyπ]
  exact congrArg (_ ≫ ·) (hi.trans (congrArg desc hz))

/-- **Duality of Hochschild cohomology and Hochschild homology.** If `M` is injective, the
evaluation pairing identifies `HH^m(A, Hom_R(A, M))` with `Hom_R(HH_m(A), M)`. -/
theorem hochschildEvaluation_bijective [Injective M] (m : ℕ) :
    Function.Bijective (hochschildEvaluation R A M m) :=
  (ChainComplex.kronecker_bijective m).comp (LinearEquiv.bijective _)

/-- **Evaluation is compatible with `I`**: the map `I : H^m(Tot) → HH^m(A, Hom_R(A, M))` is the
transpose of `I : HH_m(A) → HC_m(A)`, the map induced by the inclusion of the Hochschild complex as
column zero of the cyclic bicomplex. -/
theorem hochschildHomologyToMixedCone_cyclicEvaluation {m : ℕ} {n : ℤ} (h : (m : ℤ) = n)
    (c : (cyclicTotalComplex R A M).homology m) :
    (precyclicBar R A).hochschildHomologyToMixedCone h ≫
        homologyMap (precyclicBar R A).mixedCone.toCyclic n ≫ cyclicEvaluation R A M h c =
      hochschildEvaluation R A M m (homologyMap (cyclicTotalComplexToHochschild R A M) m c) := by
  subst h
  obtain ⟨x, rfl⟩ := cyclicTotalHomologyMk_surjective m c
  rw [← cancel_epi ((precyclicBar R A).hochschildComplex.homologyπ m),
    homologyMap_cyclicTotalComplexToHochschild_cyclicTotalHomologyMk,
    homologyπ_hochschildEvaluation_mk,
    PrecyclicObject.homologyπ_hochschildHomologyToMixedCone_assoc, homologyπ_naturality_assoc,
    homologyπ_cyclicEvaluation_cyclicTotalHomologyMk, cyclesMap_i_assoc, cyclesMap_i_assoc,
    extendCyclesIso_inv_iCycles_assoc, PrecyclicObject.hochschildToMixedCone_f,
    Category.assoc, PrecyclicObject.inHochschild_toCyclic_f_assoc, Iso.inv_hom_id_assoc,
    bicomplexι_totalDesc]

end NonUnital

/-! ### Connes' operator for a unital algebra -/

section Unital

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A] {M : ModuleCat.{max u v} R}

/-- Connes' operator on cochains is the transpose of `(1 - T) s N`. -/
lemma connesB_desc {m : ℕ} (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ A) M) :
    ((precyclicBar R A).cyclicNorm m).asHom ≫ (barContraction R A).hom m (m + 1) ≫
        (1 - (precyclicBar R A).cyclicOperator (m + 1)).asHom ≫ desc φ =
      desc (connesB R A M m φ) := by
  have h : (1 - (precyclicBar R A).cyclicOperator (m + 1)).asHom ≫ desc φ =
      desc (φ - cyclicOperator R A M (m + 1) φ) := by
    simp [End.sub_asHom, End.one_asHom, Preadditive.sub_comp]
  have hs : (barContraction R A).hom m (m + 1) ≫ desc (φ - cyclicOperator R A M (m + 1) φ) =
      desc (TauCeti.barContraction R A M m (φ - cyclicOperator R A M (m + 1) φ)) :=
    hom_ext fun a ↦ by
      -- The term of degree `m` of the bar complex is by definition that of `precyclicBar R A`.
      rw [desc_tprod, TauCeti.barContraction_apply]
      exact (congrArg _ (barContraction_hom_tprod m a)).trans (desc_tprod _ _)
  rw [h, hs, cyclicNorm_comp_desc, connesB_apply]

/-- The cyclic cochain `B φ` in column zero of the bicomplex is the transpose of the operator `B` of
the mixed cone on the column of `u ^ 0`, followed by the retraction onto the Hochschild complex. -/
lemma cyclicπZero_B_mixedConeToHochschild_f_desc {m : ℕ} {n k : ℤ} (h : (m : ℤ) = n)
    (h' : ((m + 1 : ℕ) : ℤ) = k)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ A) M) :
    (precyclicBar R A).mixedCone.cyclicπZero n ≫ (precyclicBar R A).mixedCone.B n k ≫
        (PrecyclicObject.mixedConeToHochschild (barContraction R A)).f k ≫
          ((precyclicBar R A).hochschildComplex.extendXIso embeddingDownNatDownInt
            ((embeddingDownNatDownInt_f (m + 1)).trans h')).hom ≫ desc φ =
      totalDesc R A M h (cyclicCochainsToTotal R A M m
        ⟨connesB R A M m φ, connesB_mem_cyclicCochains φ⟩) := by
  subst h h'
  refine PrecyclicObject.cyclic_mixedCone_hom_ext fun p q hpq ↦ ?_
  rw [bicomplexι_totalDesc, coe_cyclicCochainsToTotal_apply]
  rcases p with _ | _ | p
  · obtain rfl : q = m := by omega
    rw [PrecyclicObject.bicomplexι_zero_cyclicπZero_assoc, Pi.single_eq_same, ← connesB_desc]
    have hB := (precyclicBar R A).inHochschild_B_assoc q
      ((PrecyclicObject.mixedConeToHochschild (barContraction R A)).f (q + 1) ≫
        ((precyclicBar R A).hochschildComplex.extendXIso embeddingDownNatDownInt
          (embeddingDownNatDownInt_f (q + 1))).hom ≫ desc φ)
    rw [PrecyclicObject.inBar_mixedConeToHochschild_f_assoc] at hB
    -- The casts `((q + 1 : ℕ) : ℤ)` and `(q : ℤ) + 1` agree by definition.
    refine hB.trans ?_
    simp
  · obtain rfl : m = q + 1 := by omega
    have hB := (precyclicBar R A).inBar_B_assoc q (q + 1 + 1)
      ((PrecyclicObject.mixedConeToHochschild (barContraction R A)).f (q + 1 + 1) ≫
        ((precyclicBar R A).hochschildComplex.extendXIso embeddingDownNatDownInt
          (embeddingDownNatDownInt_f (q + 1 + 1))).hom ≫ desc φ)
    rw [Pi.single_eq_of_ne (by omega), map_zero]
    -- The casts `((q + 1 : ℕ) : ℤ)` and `(q : ℤ) + 1` agree by definition.
    exact ((precyclicBar R A).bicomplexι_one_cyclicπZero_assoc q _).trans (hB.trans zero_comp)
  · rw [PrecyclicObject.bicomplexι_add_two_cyclicπZero_assoc, zero_comp,
      Pi.single_eq_of_ne (by omega), map_zero]

/-- **Evaluation is compatible with `B`**: for a unital algebra, the map
`B : HH^(m+1)(A, Hom_R(A, M)) → H^m(Tot)` is the transpose of `B : HC_m(A) → HH_(m+1)(A)`, the
connecting map of Connes' sequence for the mixed cone, followed by the identification of the
homology of the mixed cone with Hochschild homology. -/
theorem cyclicHomologyB_hochschildEvaluation {m : ℕ} {n : ℤ} (h : (m : ℤ) = n - 2)
    (c : hochschildCohomology R A M (m + 1)) :
    (precyclicBar R A).mixedCone.cyclicHomologyB n ≫
        (PrecyclicObject.mixedConeHomologyIso (n := m + 1) (barContraction R A) (by omega)).hom ≫
          hochschildEvaluation R A M (m + 1) c =
      cyclicEvaluation R A M h (cyclicTotalHomologyConnesB R A M m c) := by
  obtain ⟨φ, rfl⟩ := hochschildCohomology.mk_surjective R A M (m + 1) c
  let X := (precyclicBar R A).mixedCone
  have hB := X.liftCycles_homologyπ_cyclicHomologyB (X.cyclic.iCycles (n - 2)) (by simp)
  rw [liftCycles_iCycles, Category.id_comp] at hB
  rw [← cancel_epi (X.cyclic.homologyπ (n - 2)), reassoc_of% hB, cyclicTotalHomologyConnesB_mk,
    homologyπ_cyclicEvaluation_cyclicTotalHomologyMk, PrecyclicObject.mixedConeHomologyIso_hom,
    Category.assoc, homologyπ_naturality_assoc, homologyπ_extendHomologyIso_hom_assoc,
    homologyπ_hochschildEvaluation_mk, extendCyclesIso_hom_iCycles_assoc, cyclesMap_i_assoc,
    liftCycles_i_assoc]
  simp only [Category.assoc]
  exact congrArg (_ ≫ ·) (cyclicπZero_B_mixedConeToHochschild_f_desc h (by omega) φ.val)

end Unital

end precyclicBar

end TauCeti
