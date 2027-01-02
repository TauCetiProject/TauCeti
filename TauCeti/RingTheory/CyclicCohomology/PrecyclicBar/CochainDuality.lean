/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.LinearYonedaObj
public import TauCeti.AlgebraicTopology.CyclicObject.CyclicBicomplex
public import TauCeti.RingTheory.CyclicCohomology.Periodicity.Basic
public import TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.Basic

/-!
# The cyclic bicomplex of cochains is dual to the cyclic complex of chains

Let `A` be a possibly nonunital algebra over a commutative ring `R`, and let `M` be an `R`-module.
An `M`-valued multilinear cochain in `q + 1` arguments is a morphism from `A^{⊗(q+1)}`, the term of
degree `q` of the precyclic bar construction, to `M`. Under this identification the differentials of
the cyclic bicomplex of cochains (`b` and `-b'` vertically, `1 - λ` and `N` horizontally) are the
transposes of those of the cyclic bicomplex of the precyclic bar construction, without signs.

The total complex of the bicomplex of chains is the cyclic complex `CC` of the mixed cone. Hence the
total complex of the bicomplex of cochains, extended by zero to negative degrees, is the complex of
morphisms from `CC` to `M`. The same holds for the Hochschild cochain complex and the Hochschild
complex of the precyclic bar construction.

## Main definitions

* `TauCeti.precyclicBar.totalDesc`: total cochains of degree `m` are the morphisms from the term of
  degree `m` of the cyclic complex to `M`.
* `TauCeti.precyclicBar.cyclicTotalComplexExtendIso`: the total complex of cochains is the dual of
  the cyclic complex.
* `TauCeti.precyclicBar.hochschildCochainComplexIso`: the Hochschild cochain complex is the dual of
  the Hochschild complex.

## Main results

* `TauCeti.precyclicBar.cyclicBicomplexHorizontal_comp_desc`,
  `TauCeti.precyclicBar.cyclicBicomplexVertical_comp_desc`: the differentials of the two
  bicomplexes are transposes of each other.
* `TauCeti.precyclicBar.cyclic_d_totalDesc`: so are the total differentials.
* `TauCeti.precyclicBar.cyclicS_f_totalDesc`: the periodicity map on total cochains is the transpose
  of the map `S` of the cyclic complex.
* `TauCeti.precyclicBar.cyclicπZero_B_mixedConeToHochschild_f_desc`: for unital `A`, Connes'
  operator on cochains is the transpose of the operator `B` of the mixed cone.

## References

* A. Connes, *Noncommutative Geometry*, Chapter III, §1.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §2.4.
-/

public section

noncomputable section

open CategoryTheory Limits PiTensorProduct
open ComplexShape (embeddingUpNat embeddingDownNatDownInt embeddingDownNatDownInt_f)

namespace TauCeti

universe u v

namespace precyclicBar

section NonUnital

variable {R : Type u} [CommRing R] {A : Type v} [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {M : ModuleCat.{max u v} R}

/-- The horizontal differential of the cyclic bicomplex of cochains is the transpose of that of
chains. -/
@[reassoc]
lemma cyclicBicomplexHorizontal_comp_desc (p q : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) M) :
    (precyclicBar R A).cyclicBicomplexHorizontal p q ≫ desc φ =
      desc (cyclicBicomplexHorizontal R A M p q φ) := by
  rcases p.even_or_odd with hp | hp
  · rw [PrecyclicObject.cyclicBicomplexHorizontal_of_even _ _ hp,
      cyclicBicomplexHorizontal_of_even hp]
    simp [End.sub_asHom, End.one_asHom, Preadditive.sub_comp]
  · rw [PrecyclicObject.cyclicBicomplexHorizontal_of_odd _ _ hp,
      cyclicBicomplexHorizontal_of_odd hp, cyclicNorm_comp_desc]

/-- The vertical differential of the cyclic bicomplex of cochains is the transpose of that of
chains. -/
@[reassoc]
lemma cyclicBicomplexVertical_comp_desc (p q : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) M) :
    (precyclicBar R A).cyclicBicomplexVertical p q ≫ desc φ =
      desc (cyclicBicomplexVertical R A M p q φ) := by
  rcases p.even_or_odd with hp | hp
  · rw [PrecyclicObject.cyclicBicomplexVertical_of_even _ _ hp, cyclicBicomplexVertical_of_even hp,
      hochschildBoundary_comp_desc]
  · rw [PrecyclicObject.cyclicBicomplexVertical_of_odd _ _ hp, cyclicBicomplexVertical_of_odd hp]
    simp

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
    rw [← hf, ← cyclicBicomplexHorizontal_comp_desc, ← cyclicBicomplexHorizontal_comp_desc, ← hf,
      PrecyclicObject.cyclicBicomplexHorizontal_naturality_assoc]

/-- Maps of cochains which are the transposes of the components of a morphism of precyclic bar
constructions commute with the vertical differentials of the cyclic bicomplexes. -/
lemma apply_cyclicBicomplexVertical (hf : ∀ q φ, f.app q ≫ desc φ = desc (g q φ)) (p q : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ B) M) :
    g (q + 1) (cyclicBicomplexVertical R B M p q φ) = cyclicBicomplexVertical R A M p q (g q φ) :=
  desc.injective <| by
    rw [← hf, ← cyclicBicomplexVertical_comp_desc, ← cyclicBicomplexVertical_comp_desc, ← hf,
      PrecyclicObject.cyclicBicomplexVertical_naturality_assoc]

end Naturality

/-! ### Total cochains -/

variable (R A M) in
/-- Total cochains of degree `m` of the cyclic bicomplex are the morphisms to `M` from the term of
degree `m` of the cyclic complex: the component `x_q` is the restriction to the entry in row `q`.
The degree of the chains is an integer `n` with `m = n`. -/
def totalDesc {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) :
    cyclicTotalCochains R A M m ≃ₗ[R] ((precyclicBar R A).mixedCone.cyclic.X n ⟶ M) where
  toFun x := (precyclicBar R A).cyclicBicomplexDesc (fun q ↦ desc (x.val q)) n
  map_add' x y := PrecyclicObject.cyclic_mixedCone_hom_ext fun p q hpq ↦ by simp
  map_smul' r x := PrecyclicObject.cyclic_mixedCone_hom_ext fun p q hpq ↦ by simp
  invFun f := ⟨fun q ↦ if hq : q ≤ m then
      desc.symm ((precyclicBar R A).cyclicBicomplexι (m - q) q n (by omega) ≫ f) else 0,
    mem_cyclicTotalCochains_iff.2 fun q hq ↦ dite_eq_right (by omega)⟩
  left_inv x := Subtype.ext <| funext fun q ↦ by
    by_cases hq : q ≤ m
    · simp [hq, -desc_symm_apply]
    · simp [hq, coe_cyclicTotalCochains_apply_of_lt x (not_le.1 hq)]
  right_inv f := PrecyclicObject.cyclic_mixedCone_hom_ext fun p q hpq ↦ by
    obtain rfl : p = m - q := by omega
    simp [show q ≤ m by omega, -desc_symm_apply]

/-- On the entry in row `q` of the cyclic bicomplex, `totalDesc R A M h x` is the component `x_q`.
-/
@[reassoc (attr := simp)]
lemma cyclicBicomplexι_totalDesc {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) (x : cyclicTotalCochains R A M m)
    (p q : ℕ) (hpq : (p + q : ℤ) = n) :
    (precyclicBar R A).cyclicBicomplexι p q n hpq ≫ totalDesc R A M h x = desc (x.val q) :=
  PrecyclicObject.cyclicBicomplexι_cyclicBicomplexDesc ..

/-- The total differential of cochains is the transpose of the differential of the cyclic
complex. -/
@[reassoc]
lemma cyclic_d_totalDesc {m : ℕ} {n n' : ℤ} (h : (m : ℤ) = n) (h' : ((m + 1 : ℕ) : ℤ) = n')
    (x : cyclicTotalCochains R A M m) :
    (precyclicBar R A).mixedCone.cyclic.d n' n ≫ totalDesc R A M h x =
      totalDesc R A M h' (cyclicTotalDifferential R A M m x) := by
  refine PrecyclicObject.cyclic_mixedCone_hom_ext fun p q hpq ↦ ?_
  rw [cyclicBicomplexι_totalDesc]
  rcases p with _ | p <;> rcases q with _ | q
  · omega
  · obtain rfl : q = m := by omega
    rw [PrecyclicObject.cyclicBicomplexι_zero_succ_d_assoc _ _ _ n _ (by omega)]
    simp [cyclicBicomplexVertical_comp_desc]
  · rw [PrecyclicObject.cyclicBicomplexι_succ_zero_d_assoc _ _ _ n _ (by omega)]
    obtain rfl : p = m := by omega
    simp [cyclicBicomplexHorizontal_comp_desc]
  · rw [PrecyclicObject.cyclicBicomplexι_succ_succ_d_assoc _ _ _ _ n _ (by omega) (by omega)]
    obtain rfl : m = p + q + 1 := by omega
    simp [cyclicBicomplexVertical_comp_desc, cyclicBicomplexHorizontal_comp_desc,
      Preadditive.add_comp, add_comm, show p + q + 1 - q = p + 1 by omega]

/-- The periodicity map on total cochains is the transpose of the map `S` of the cyclic complex. -/
@[reassoc]
lemma cyclicS_f_totalDesc {m : ℕ} {n : ℤ} (h : (m : ℤ) = n - 2) (x : cyclicTotalCochains R A M m) :
    (precyclicBar R A).mixedCone.cyclicS.f n ≫ totalDesc R A M h x =
      totalDesc R A M (m := m + 2) (by omega) (cyclicTotalPeriodicity R A M m x) := by
  refine PrecyclicObject.cyclic_mixedCone_hom_ext fun p q hpq ↦ ?_
  rw [cyclicBicomplexι_totalDesc, coe_cyclicTotalPeriodicity_apply]
  obtain hp | ⟨p, rfl⟩ := (lt_or_ge p 2).imp_right Nat.exists_eq_add_of_le'
  · rw [PrecyclicObject.cyclicBicomplexι_cyclicS_f_of_lt_two_assoc _ hp, zero_comp,
      coe_cyclicTotalCochains_apply_of_lt x (by omega), map_zero]
  · rw [PrecyclicObject.cyclicBicomplexι_add_two_cyclicS_f_assoc]
    -- The term of degree `n` of `CC[2]` is by definition that of degree `n - 2` of `CC`.
    exact cyclicBicomplexι_totalDesc h x p q _

/-- The component in row `q` of the total cochain of a morphism `f` is the restriction of `f` to the
entry in row `q`. -/
lemma totalDesc_symm_val {m : ℕ} {n : ℤ} (h : (m : ℤ) = n)
    (f : (precyclicBar R A).mixedCone.cyclic.X n ⟶ M) (p q : ℕ) (hpq : (p + q : ℤ) = n) :
    ((totalDesc R A M h).symm f).val q =
      desc.symm ((precyclicBar R A).cyclicBicomplexι p q n hpq ≫ f) := by
  rw [LinearEquiv.eq_symm_apply, ← cyclicBicomplexι_totalDesc h _ p q hpq,
    LinearEquiv.apply_symm_apply]

/-- In negative degrees there are no cochains on the cyclic complex of the mixed cone. -/
private lemma isZero_linearYonedaObj_X {n : ℤ} (hn : n < 0) :
    IsZero (((precyclicBar R A).mixedCone.cyclic.linearYonedaObj R M).X n) :=
  have hz : IsZero ((precyclicBar R A).mixedCone.cyclic.X n) :=
    MixedComplex.isZero_cyclic_X_of_neg _ (fun _ ↦ (precyclicBar R A).isZero_mixedCone_X) hn
  @ModuleCat.isZero_of_subsingleton _ _ _ ⟨hz.eq_of_src⟩

/-- The extension by zero of the total complex of cochains vanishes in negative degrees. -/
private lemma isZero_extend_cyclicTotalComplex_X {n : ℤ} (hn : n < 0) :
    IsZero (((cyclicTotalComplex R A M).extend embeddingUpNat).X n) :=
  (cyclicTotalComplex R A M).isZero_extend_X _ _ fun i hi ↦ by
    simp only [ComplexShape.embeddingUpNat_f] at hi
    omega

variable (R A M) in
/-- The components of `cyclicTotalComplexExtendIso`. -/
private def extendXIsoLinearYonedaObj : ∀ n : ℤ,
    ((cyclicTotalComplex R A M).extend embeddingUpNat).X n ≅
      ((precyclicBar R A).mixedCone.cyclic.linearYonedaObj R M).X n
  | .ofNat m => (cyclicTotalComplex R A M).extendXIso embeddingUpNat (i := m) rfl ≪≫
      cyclicTotalComplexXIso R A M m ≪≫ (totalDesc R A M (n := .ofNat m) rfl).toModuleIso
  | .negSucc m => (isZero_extend_cyclicTotalComplex_X (Int.negSucc_lt_zero m)).iso
      (isZero_linearYonedaObj_X (Int.negSucc_lt_zero m))

variable (M) in
/-- In natural degrees, `extendXIsoLinearYonedaObj` is `totalDesc`. -/
private lemma extendXIsoLinearYonedaObj_hom {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) :
    (extendXIsoLinearYonedaObj R A M n).hom =
      ((cyclicTotalComplex R A M).extendXIso embeddingUpNat h).hom ≫
        (cyclicTotalComplexXIso R A M m).hom ≫
          (totalDesc R A M h).toModuleIso.hom := by
  subst h
  -- The degree `(m : ℤ)` is by definition `.ofNat m`, the first case of the definition.
  rfl

variable (R A M) in
/-- **Duality of the cyclic bicomplexes.** The total complex of the cyclic bicomplex of cochains,
extended by zero to negative degrees, is the complex of morphisms to `M` from the cyclic complex of
the mixed cone of the precyclic bar construction. -/
def cyclicTotalComplexExtendIso :
    (cyclicTotalComplex R A M).extend embeddingUpNat ≅
      (precyclicBar R A).mixedCone.cyclic.linearYonedaObj R M :=
  HomologicalComplex.Hom.isoOfComponents (extendXIsoLinearYonedaObj R A M) (by
    rintro n _ rfl
    obtain ⟨m, rfl⟩ | hn := (le_or_gt 0 n).imp_left Int.eq_ofNat_of_zero_le
    · have h : ((m + 1 : ℕ) : ℤ) = m + 1 := Nat.cast_succ m
      rw [(cyclicTotalComplex R A M).extend_d_eq embeddingUpNat
          (ComplexShape.embeddingUpNat_f m) h,
        extendXIsoLinearYonedaObj_hom M rfl, extendXIsoLinearYonedaObj_hom M h]
      ext x
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply,
        cyclicTotalComplex_d_apply]
      -- The differential of the dual complex is by definition precomposition with that of `CC`.
      exact cyclic_d_totalDesc rfl h _
    · exact (isZero_extend_cyclicTotalComplex_X hn).eq_of_src _ _)

variable (R A M) in
/-- In natural degrees, `cyclicTotalComplexExtendIso` is `totalDesc`. -/
lemma cyclicTotalComplexExtendIso_hom_f {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) :
    (cyclicTotalComplexExtendIso R A M).hom.f n =
      ((cyclicTotalComplex R A M).extendXIso embeddingUpNat h).hom ≫
        (cyclicTotalComplexXIso R A M m).hom ≫ (totalDesc R A M h).toModuleIso.hom :=
  extendXIsoLinearYonedaObj_hom M h

/-! ### Hochschild cochains -/

variable (R A M) in
/-- The Hochschild cochain complex is the complex of morphisms from the Hochschild complex of the
precyclic bar construction to `M`. In degree `m` the isomorphism is `precyclicBar.desc`. -/
def hochschildCochainComplexIso :
    hochschildCochainComplex R A M ≅ (precyclicBar R A).hochschildComplex.linearYonedaObj R M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m ↦ hochschildCochainComplexXIso R A M m ≪≫ (desc (n := m) (M := M)).toModuleIso) (by
      rintro m _ rfl
      ext φ
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.trans_hom,
        hochschildCochainComplex_d_apply]
      -- The differential of the dual complex is by definition precomposition with that of chains.
      exact ((congrArg (· ≫ _) (PrecyclicObject.hochschildComplex_d _ m)).trans
        (hochschildBoundary_comp_desc _)))

variable (R A M) in
/-- In degree `m`, `hochschildCochainComplexIso` is `precyclicBar.desc`. -/
lemma hochschildCochainComplexIso_hom_f (m : ℕ) :
    (hochschildCochainComplexIso R A M).hom.f m =
      (hochschildCochainComplexXIso R A M m).hom ≫ (desc (n := m) (M := M)).toModuleIso.hom :=
  (rfl)

end NonUnital

/-! ### Connes' operator for a unital algebra -/

section Unital

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A] {M : ModuleCat.{max u v} R}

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
  rw [cyclicBicomplexι_totalDesc, coe_cyclicCochainsToTotal_apply]
  rcases p with _ | _ | p
  · obtain rfl : q = m := by omega
    rw [PrecyclicObject.cyclicBicomplexι_zero_cyclicπZero_assoc, Pi.single_eq_same, ← connesB_desc]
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
    exact ((precyclicBar R A).cyclicBicomplexι_one_cyclicπZero_assoc q _).trans (hB.trans zero_comp)
  · rw [PrecyclicObject.cyclicBicomplexι_add_two_cyclicπZero_assoc, zero_comp,
      Pi.single_eq_of_ne (by omega), map_zero]

end Unital

end precyclicBar

end TauCeti
