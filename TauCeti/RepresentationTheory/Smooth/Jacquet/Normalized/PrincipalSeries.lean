/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GeneralLinear
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.WeylConj
import TauCeti.Algebra.Homology.Ext.SplitChain
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LocalField.Haar.Parabolic.WeylModulus
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.NumberTheory.LocalField.UpperUnitriangular
import TauCeti.RepresentationTheory.Induction.Mackey.BruhatCell
import TauCeti.RepresentationTheory.Smooth.Center.Ext
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Jacquet
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Comparison
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey.ShortExact
import TauCeti.RepresentationTheory.Smooth.Jacquet.Exact
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# The Jacquet module of a principal series of `GLₙ`

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `A` be a
commutative ring with a chosen unit `r` such that `r² = q`. Let `B = T N` be the group of upper
triangular matrices in `GLₙ(F)`, with `T` the diagonal matrices. For a smooth representation `W` of
`T` and a permutation `w`, let `W^w` be the representation `t ↦ W(w⁻¹ t w)`, the restriction of `W`
along `TauCeti.weylConj F w`. This file shows that `r_B(i_B W)` is built from the `n!`
representations `W^w` by successive extensions, for the normalized induction functor `i_B` and the
normalized Jacquet functor `r_B`.

For a smooth character `χ` of `T` the pieces are the characters `χ^w`. If `χ` is regular, which
means that `χ^w ≠ χ` for all `w ≠ 1`, then there are no extensions between them over a field, and
`r_B(i_B χ)` is the direct sum of the `χ^w`. Over a ring, the same holds if for every `w ≠ 1` some
value of `χ^w - χ` is a unit. If `χ` is not regular, then `r_B(i_B χ)` need not be a direct sum of
characters.

## The proof

The `B`-orbits on `GLₙ(F) ⧸ B` are the Bruhat cells, which are locally closed. So the restriction of
`i_B W` to `B` has a filtration with graded pieces `c-Ind_{B ∩ w B w⁻¹}^B`, by
`TauCeti.SmoothRep.shortExact_cIndMackeyStep`. The Jacquet functor is exact, and since
`B ∩ w B w⁻¹` contains `T`, it sends the piece of `w` to `W^w` twisted by a character, by
`TauCeti.SmoothRep.nonempty_jacquetFunctor_cIndFunctor_obj_iso_of_forall_mem`. This character is

`t ↦ δ^{-1/2}(t) · δ^{1/2}(w⁻¹ t w) · mod_N(t) / mod_{N ∩ w N w⁻¹}(t)`,

where `δ = mod_N` is the modulus character of `B`. It is trivial, because
`δ(t) δ(w⁻¹ t w) = mod_{N ∩ w N w⁻¹}(t)²`, which is an identity of roots.

## Main results

* `TauCeti.SmoothRep.exists_shortExact_normalizedJacquetFunctorGL_normalizedParabolicIndGL`: the
  exact sequences that build `r_B(i_B W)` from the representations `W^w`.
* `nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_linearEquiv_pi`, in the namespace
  `TauCeti.SmoothRep`: as a module, `r_B(i_B W)` is the sum of `n!` copies of `W`, if `W` is
  projective.
* `TauCeti.SmoothRep.finrank_normalizedJacquetFunctorGL_normalizedParabolicIndGL`: the rank of
  `r_B(i_B W)` is `n!` times the rank of `W`, if `W` is free.
* `nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_iso_biproduct_of_isUnit_sub`,
  `nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_iso_biproduct_of_ne`, in the
  namespace `TauCeti.SmoothRep`: for a regular character `χ`, the Jacquet module `r_B(i_B χ)` is
  the direct sum of the characters `χ^w`.

For `GL₂`, the file `TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GL2` describes the maps
of the exact sequence `0 → W^w → r_B(i_B W) → W → 0` explicitly.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §6.3 and Proposition 6.4.1.
* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), §2.12 and §5.
-/

public section

open CategoryTheory Abelian Limits Matrix Representation ValuativeRel Function
open TauCeti.ContinuousMonoidHom (subgroupInclusion)
open TauCeti.HaarMeasureWithValues

namespace TauCeti.SmoothRep

/-- Replacing the quotient of a short exact sequence by an isomorphic object. -/
private theorem shortExact_comp_iso_hom {C : Type*} [Category* C] [HasZeroMorphisms C]
    {S : ShortComplex C} (hS : S.ShortExact) {Z : C} (e : S.X₃ ≅ Z) :
    (ShortComplex.mk S.f (S.g ≫ e.hom)
      (by rw [← Category.assoc, S.zero, zero_comp])).ShortExact :=
  ShortComplex.shortExact_of_iso (S₁ := S) (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
    ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _)) hS

universe u v w

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

-- The upper triangular, the upper unitriangular and the diagonal matrices in `GLₙ(F)`.
local notation "𝓑" => blockTriangularGroup F (id : Fin n → Fin n)
local notation "𝓤" => unitriangularSubgroup (id : Fin n → Fin n) F
local notation "𝓣" => leviSubgroup (id : Fin n → Fin n) F

/-! ### The stabilizers of the Bruhat cells -/

/-- The stabilizer `B ∩ w B w⁻¹` in `B` of the coset `w B`. -/
private abbrev cellSubgroup (w : Equiv.Perm (Fin n)) : Subgroup 𝓑 :=
  (mackeySubgroup (permutationGL w) 𝓑 𝓑).subgroupOf 𝓑

/-- The inclusion of the diagonal matrices in the upper triangular matrices. -/
private abbrev incl : 𝓣 →ₜ* 𝓑 := subgroupInclusion leviSubgroup_le_blockTriangularGroup

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A matrix `x` in `B` is in `B ∩ w B w⁻¹` if its entries at the pairs `(i, j)` with
`w⁻¹ j < w⁻¹ i` are zero. -/
private theorem mem_cellSubgroup_iff {w : Equiv.Perm (Fin n)} {x : 𝓑} :
    x ∈ cellSubgroup w ↔ ∀ i j, w.symm j < w.symm i → (x : GL (Fin n) F) i j = 0 := by
  have hB : 𝓑 = upperTriangularGroup (Fin n) F :=
    blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id
  have h : (permutationGL w)⁻¹ * (x : GL (Fin n) F) * permutationGL w ∈ 𝓑 ↔
      _ ∈ upperTriangularGroup (Fin n) F := Subgroup.ext_iff.1 hB _
  rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, h,
    UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff]
  exact ⟨fun hx i j hij ↦ by simpa using hx.2 hij,
    fun hx ↦ ⟨x.property, fun i j hij ↦ hx _ _ (by simpa using hij)⟩⟩

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The diagonal matrices are in `B ∩ w B w⁻¹`. -/
private theorem incl_mem (w : Equiv.Perm (Fin n)) (t : 𝓣) : incl t ∈ cellSubgroup w := by
  refine mem_cellSubgroup_iff.2 fun i j hij ↦ ?_
  exact (mem_leviSubgroup _).1 t.property i j fun h ↦ hij.ne' (congrArg w.symm h)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The unipotent part of `B ∩ w B w⁻¹` is `N ∩ w N w⁻¹`. -/
private theorem mem_cellSubgroup_inf_iff {w : Equiv.Perm (Fin n)} (x : 𝓑) :
    x ∈ cellSubgroup w ⊓ (𝓤).subgroupOf 𝓑 ↔
      (x : GL (Fin n) F) ∈ 𝓤 ⊓ unitriangularSubgroup w.symm F := by
  rw [Subgroup.mem_inf, Subgroup.mem_inf, and_comm, Subgroup.mem_subgroupOf]
  refine and_congr_right fun hx ↦ ?_
  rw [mem_cellSubgroup_iff, mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le]
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at hx
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · obtain hij | hij := hij.lt_or_eq
    · rw [h i j hij, one_apply_ne fun e ↦ hij.ne' (congrArg w.symm e)]
    · obtain rfl := w.symm.injective hij
      exact hx _ _ le_rfl
  · rw [h i j hij.le, one_apply_ne fun e ↦ hij.ne' (congrArg w.symm e)]

/-- The stabilizers are closed. -/
private theorem isClosed_cellSubgroup (w : Equiv.Perm (Fin n)) :
    IsClosed (cellSubgroup (F := F) w : Set 𝓑) := by
  have h : (cellSubgroup (F := F) w : Set 𝓑) =
      ⋂ (i) (j) (_ : w.symm j < w.symm i), {x : 𝓑 | (x : GL (Fin n) F) i j = 0} :=
    Set.ext fun x ↦ by simp only [SetLike.mem_coe, mem_cellSubgroup_iff, Set.mem_iInter]; rfl
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((Units.continuous_val.comp continuous_subtypeVal).matrix_elem i j)
      continuous_const

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If `x ∈ B ∩ w B w⁻¹` is unipotent, then so is `w⁻¹ x w`. -/
private theorem mackeyToH_mem {w : Equiv.Perm (Fin n)} (x : cellSubgroup (F := F) w)
    (hx : (x : GL (Fin n) F) ∈ 𝓤) :
    (mackeyToH (permutationGL w) 𝓑 𝓑 x : GL (Fin n) F) ∈ 𝓤 := by
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at hx ⊢
  intro i j hij
  rw [coe_mackeyToH_apply, coe_permutationGL_inv_mul_mul_permutationGL_apply]
  obtain hij | rfl := (show j ≤ i from hij).lt_or_eq
  · rw [mem_cellSubgroup_iff.1 x.property _ _ (by simpa using hij), one_apply_ne hij.ne']
  · rw [hx _ _ le_rfl, one_apply_eq, one_apply_eq]

/-- On the diagonal matrices, `x ↦ w⁻¹ x w` is `TauCeti.weylConj F w`. -/
private theorem mackeyToH_incl (w : Equiv.Perm (Fin n)) (t : 𝓣) :
    mackeyToH (permutationGL w) 𝓑 𝓑 ⟨incl t, incl_mem w t⟩ = incl (weylConj F w t) := by
  refine Subtype.ext ?_
  rw [coe_mackeyToH_apply]
  exact (coe_weylConj_apply w t).symm

/-! ### The modulus characters -/

section Modulus

variable {A : Type u} [CommRing A] {r : Aˣ} (hr : (r : A) ^ 2 = Nat.card 𝓀[F])

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An element of `T` is a diagonal matrix. -/
private theorem diagonal_eq (t : 𝓣) :
    ∃ d : Fin n → Fˣ, (t : GL (Fin n) F) = GeneralLinearGroup.diagonal d :=
  (mem_diagonalTorus_iff_exists_diagGL.1
    ((leviSubgroup_eq_diagonalTorus_of_injective injective_id F).le t.property)).imp
      fun _ h ↦ h.symm

/-- The modulus character of `B` at a diagonal matrix. -/
private theorem blockModulusChar_incl (r : Aˣ) (t : 𝓣) {d : Fin n → Fˣ}
    (hd : (t : GL (Fin n) F) = GeneralLinearGroup.diagonal d) :
    blockModulusChar F (id : Fin n → Fin n) r (incl t) =
      r ^ (-(normalizedValuation F (borelModulusChar (MonoidHom.id Fˣ) d)).toAdd) := by
  have ht : (t : GL (Fin n) F) ∈ upperTriangularGroup (Fin n) F :=
    hd ▸ diagGL_mem_upperTriangularGroup d
  have h := blockRadicalAdDet_id (⟨t, ht⟩ : upperTriangularGroup (Fin n) F)
  have hdiag : UpperTriangularGroup.diag (⟨t, ht⟩ : upperTriangularGroup (Fin n) F) = d := by
    refine funext fun i ↦ Units.ext ?_
    rw [UpperTriangularGroup.diag_apply_val]
    simp [hd]
  rw [Units.blockModulusChar_apply]
  rw [hdiag] at h
  exact congrArg (fun x ↦ r ^ (-(normalizedValuation F x).toAdd)) h

include hr in
/-- **The comparison of the modulus characters.** If `r² = q`, then
`(mod_N(t) / mod_{N ∩ w N w⁻¹}(t)) · δ^{1/2}(w⁻¹ t w) = δ^{1/2}(t)` for `t ∈ T`. -/
private theorem quotientConjModulus_mul (w : Equiv.Perm (Fin n))
    (hH : IsClosed ((cellSubgroup (F := F) w).subgroupOf ((𝓤).subgroupOf 𝓑) :
      Set ((𝓤).subgroupOf 𝓑)))
    {U₀ : CompactOpenSubgroup ((𝓤).subgroupOf 𝓑)} (h₀ : HasUnitProOrder A U₀.toSubgroup)
    (hPN hPM) (t : 𝓣) :
    quotientConjModulus (P := cellSubgroup w) hPN hPM hH h₀ ⟨incl t, incl_mem w t⟩ *
      blockModulusChar F (id : Fin n → Fin n) r (incl (weylConj F w t)) =
    blockModulusChar F (id : Fin n → Fin n) r (incl t) := by
  obtain ⟨d, hd⟩ := diagonal_eq t
  have hwd : (weylConj F w t : GL (Fin n) F) = GeneralLinearGroup.diagonal (d ∘ w) := by
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    rw [weylConj_apply_apply, hd]
    simp [GeneralLinearGroup.diagonal, diagonal_apply]
  have hBc : IsClosed (𝓑 : Set (GL (Fin n) F)) := isClosed_blockTriangularGroup
  have : LocallyCompactSpace 𝓑 := hBc.locallyCompactSpace
  have hUc : IsClosed ((𝓤).subgroupOf 𝓑 : Set 𝓑) :=
    (isClosed_unitriangularSubgroup F id).preimage continuous_subtypeVal
  have : LocallyCompactSpace ((𝓤).subgroupOf 𝓑) := hUc.locallyCompactSpace
  have : LocallyCompactSpace ↥(cellSubgroup w ⊓ (𝓤).subgroupOf 𝓑) :=
    ((isClosed_cellSubgroup w).inter hUc).locallyCompactSpace
  have hu : ((r ^ 2 : Aˣ) : A) = Nat.card 𝓀[F] := by rw [Units.val_pow_eq_pow_val, hr]
  have h₁ := conjModulus_of_mem_iff_unitriangular (c := (id : Fin n → Fin n))
    (U := (𝓤).subgroupOf 𝓑) (fun x ↦ by rw [inf_idem, Subgroup.mem_subgroupOf])
    (inf_le_left.trans (unitriangularSubgroup_le_blockTriangularGroup _)) d
    (n := Subgroup.inclusion hPN ⟨incl t, incl_mem w t⟩) hd
  have h₂ := conjModulus_of_mem_iff_unitriangular (c := w.symm)
    (U := cellSubgroup w ⊓ (𝓤).subgroupOf 𝓑) mem_cellSubgroup_inf_iff
    (inf_le_left.trans (unitriangularSubgroup_le_blockTriangularGroup _)) d
    (n := Subgroup.inclusion hPM ⟨incl t, incl_mem w t⟩) hd
  have hprod : ∏ p : Fin n × Fin n with p.1 < p.2 ∧ id p.1 < id p.2, d p.1 * (d p.2)⁻¹ =
      borelModulusChar (MonoidHom.id Fˣ) d := by simp [borelModulusChar_apply]
  rw [hprod] at h₁
  rw [normalizedAbsoluteValue_coe, Subgroup.conjModulus_apply] at h₁ h₂
  have hS := congrArg (fun x ↦ (normalizedValuation F x).toAdd)
    (borelModulusChar_mul_borelModulusChar_comp_perm w d)
  simp only [map_mul, map_pow, toAdd_mul, toAdd_pow] at hS
  rw [quotientConjModulus_apply, conjModulus_apply, conjModulus_apply,
    autModulus_apply_eq_zpow _ _ hu h₁, autModulus_apply_eq_zpow _ _ hu h₂,
    blockModulusChar_incl r t hd, blockModulusChar_incl r _ hwd]
  rw [← zpow_natCast r 2, ← _root_.zpow_mul, ← _root_.zpow_mul,
    ← _root_.zpow_neg, ← _root_.zpow_add, ← _root_.zpow_add]
  congr 1
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hS ⊢
  linarith

/-! ### The Jacquet module of a Bruhat cell -/

/-- The representation `δ^{1/2} ⊗ W` of `B` from which `i_B W` is induced. -/
private noncomputable abbrev inducingRep (r : Aˣ) (W : SmoothRep.{max v w} A 𝓣) :
    SmoothRep.{max v w} A 𝓑 :=
  (twist _ (Subgroup.isSmoothCharacter_modulusChar
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r)).obj
      ((resFunctor A (continuousLeviProjection id F)).obj W)

/-- The action of `B` on `δ^{1/2} ⊗ W`. -/
private theorem inducingRep_ρ_apply (r : Aˣ) (W : SmoothRep.{max v w} A 𝓣) (b : 𝓑) (v : W.obj) :
    (inducingRep.{u, v, w} r W).obj.ρ b v =
      blockModulusChar F (id : Fin n → Fin n) r b • W.obj.ρ (leviProjection id F b) v := by
  rw [Units.blockModulusChar_def]
  refine (twist_obj_obj_ρ_apply _ _ ((resFunctor A (continuousLeviProjection id F)).obj W)
    b v).trans ?_
  rw [resFunctor_obj_obj_ρ_apply, continuousLeviProjection_apply]
  rfl

/-- The normalized Jacquet functor on the smooth representations of `B`. -/
private noncomputable abbrev jacquetB (r : Aˣ) :
    SmoothRep.{max v w} A 𝓑 ⥤ SmoothRep.{max v w} A 𝓣 :=
  normalizedJacquetFunctor A incl
      (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
      (one_lt_natCard_residueField (K := F) (R := ℕ))
      (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r

/-- The unipotent radical of `B` is the union of an increasing sequence of compact open subgroups of
pro-order invertible in `A`, if `q` is a unit in `A`. -/
private theorem exists_exhaustion (hq : IsUnit (Nat.card 𝓀[F] : A)) :
    ∃ K : ℕ → Subgroup ((𝓤).subgroupOf 𝓑), Monotone K ∧ ⨆ i, K i = ⊤ ∧
      ∀ i, IsOpen (K i : Set ((𝓤).subgroupOf 𝓑)) ∧ CompactSpace (K i) ∧
        HasUnitProOrder A (K i) :=
  exists_monotone_isOpen_compactSpace_hasUnitProOrder_iSup_eq_top_of_upperUnitriangular
    (f := (𝓑).subtype.comp ((𝓤).subgroupOf 𝓑).subtype)
    (isClosed_blockTriangularGroup.isClosedEmbedding_subtypeVal.comp
      ((isClosed_unitriangularSubgroup F id).preimage
        continuous_subtypeVal).isClosedEmbedding_subtypeVal)
    (fun x ↦ by
      have hx := (mem_unitriangularSubgroup _).1 (Subgroup.mem_subgroupOf.1 x.property)
      rw [blockUnitriangular_iff_forall_le] at hx
      rw [UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_def]
      exact ⟨fun i j hij ↦ (hx _ _ (le_of_lt hij)).trans (one_apply_ne (ne_of_gt hij)),
        fun i ↦ (hx _ _ le_rfl).trans (one_apply_eq _)⟩)
    (FiniteField.isUnit_natCast_natCard_iff.1 hq)

/-- Every compact subset of the unipotent radical of `B` is contained in a compact open subgroup of
pro-order invertible in `A`, if `q` is a unit in `A`. -/
private theorem exists_compactOpenSubgroup (hq : IsUnit (Nat.card 𝓀[F] : A))
    (C : Set ((𝓤).subgroupOf 𝓑)) (hC : IsCompact C) :
    ∃ U : CompactOpenSubgroup ((𝓤).subgroupOf 𝓑), HasUnitProOrder A U.toSubgroup ∧ C ⊆ U := by
  obtain ⟨K, hK, htop, h⟩ := exists_exhaustion (F := F) (n := n) hq
  obtain ⟨i, hi⟩ := hC.elim_directed_cover (fun i ↦ (K i : Set _)) (fun i ↦ (h i).1)
    (fun x _ ↦ by
      have hx : x ∈ ⨆ i, K i := htop ▸ Subgroup.mem_top x
      simpa using (Subgroup.mem_iSup_of_directed hK.directed_le).1 hx)
    (Monotone.directed_le fun _ _ hij ↦ SetLike.coe_subset_coe.2 (hK hij))
  exact ⟨⟨⟨K i, (h i).1⟩, isCompact_iff_compactSpace.2 (h i).2.1⟩, (h i).2.2, hi⟩

/-- The normalized Jacquet functor is exact if `q` is a unit in `A`. -/
private theorem preservesHomology_jacquetB (hq : IsUnit (Nat.card 𝓀[F] : A)) (r : Aˣ) :
    (jacquetB.{u, v, w} (F := F) (n := n) r).PreservesHomology := by
  obtain ⟨K, hK, htop, h⟩ := exists_exhaustion (F := F) (n := n) hq
  have (i : ℕ) : CompactSpace ((K i).map ((𝓤).subgroupOf 𝓑).subtype) :=
    isCompact_iff_compactSpace.1 <|
      (isCompact_iff_compactSpace.2 (h i).2.1).image continuous_subtypeVal
  exact preservesHomology_normalizedJacquetFunctor_of_hasUnitProOrder _ _ _ _ _
    (K := fun i ↦ (K i).map ((𝓤).subgroupOf 𝓑).subtype)
    (Monotone.directed_le fun i j hij ↦ Subgroup.map_mono (hK hij))
    (by rw [← Subgroup.map_iSup, htop, ← MonoidHom.range_eq_map, Subgroup.range_subtype])
    fun i ↦ (h i).2.2.of_surjective (((𝓤).subgroupOf 𝓑).subtype.subgroupMap _)
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
      (((𝓤).subgroupOf 𝓑).subtype.subgroupMap_surjective _)

/-- The representation `x ↦ (δ^{1/2} ⊗ W)(w⁻¹ x w)` of `B ∩ w B w⁻¹` is smooth. -/
private theorem isSmooth_cellRep (w : Equiv.Perm (Fin n)) (r : Aˣ) (W : SmoothRep.{max v w} A 𝓣) :
    IsSmooth ((inducingRep.{u, v, w} r W).obj.ρ.mackeyRep 𝓑 (permutationGL w)) :=
  have := (inducingRep.{u, v, w} r W).property
  isSmooth_mackeyRep _ _ _

/-- The representation `x ↦ (δ^{1/2} ⊗ W)(w⁻¹ x w)` of `B ∩ w B w⁻¹`. The graded piece of `i_B W`
for the cell of `w` is its compact induction to `B`. -/
private noncomputable abbrev cellRep (w : Equiv.Perm (Fin n)) (r : Aˣ)
    (W : SmoothRep.{max v w} A 𝓣) : SmoothRep.{max v w} A (cellSubgroup (F := F) w) :=
  have := isSmooth_cellRep.{u, v, w} w r W
  .of ((inducingRep.{u, v, w} r W).obj.ρ.mackeyRep 𝓑 (permutationGL w))

/-- The unipotent elements of the stabilizer act trivially on the representation of a cell. -/
private theorem cellRep_ρ_apply_of_mem (w : Equiv.Perm (Fin n)) (r : Aˣ)
    (W : SmoothRep.{max v w} A 𝓣) {x : cellSubgroup (F := F) w} (hx : (x : GL (Fin n) F) ∈ 𝓤)
    (v : W.obj) : (cellRep.{u, v, w} w r W).obj.ρ x v = v := by
  refine (inducingRep_ρ_apply r W (mackeyToH (permutationGL w) 𝓑 𝓑 x) v).trans ?_
  have hx' := mackeyToH_mem x hx
  rw [Units.blockModulusChar_eq_one_of_mem_unitriangularSubgroup _ hx', one_smul,
    (leviProjection_eq_one_iff _).2 hx', map_one]
  rfl

/-- The action of a diagonal matrix `t` on the representation of the cell of `w`. -/
private theorem cellRep_ρ_apply_incl (w : Equiv.Perm (Fin n)) (r : Aˣ)
    (W : SmoothRep.{max v w} A 𝓣) (t : 𝓣) (v : W.obj) :
    (cellRep.{u, v, w} w r W).obj.ρ ⟨incl t, incl_mem w t⟩ v =
      (Subgroup.modulusChar _ (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r) (incl (weylConj F w t)) •
          W.obj.ρ (weylConj F w t) v := by
  refine (inducingRep_ρ_apply r W (mackeyToH (permutationGL w) 𝓑 𝓑 _) v).trans ?_
  rw [mackeyToH_incl, Units.blockModulusChar_def,
    show leviProjection id F (incl (weylConj F w t)) = weylConj F w t from
      leviProjection_inclusion _]

/-- **The Jacquet module of one Bruhat cell.** The normalized Jacquet module of the compact
induction to `B` of `cellRep w r W` is `W^w`, twisted by a character which is trivial if
`r² = q`. -/
private theorem exists_nonempty_jacquetB_cInd_cellRep_iso (hq : IsUnit (Nat.card 𝓀[F] : A))
    (r : Aˣ) (w : Equiv.Perm (Fin n)) :
    ∃ (ψ : 𝓣 →* Aˣ) (hψ : IsSmoothCharacter ψ), ((r : A) ^ 2 = Nat.card 𝓀[F] → ψ = 1) ∧
      ∀ W : SmoothRep.{max v w} A 𝓣,
        Nonempty ((jacquetB.{u, v, w} r).obj ((cIndFunctor.{u, v, w} A (cellSubgroup w)).obj
          (cellRep.{u, v, w} w r W)) ≅
            (twist ψ hψ).obj ((resFunctor A (weylConj F w)).obj W)) := by
  obtain ⟨U₀, h₀, -⟩ := exists_compactOpenSubgroup (F := F) (n := n) hq ∅ isCompact_empty
  have hH : IsClosed ((cellSubgroup (F := F) w).subgroupOf ((𝓤).subgroupOf 𝓑) :
    Set ((𝓤).subgroupOf 𝓑)) := (isClosed_cellSubgroup w).preimage continuous_subtypeVal
  have hδ := (Subgroup.isSmoothCharacter_modulusChar
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F (id : Fin n → Fin n))
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r).comp
      (incl (F := F) (n := n)).continuous
  have hκ := (isSmoothCharacter_quotientConjModulus (P := cellSubgroup (F := F) w)
    Subgroup.le_normalizer_of_normal
    ((le_inf Subgroup.le_normalizer Subgroup.le_normalizer_of_normal).trans
      Subgroup.inf_normalizer_le_normalizer_inf) hH h₀).comp
      (f := (incl (F := F) (n := n) : 𝓣 →* 𝓑).codRestrict _ (incl_mem w))
      (continuous_induced_rng.2 incl.continuous)
  have hψ := hκ.mul (hδ.comp (weylConj F w).continuous)
  refine ⟨_, hδ.inv.mul hψ, fun hr ↦ MonoidHom.ext fun t ↦ ?_, fun W ↦ ?_⟩
  · have h := quotientConjModulus_mul hr w hH h₀ Subgroup.le_normalizer_of_normal
      ((le_inf Subgroup.le_normalizer Subgroup.le_normalizer_of_normal).trans
        Subgroup.inf_normalizer_le_normalizer_inf) t
    rw [Units.blockModulusChar_def] at h
    exact inv_mul_eq_one.2 h.symm
  · obtain ⟨e⟩ := nonempty_jacquetFunctor_cIndFunctor_obj_iso_of_forall_mem.{u, v, v, w}
      (A := A) (G := 𝓑) (N := (𝓤).subgroupOf 𝓑)
      (φ := continuousLeviProjection id F) (ι := incl) (H := cellSubgroup w)
      (fun g ↦ (continuousLeviProjection_apply _).trans (leviProjection_inclusion g))
      (by rw [toMonoidHom_continuousLeviProjection, ker_leviProjection])
      (exists_compactOpenSubgroup hq) hH h₀ (incl_mem w) (cellRep.{u, v, w} w r W)
      ((twist _ hψ).obj ((resFunctor A (weylConj F w)).obj W)) (LinearEquiv.refl A W.obj)
      (fun x hx ↦ LinearMap.ext (cellRep_ρ_apply_of_mem w r W
        (Subgroup.mem_subgroupOf.1 (Subgroup.mem_subgroupOf.1 hx))))
      (fun t v ↦ by
        refine (twist_obj_obj_ρ_apply _ hψ ((resFunctor A (weylConj F w)).obj W) t v).trans ?_
        rw [resFunctor_obj_obj_ρ_apply]
        refine (mul_smul _ _ _).trans (congrArg (_ • ·) ?_)
        exact (cellRep_ρ_apply_incl w r W t v).symm)
    exact ⟨(twist _ hδ.inv).mapIso e ≪≫
      (twistCompTwistIso hδ.inv hψ).app ((resFunctor A (weylConj F w)).obj W)⟩

/-! ### The filtration of the Jacquet module -/

/-- **The filtration by Bruhat cells of the Jacquet module of `i_B W`**, for an arbitrary unit `r`.
The quotients are the representations `W^w`, twisted by characters which are trivial if
`r² = q`. -/
private theorem exists_shortExact_twist (hq : IsUnit (Nat.card 𝓀[F] : A)) (r : Aˣ) :
    ∃ (e : Fin (Nat.card (Equiv.Perm (Fin n))) ≃ Equiv.Perm (Fin n))
      (ψ : Equiv.Perm (Fin n) → 𝓣 →* Aˣ) (hψ : ∀ w, IsSmoothCharacter (ψ w)),
      ((r : A) ^ 2 = Nat.card 𝓀[F] → ∀ w, ψ w = 1) ∧ ∀ W : SmoothRep.{max v w} A 𝓣,
      ∃ (Y : Fin (Nat.card (Equiv.Perm (Fin n)) + 1) → SmoothRep.{max v w} A 𝓣)
        (f : ∀ i : Fin (Nat.card (Equiv.Perm (Fin n))), Y i.castSucc ⟶ Y i.succ)
        (g : ∀ i : Fin (Nat.card (Equiv.Perm (Fin n))),
          Y i.succ ⟶ (twist _ (hψ (e i))).obj ((resFunctor A (weylConj F (e i))).obj W))
        (h : ∀ i, f i ≫ g i = 0),
        IsZero (Y 0) ∧
          Nonempty (Y (Fin.last _) ≅ (normalizedJacquetFunctorGL.{u, v, 0, max v w} A id r).obj
            ((normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin n → Fin n) r).obj W)) ∧
          ∀ i, (ShortComplex.mk (f i) (g i) (h i)).ShortExact := by
  obtain ⟨e, he, hopen⟩ := exists_equiv_isOpen_mackeyOrbitUnion_permutationGL (F := F) (n := n)
  choose ψ hψ hr I using exists_nonempty_jacquetB_cInd_cellRep_iso.{u, v, w} (n := n) hq r
  have := preservesHomology_jacquetB.{u, v, w} (F := F) (n := n) hq r
  have hB : IsClosed (𝓑 : Set (GL (Fin n) F)) := isClosed_blockTriangularGroup
  have : SigmaCompactSpace 𝓑 := by
    have : SigmaCompactSpace (GL (Fin n) F) := inferInstance
    exact hB.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  refine ⟨e, ψ, hψ, fun h w ↦ hr w h, fun W ↦ ?_⟩
  have := (inducingRep.{u, v, w} r W).property
  let σ := (inducingRep.{u, v, w} r W).obj.ρ
  refine ⟨fun i ↦ (jacquetB.{u, v, w} r).obj (cIndMackeyStep.{u, v, w} σ 𝓑 _ i),
    fun i ↦ (jacquetB.{u, v, w} r).map (cIndMackeyStepι.{u, v, w} σ 𝓑 _ i),
    fun i ↦ (jacquetB.{u, v, w} r).map (cIndMackeyStepπ.{u, v, w} σ hB he.injective hopen i) ≫
      (I (e i) W).some.hom, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
  · rw [← Category.assoc, ← Functor.map_comp, cIndMackeyStepι_comp_π, Functor.map_zero, zero_comp]
  · exact Functor.map_isZero _ (isZero_cIndMackeyStep_zero σ 𝓑 _)
  · exact ⟨(jacquetB.{u, v, w} r).mapIso (cIndMackeyStepIso.{u, v, w} σ he.surjective le_rfl ≪≫
      (resFunctor A _).mapIso (cIndFunctorIsoIndFunctor.app (inducingRep.{u, v, w} r W)))⟩
  · have := (jacquetB.{u, v, w} (F := F) (n := n) r).preservesFiniteLimits_of_preservesHomology
    have := (jacquetB.{u, v, w} (F := F) (n := n) r).preservesFiniteColimits_of_preservesHomology
    exact shortExact_comp_iso_hom ((shortExact_cIndMackeyStep.{u, v, w} σ hB he.injective hopen
      i).map_of_exact (jacquetB.{u, v, w} r)) (I (e i) W).some

/-- **The Jacquet module of a representation induced from the Borel subgroup of `GLₙ`.** Let `r` be
a unit of the coefficient ring with `r² = q`, for the order `q` of the residue field of `F`, and let
`W` be a smooth representation of the diagonal matrices. Then the normalized Jacquet module
`r_B(i_B W)` is built from the `n!` representations `W^w`, for the permutations `w`, by successive
extensions: there are smooth representations `Y₀ = 0, Y₁, …, Y_{n!} = r_B(i_B W)` and exact
sequences `0 → Yᵢ → Yᵢ₊₁ → W^w → 0`, in which each permutation `w` occurs once. Here `W^w` is the
representation `t ↦ W(w⁻¹ t w)`. The order `e` in which the permutations occur does not depend on
`W`. -/
theorem exists_shortExact_normalizedJacquetFunctorGL_normalizedParabolicIndGL
    (hr : (r : A) ^ 2 = Nat.card 𝓀[F]) :
    ∃ e : Fin (Nat.card (Equiv.Perm (Fin n))) ≃ Equiv.Perm (Fin n), ∀ W : SmoothRep.{max v w} A 𝓣,
      ∃ (Y : Fin (Nat.card (Equiv.Perm (Fin n)) + 1) → SmoothRep.{max v w} A 𝓣)
        (f : ∀ i : Fin (Nat.card (Equiv.Perm (Fin n))), Y i.castSucc ⟶ Y i.succ)
        (g : ∀ i : Fin (Nat.card (Equiv.Perm (Fin n))),
          Y i.succ ⟶ (resFunctor A (weylConj F (e i))).obj W) (h : ∀ i, f i ≫ g i = 0),
        IsZero (Y 0) ∧
          Nonempty (Y (Fin.last _) ≅ (normalizedJacquetFunctorGL.{u, v, 0, max v w} A id r).obj
            ((normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin n → Fin n) r).obj W)) ∧
          ∀ i, (ShortComplex.mk (f i) (g i) (h i)).ShortExact := by
  obtain ⟨e, ψ, hψ, h1, H⟩ := exists_shortExact_twist.{u, v, w} (n := n) (hr ▸ r.isUnit.pow 2) r
  refine ⟨e, fun W ↦ ?_⟩
  obtain ⟨Y, f, g, h, h₀, hI, hS⟩ := H W
  let I i := (twistCongr (hχ := hψ (e i)) (hψ := isSmoothCharacter_one) (h1 hr (e i)) ≪≫
    twistOneIso).app ((resFunctor A (weylConj F (e i))).obj W)
  exact ⟨Y, f, fun i ↦ g i ≫ (I i).hom, fun i ↦ by rw [← Category.assoc, h, zero_comp], h₀, hI,
    fun i ↦ shortExact_comp_iso_hom (hS i) (I i)⟩

/-- If `W` is projective as a module, for instance if `A` is a field, then the Jacquet module of
`i_B W` is, as a module, the sum of `n!` copies of the module of `W`. Here `q` is a unit in `A`, and
the unit `r` in the normalization is arbitrary. -/
theorem nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_linearEquiv_pi
    (hq : IsUnit (Nat.card 𝓀[F] : A)) (r : Aˣ) (W : SmoothRep.{max v w} A 𝓣)
    [Module.Projective A W.obj] :
    Nonempty (((normalizedJacquetFunctorGL.{u, v, 0, max v w} A id r).obj
      ((normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin n → Fin n) r).obj W)).obj ≃ₗ[A]
        (Equiv.Perm (Fin n) → W.obj)) := by
  obtain ⟨e, _, hψ, -, H⟩ := exists_shortExact_twist.{u, v, w} (n := n) hq r
  obtain ⟨Y, f, g, h, h₀, ⟨I⟩, hS⟩ := H W
  have key (k : ℕ) (hk : k < Nat.card (Equiv.Perm (Fin n)) + 1) :
      Nonempty ((Y ⟨k, hk⟩).obj ≃ₗ[A] (Fin k → W.obj)) := by
    induction k with
    | zero =>
      have := (Rep.isZero_iff _).1 ((ObjectProperty.ι _).map_isZero h₀)
      exact ⟨@LinearEquiv.ofSubsingleton A _ _ _ _ _ _ _ this _⟩
    | succ k ih =>
      obtain ⟨E⟩ := ih (Nat.lt_of_succ_lt hk)
      let i : Fin (Nat.card (Equiv.Perm (Fin n))) := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have : Module.Projective A
          ((twist _ (hψ (e i))).obj ((resFunctor A (weylConj F (e i))).obj W)).obj :=
        inferInstanceAs (Module.Projective A W.obj)
      obtain ⟨l, hl⟩ := Module.projective_lifting_property (g i).hom.hom.toLinearMap .id
        ((epi_iff_surjective _).1 (hS i).epi_g)
      let D := (((exact_iff_function_exact _).1 (hS i).exact).splitSurjectiveEquiv
        ((mono_iff_injective _).1 (hS i).mono_f) ⟨l, hl⟩).val
      exact ⟨D ≪≫ₗ E.prodCongr (LinearEquiv.refl A W.obj) ≪≫ₗ LinearEquiv.prodComm A _ _ ≪≫ₗ
        Fin.consLinearEquiv A fun _ ↦ W.obj⟩
  obtain ⟨E⟩ := key _ (Nat.lt_succ_self _)
  exact ⟨((ObjectProperty.ι _ ⋙ forget₂ (Rep A 𝓣) (ModuleCat A)).mapIso I.symm).toLinearEquiv ≪≫ₗ
    E ≪≫ₗ LinearEquiv.funCongrLeft A W.obj e.symm⟩

/-- **The rank of the Jacquet module of `i_B W`** is `n!` times the rank of `W`, if `W` is free over
a nontrivial ring in which `q` is a unit. In particular the Jacquet module of a principal series of
`GLₙ` has rank `n!`. -/
theorem finrank_normalizedJacquetFunctorGL_normalizedParabolicIndGL [Nontrivial A]
    (hq : IsUnit (Nat.card 𝓀[F] : A)) (r : Aˣ) (W : SmoothRep.{max v w} A 𝓣)
    [Module.Free A W.obj] :
    Module.finrank A ((normalizedJacquetFunctorGL.{u, v, 0, max v w} A id r).obj
      ((normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin n → Fin n) r).obj W)).obj =
        n.factorial * Module.finrank A W.obj := by
  obtain ⟨e⟩ :=
    nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_linearEquiv_pi.{u, v, w} hq r W
  rw [e.finrank_eq, Module.finrank, rank_fun_eq_lift_mul, Cardinal.toNat_mul, Cardinal.toNat_lift,
    Cardinal.toNat_natCast, Fintype.card_perm, Fintype.card_fin, Module.finrank]

end Modulus

/-! ### Regular characters -/

section Characters

-- An abelian category has finite biproducts, but Mathlib does not make this an instance.
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A : Type max v w} [CommRing A] {r : Aˣ}
  {χ : leviSubgroup (id : Fin n → Fin n) F →* Aˣ}

/-- **The Jacquet module of a regular principal series of `GLₙ`** is the direct sum of the
characters `χ^w : t ↦ χ(w⁻¹ t w)`, for the permutations `w`. Here `χ` is a smooth character of the
diagonal matrices with values in a commutative ring, and regular means that for every `w ≠ 1` there
is a `t` such that `χ^w(t) - χ(t)` is a unit. -/
theorem nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_iso_biproduct_of_isUnit_sub
    (hr : (r : A) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ)
    (h : ∀ w : Equiv.Perm (Fin n), w ≠ 1 → ∃ t, IsUnit ((χ (weylConj F w t) : A) - χ t)) :
    Nonempty ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} A id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} A (id : Fin n → Fin n) r).obj hχ.smoothRep) ≅
      ⨁ fun w : Equiv.Perm (Fin n) ↦ (hχ.comp (weylConj F w).continuous).smoothRep) := by
  let _ := HasExt.standard (SmoothRep.{max v w} A 𝓣)
  have := isMulCommutative_leviSubgroup_of_injective (Function.injective_id (α := Fin n)) F
  obtain ⟨e, he⟩ :=
    exists_shortExact_normalizedJacquetFunctorGL_normalizedParabolicIndGL.{max v w, v, w}
      (n := n) hr
  obtain ⟨Y, f, g, hfg, h₀, ⟨I⟩, hS⟩ := he hχ.smoothRep
  have hext (w w' : Equiv.Perm (Fin n)) (hw : w ≠ w') :
      Subsingleton (Ext (hχ.comp (weylConj F w).continuous).smoothRep
        (hχ.comp (weylConj F w').continuous).smoothRep 1) := by
    obtain ⟨t, ht⟩ := h (w'⁻¹ * w) fun h ↦ hw (inv_mul_eq_one.1 h).symm
    refine IsSmoothCharacter.subsingleton_ext_of_isUnit_sub _ _ (t := weylConj F w'⁻¹ t)
      (Subgroup.mem_center_iff.2 fun s ↦ mul_comm' s _) ?_ 1
    have h₁ : weylConj F w (weylConj F w'⁻¹ t) = weylConj F (w'⁻¹ * w) t :=
      (weylConj_mul_apply _ _ t).symm
    have h₂ : weylConj F w' (weylConj F w'⁻¹ t) = t := by
      rw [← weylConj_mul_apply, inv_mul_cancel, weylConj_one]
    rwa [← h₁, ← congrArg χ h₂] at ht
  obtain ⟨E⟩ := ShortComplex.ShortExact.nonempty_iso_biproduct_of_subsingleton_ext
    (fun i ↦ shortExact_comp_iso_hom (hS i) (hχ.resSmoothRepIso (weylConj F (e i)))) h₀
    fun i j hij ↦ hext _ _ (e.injective.ne hij.ne')
  exact ⟨I.symm ≪≫ E ≪≫ biproduct.whiskerEquiv
    (g := fun w ↦ (hχ.comp (weylConj F w).continuous).smoothRep) e fun _ ↦ Iso.refl _⟩

/-- **The Jacquet module of a regular principal series of `GLₙ` over a field** is the direct sum of
the characters `χ^w : t ↦ χ(w⁻¹ t w)`, for the permutations `w`, if `χ^w ≠ χ` for all `w ≠ 1`. -/
theorem nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_iso_biproduct_of_ne
    {k : Type max v w} [Field k] {r : kˣ} {χ : 𝓣 →* kˣ} (hr : (r : k) ^ 2 = Nat.card 𝓀[F])
    (hχ : IsSmoothCharacter χ)
    (h : ∀ w : Equiv.Perm (Fin n), w ≠ 1 → χ.comp (weylConj F w : 𝓣 →* 𝓣) ≠ χ) :
    Nonempty ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} k id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} k (id : Fin n → Fin n) r).obj hχ.smoothRep) ≅
      ⨁ fun w : Equiv.Perm (Fin n) ↦ (hχ.comp (weylConj F w).continuous).smoothRep) :=
  nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_iso_biproduct_of_isUnit_sub.{v, w}
    hr hχ fun w hw ↦ (DFunLike.ne_iff.1 (h w hw)).imp fun _ ht ↦
      (sub_ne_zero.2 (Units.val_injective.ne ht)).isUnit

end Characters

end TauCeti.SmoothRep
