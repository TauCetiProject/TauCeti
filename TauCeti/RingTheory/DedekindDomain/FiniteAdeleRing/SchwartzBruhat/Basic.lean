/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Complex
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.CosetDecomposition
public import TauCeti.Topology.LocallyConstant.CompactSupport
import Mathlib.Data.Set.Pointwise.Support
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.Topology.Algebra.Group.Neighborhood

/-!
# Schwartz–Bruhat functions above a set of finite places

For any set `S` of finite places, `projectPlaces S` keeps the coordinates at `S` and sets all
others to zero. A function on a finite power of the finite adeles is Schwartz–Bruhat above `S`
if it is locally constant, depends only on this projection, and has compact projected support.
Its support in the whole adele space need not be compact. When the local integer rings are
compact, the indicator of the integral box above `S` is such a function, including when `S` is
infinite or empty, and so is the indicator of every scaled box `t B_S`
(`isSchwartzBruhatAbove_integralBox`, `isSchwartzBruhatAbove_scaledIntegralBox`).

`IsSchwartzBruhatAbove.exists_eq_sum_cosetIndicator` expresses such a function as a finite sum
of indicators of cosets of any open subgroup on whose cosets it is constant and which contains
the kernel of the projection. The coefficients are values at distinct representatives in its
support. Taking the subgroup to be a scaled integral box gives the box-coset expansion.
Translates, and products with locally constant functions depending only on the projection, are
again Schwartz–Bruhat above `S` (`IsSchwartzBruhatAbove.comp_add`,
`IsSchwartzBruhatAbove.mul_left`), and the product of Schwartz–Bruhat functions above `S` and
above `T` is Schwartz–Bruhat above `S ∪ T` (`IsSchwartzBruhatAbove.mul`). If `φ : ℂ → ℂ`
fixes zero, then `φ ∘ Ψ` is Schwartz–Bruhat above `S` whenever `Ψ` is
(`IsSchwartzBruhatAbove.comp_left`).

Consequently such a function lies in every subspace that contains the indicators of the cosets
`z + t B_S`, `t` an integral finite idele, that are small after projection onto `S`
(`IsSchwartzBruhatAbove.mem_of_indicator_scaledIntegralBox_sub_mem`): local constancy and
compactness
of the projected support make one integral `t` work for the whole support, by the Lebesgue number
lemma (`IsCompact.lebesgue_number_lemma_nhds_zero`). Points of `t B_S` project onto `S` as `t`
times integral vectors (`exists_projectPlaces_eq_smul_of_mem_scaledIntegralBox`); for integral `t`
the scaled box lies in the box (`TauCeti.scaledIntegralBox_le_integralBox`). So for each
prescribed neighbourhood of zero one can choose an integral `t` whose scaled box projects into it.

Cutting off a function whose `S`-projected support is contained in a compact set (in particular, any
Schwartz–Bruhat function above `S`) to the complementary integral box `integralBox Sᶜ` produces a
compactly supported function on the whole adelic vector space whenever the local integer rings
outside `S` are compact (`hasCompactSupport_indicator_integralBox_compl`). The two
complementary boxes `integralBox S` and `integralBox Sᶜ` intersect in the integral lattice
`piIntegralAdeles R K ι` (`coe_integralBox_inter_coe_integralBox_compl`), and `projectPlaces S`
maps into `integralBox Sᶜ` (`projectPlaces_mem_integralBox_compl`). A matrix with entries in the
integral finite adeles maps `integralBox S` into itself (`Matrix.mulVec_mem_integralBox`), in
both directions if it has an integral left inverse
(`Matrix.mulVec_mem_integralBox_iff_of_mul_eq_one`), and
`g ∈ GL_ι(Ô)` preserves it in both directions
(`Matrix.GeneralLinearGroup.map_mulVec_mem_integralBox_iff`,
`Matrix.GeneralLinearGroup.indicator_integralBox_map_mulVec`).

The definitions, expansion and criterion follow `New.IsSchwartzBruhat`, `New.integralBox`,
`New.IsSchwartzBruhat.eq_sum_cosetIndicator` and `New.IsSchwartzBruhat.mem_of_cosets`, while the
complementary-box lemmas (`coe_integralBox_inter_coe_integralBox_compl`,
`projectPlaces_mem_integralBox_compl`, and `hasCompactSupport_indicator_integralBox_compl`) follow
`New.integralBox_compl_inter`, in [ShortProof], grh-lean (https://github.com/lsernau/grh-lean),
commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
`grh/src/Lib/Weil/MixedModel/SchwartzBruhat.lean` (Apache 2.0). No source code is copied.
-/

public section
noncomputable section

open Function Set Topology

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*}

section Box

variable [Finite ι]

/-- The open additive subgroup of vectors integral at every place in `S`. -/
def integralBox (S : Set (HeightOneSpectrum R)) : OpenAddSubgroup (ι → FiniteAdeleRing R K) where
  carrier := {x | ∀ i, projectPlaces S x i ∈ integralAdeles R K}
  zero_mem' := by simp
  add_mem' hx hy := by
    intro i
    rw [projectPlaces_add, Pi.add_apply]
    exact (integralAdeles R K).add_mem (hx i) (hy i)
  neg_mem' hx i := by
    rw [neg_eq_zero_sub, projectPlaces_sub, projectPlaces_zero, zero_sub, Pi.neg_apply]
    exact (integralAdeles R K).neg_mem (hx i)
  isOpen' := by
    simpa only [ofPred_forall, preimage, Function.comp_apply, SetLike.mem_coe] using
      isOpen_iInter_of_finite fun i ↦
        (isOpen_integralAdeles (R := R) (K := K)).preimage
          ((continuous_apply i).comp (continuous_projectPlaces S))

/-- Membership in the integral box can be read after projection. -/
theorem mem_integralBox_iff (S : Set (HeightOneSpectrum R)) (x : ι → FiniteAdeleRing R K) :
    x ∈ integralBox S ↔ ∀ i, projectPlaces S x i ∈ integralAdeles R K := (Iff.rfl)

/-- Membership in `integralBox S` means every coordinate is integral at every place in `S`. -/
theorem mem_integralBox_iff_forall_mem (S : Set (HeightOneSpectrum R))
    (x : ι → FiniteAdeleRing R K) :
    x ∈ integralBox S ↔ ∀ i, ∀ v ∈ S, x i v ∈ v.adicCompletionIntegers K := by
  classical
  simp only [mem_integralBox_iff, mem_integralAdeles, projectPlaces_apply]
  refine forall_congr' fun i ↦ ⟨fun h v hv ↦ by simpa [hv] using h v, fun h v ↦ ?_⟩
  by_cases hv : v ∈ S
  · simpa [hv] using h v hv
  · simp [hv]

/-- A matrix with entries in the integral finite adeles keeps the vectors integral at `S`. -/
theorem _root_.Matrix.mulVec_mem_integralBox {m : Type*} [Finite m] [Fintype ι]
    {M : Matrix m ι (FiniteAdeleRing R K)} (hM : ∀ i j, M i j ∈ integralAdeles R K)
    {S : Set (HeightOneSpectrum R)} {x : ι → FiniteAdeleRing R K} (hx : x ∈ integralBox S) :
    M.mulVec x ∈ integralBox S := by
  rw [mem_integralBox_iff, projectPlaces_eq_smul] at hx ⊢
  intro i
  rw [← Matrix.mulVec_smul]
  exact Matrix.mulVec_apply_mem hM hx i

/-- A matrix `M` with entries in the integral finite adeles and with an integral left inverse `N`
keeps the vectors integral at `S` in both directions: `M x` is integral at `S` exactly when `x`
is. -/
theorem _root_.Matrix.mulVec_mem_integralBox_iff_of_mul_eq_one {m : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype m] {M : Matrix m ι (FiniteAdeleRing R K)}
    {N : Matrix ι m (FiniteAdeleRing R K)} (hM : ∀ i j, M i j ∈ integralAdeles R K)
    (hN : ∀ i j, N i j ∈ integralAdeles R K) (hNM : N * M = 1) {S : Set (HeightOneSpectrum R)}
    {x : ι → FiniteAdeleRing R K} :
    M.mulVec x ∈ integralBox S ↔ x ∈ integralBox S :=
  ⟨fun h ↦ by simpa [Matrix.mulVec_mulVec, hNM] using Matrix.mulVec_mem_integralBox hN h,
    Matrix.mulVec_mem_integralBox hM⟩

open Matrix in
/-- `g ∈ GL_ι(Ô)` preserves the box `B_S` in both directions. -/
theorem _root_.Matrix.GeneralLinearGroup.map_mulVec_mem_integralBox_iff [Fintype ι]
    [DecidableEq ι] (g : GL ι (integralAdeles R K)) {S : Set (HeightOneSpectrum R)}
    {x : ι → FiniteAdeleRing R K} :
    (g : Matrix ι ι (integralAdeles R K)).map (integralAdeles R K).val.toRingHom *ᵥ x ∈
      integralBox S ↔ x ∈ integralBox S := by
  have hM (M : Matrix ι ι (integralAdeles R K)) (i j : ι) :
      M.map (integralAdeles R K).val.toRingHom i j ∈ integralAdeles R K :=
    (M i j).property
  exact Matrix.mulVec_mem_integralBox_iff_of_mul_eq_one (hM _) (hM _)
    (GeneralLinearGroup.coe_map_inv_mul_map (f := (integralAdeles R K).val.toRingHom) g)

open Matrix in
/-- For `g ∈ GL_ι(Ô)`, the indicator of `B_S` at `g x` is the indicator of `B_S` of `f ∘ g` at
`x`. -/
theorem _root_.Matrix.GeneralLinearGroup.indicator_integralBox_map_mulVec [Fintype ι]
    [DecidableEq ι] {M : Type*} [Zero M] (g : GL ι (integralAdeles R K))
    {S : Set (HeightOneSpectrum R)} (f : (ι → FiniteAdeleRing R K) → M)
    (x : ι → FiniteAdeleRing R K) :
    (integralBox (K := K) (ι := ι) S : Set (ι → FiniteAdeleRing R K)).indicator f
        ((g : Matrix ι ι (integralAdeles R K)).map (integralAdeles R K).val.toRingHom *ᵥ x) =
      (integralBox (K := K) (ι := ι) S : Set _).indicator
        (fun y ↦ f ((g : Matrix ι ι _).map (integralAdeles R K).val.toRingHom *ᵥ y)) x := by
  have hiff := GeneralLinearGroup.map_mulVec_mem_integralBox_iff g (S := S) (x := x)
  by_cases hx : x ∈ integralBox S
  · rw [Set.indicator_of_mem (hiff.2 hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (hiff.not.2 hx), Set.indicator_of_notMem hx]

/-- Membership in a box splits along `e : ι₁ ⊕ ι₂ ≃ ι`. -/
theorem mem_integralBox_iff_comp_inl_and_comp_inr {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {e : ι₁ ⊕ ι₂ ≃ ι} (S : Set (HeightOneSpectrum R)) (x : ι → FiniteAdeleRing R K) :
    x ∈ integralBox S ↔ x ∘ e ∘ Sum.inl ∈ integralBox S ∧ x ∘ e ∘ Sum.inr ∈ integralBox S := by
  simp only [mem_integralBox_iff, projectPlaces_eq_smul, Pi.smul_apply, Function.comp_apply]
  rw [← e.forall_congr_right, Sum.forall]

/-- The indicator of the box `B_S` in `𝔸_f^ι` is the product of the indicators of the boxes
in the parts along `e : ι₁ ⊕ ι₂ ≃ ι`. -/
theorem indicator_integralBox_comp {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂] {e : ι₁ ⊕ ι₂ ≃ ι}
    {M : Type*} [MulZeroOneClass M] (S : Set (HeightOneSpectrum R))
    (x : ι → FiniteAdeleRing R K) :
    (integralBox (K := K) (ι := ι₁) S : Set (ι₁ → FiniteAdeleRing R K)).indicator
        (fun _ ↦ (1 : M)) (x ∘ e ∘ Sum.inl) *
      (integralBox (K := K) (ι := ι₂) S : Set (ι₂ → FiniteAdeleRing R K)).indicator
        (fun _ ↦ 1) (x ∘ e ∘ Sum.inr) =
      (integralBox (K := K) (ι := ι) S : Set (ι → FiniteAdeleRing R K)).indicator
        (fun _ ↦ 1) x := by
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe,
    mem_integralBox_iff_comp_inl_and_comp_inr (e := e) S x]
  split_ifs <;> simp_all

/-- The integral box over the empty set of places is the whole space. -/
@[simp]
theorem coe_integralBox_empty :
    (integralBox (K := K) (ι := ι) (∅ : Set (HeightOneSpectrum R)) :
      Set (ι → FiniteAdeleRing R K)) = Set.univ := by
  ext x
  simp [mem_integralBox_iff_forall_mem]

/-- Every vector lies in the integral box over the empty set of places. -/
@[simp]
theorem mem_integralBox_empty (x : ι → FiniteAdeleRing R K) :
    x ∈ integralBox (∅ : Set (HeightOneSpectrum R)) := by
  simp [mem_integralBox_iff_forall_mem]

/-- The integral box over all finite places is the integral lattice `piIntegralAdeles`. -/
@[simp]
theorem coe_integralBox_univ :
    (integralBox (K := K) (ι := ι) (Set.univ : Set (HeightOneSpectrum R)) :
      Set (ι → FiniteAdeleRing R K)) = (piIntegralAdeles R K ι : Set _) := by
  ext x
  simp [mem_integralBox_iff, mem_piIntegralAdeles, projectPlaces_eq_smul]

/-- Membership in the integral box over all places is membership in `piIntegralAdeles`. -/
@[simp]
theorem mem_integralBox_univ (x : ι → FiniteAdeleRing R K) :
    x ∈ integralBox (Set.univ : Set (HeightOneSpectrum R)) ↔ x ∈ piIntegralAdeles R K ι := by
  simp [mem_integralBox_iff, mem_piIntegralAdeles, projectPlaces_eq_smul]

/-- A vector of integral adeles lies in the box `B_S`. -/
theorem coe_mem_integralBox (S : Set (HeightOneSpectrum R)) (z : ι → integralAdeles R K) :
    (fun i ↦ (z i : FiniteAdeleRing R K)) ∈ integralBox S :=
  (mem_integralBox_iff_forall_mem _ _).2 fun i v _ ↦ mem_integralAdeles.1 (z i).property v

/-- Projecting onto `S` lands in `integralBox T` if and only if the vector lies in
`integralBox (S ∩ T)`. -/
@[simp]
theorem projectPlaces_mem_integralBox_iff_mem_integralBox_inter
    (S T : Set (HeightOneSpectrum R)) (x : ι → FiniteAdeleRing R K) :
    projectPlaces S x ∈ integralBox T ↔ x ∈ integralBox (S ∩ T) := by
  simp only [mem_integralBox_iff, projectPlaces_eq_smul, smul_smul, indicatorOne_mul_indicatorOne,
    Set.inter_comm]

/-- Projecting does not change membership in the integral box. -/
theorem projectPlaces_mem_integralBox (S : Set (HeightOneSpectrum R))
    (x : ι → FiniteAdeleRing R K) : projectPlaces S x ∈ integralBox S ↔ x ∈ integralBox S := by
  simp

/-- Projecting onto `S` lands in the integral box of the complementary places `Sᶜ`. -/
theorem projectPlaces_mem_integralBox_compl (S : Set (HeightOneSpectrum R))
    (x : ι → FiniteAdeleRing R K) : projectPlaces S x ∈ integralBox Sᶜ := by
  simp

/-- The intersection of the integral boxes at `S` and `T` is the integral box at `S ∪ T`. -/
@[simp]
theorem coe_integralBox_inter_coe_integralBox (S T : Set (HeightOneSpectrum R)) :
    (integralBox (K := K) (ι := ι) S : Set _) ∩ (integralBox (K := K) (ι := ι) T : Set _) =
      (integralBox (K := K) (ι := ι) (S ∪ T) : Set (ι → FiniteAdeleRing R K)) := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_integralBox_iff_forall_mem,
    Set.forall_mem_union, forall_and]

/-- The two complementary integral boxes intersect in the integral lattice `piIntegralAdeles`. -/
theorem coe_integralBox_inter_coe_integralBox_compl (S : Set (HeightOneSpectrum R)) :
    (integralBox (K := K) (ι := ι) S : Set _) ∩ integralBox (K := K) (ι := ι) Sᶜ =
      (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) := by
  simp

/-- A vector lies in `integralBox S` if and only if its `S`-projection lies in the integral
lattice `piIntegralAdeles`. -/
theorem mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles (S : Set (HeightOneSpectrum R))
    (x : ι → FiniteAdeleRing R K) :
    x ∈ integralBox S ↔ projectPlaces S x ∈ piIntegralAdeles R K ι := by
  simp [mem_integralBox_iff, mem_piIntegralAdeles]

omit [Finite ι] in
/-- The image of the integral lattice under `projectPlaces T` is compact as soon as the local
integer rings at places in `T` are compact. -/
theorem isCompact_projectPlaces_piIntegralAdeles (T : Set (HeightOneSpectrum R))
    [∀ v : T, CompactSpace (v.val.adicCompletionIntegers K)] :
    IsCompact (projectPlaces T '' (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K))) := by
  classical
  let extPlace : (∀ v : T, v.val.adicCompletionIntegers K) →
      (∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K) :=
    fun a v ↦ if hv : v ∈ T then a ⟨v, hv⟩ else 0
  have hext : Continuous extPlace := continuous_pi fun v ↦ by
    by_cases hv : v ∈ T
    · simpa [extPlace, hv] using continuous_apply (⟨v, hv⟩ : T)
    · simpa [extPlace, hv] using continuous_const
  let φ : (ι → ∀ v : T, v.val.adicCompletionIntegers K) → (ι → FiniteAdeleRing R K) :=
    fun a i ↦ integralEmbedding (R := R) (K := K) (extPlace (a i))
  have hφ : Continuous φ := continuous_pi fun i ↦
    (continuous_integralEmbedding (R := R) (K := K)).comp (hext.comp (continuous_apply i))
  have hrange : Set.range φ =
      projectPlaces T '' (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨φ a, mem_piIntegralAdeles.mpr fun i ↦ ?_, ?_⟩
      · exact (range_integralEmbedding (R := R) (K := K)).subset ⟨extPlace (a i), rfl⟩
      · ext i v
        simp only [projectPlaces_apply, φ, integralEmbedding_apply, extPlace]
        by_cases hv : v ∈ T <;> simp [hv]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i v ↦ ⟨y i v.val, (mem_integralAdeles.mp (mem_piIntegralAdeles.mp hy i)) v.val⟩,
        ?_⟩
      ext i v
      simp only [φ, projectPlaces_apply, integralEmbedding_apply, extPlace]
      by_cases hv : v ∈ T <;> simp [hv]
  rw [← hrange]
  exact isCompact_range hφ

/-- The kernel of the projection is contained in the integral box. -/
theorem mem_integralBox_of_projectPlaces_eq_zero {S : Set (HeightOneSpectrum R)}
    {x : ι → FiniteAdeleRing R K} (hx : projectPlaces S x = 0) : x ∈ integralBox S := by
  simp [mem_integralBox_iff, hx]

/-- Removing the projection onto `S` leaves a vector in the integral box of `S`. -/
theorem sub_projectPlaces_mem_integralBox (S : Set (HeightOneSpectrum R))
    (x : ι → FiniteAdeleRing R K) : x - projectPlaces S x ∈ integralBox S :=
  mem_integralBox_of_projectPlaces_eq_zero (by
    rw [projectPlaces_sub, projectPlaces_projectPlaces, sub_self])

/-- The box scaled by a finite idele `t`, namely the vectors `x` with `t⁻¹ x` integral
at every place in `S`. -/
def scaledIntegralBox (S : Set (HeightOneSpectrum R)) (t : (FiniteAdeleRing R K)ˣ) :
    OpenAddSubgroup (ι → FiniteAdeleRing R K) :=
  (integralBox S).comap (DistribMulAction.toAddMonoidEnd _ _ t⁻¹) (continuous_const_smul _)

/-- Membership in the scaled box is integrality after multiplication by `t⁻¹`. -/
@[simp]
theorem mem_scaledIntegralBox (S : Set (HeightOneSpectrum R)) (t : (FiniteAdeleRing R K)ˣ)
    (x : ι → FiniteAdeleRing R K) : x ∈ scaledIntegralBox S t ↔ t⁻¹ • x ∈ integralBox S :=
  (Iff.rfl)

/-- Scaling the box by one recovers the integral box. -/
@[simp]
theorem scaledIntegralBox_one (S : Set (HeightOneSpectrum R)) :
    scaledIntegralBox (K := K) (ι := ι) S 1 = integralBox S := by
  ext x
  simp

/-- Membership in the scaled box `t B_S`, place by place: `t_v⁻¹ x_i(v)` is integral at every
place `v` of `S` and every index `i`. -/
theorem mem_scaledIntegralBox_iff_forall {S : Set (HeightOneSpectrum R)}
    {t : (FiniteAdeleRing R K)ˣ} {x : ι → FiniteAdeleRing R K} :
    x ∈ scaledIntegralBox S t ↔
      ∀ v ∈ S, ∀ i, ((t⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) v * x i v ∈
        v.adicCompletionIntegers K := by
  rw [mem_scaledIntegralBox, mem_integralBox_iff_forall_mem]
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_apply]
  exact ⟨fun h v hv i ↦ h i v hv, fun h i v hv ↦ h v hv i⟩

/-- Two vectors with the same components at the places of `S` differ by a vector of every scaled
box `t B_S`. -/
theorem sub_mem_scaledIntegralBox_of_forall_eq {S : Set (HeightOneSpectrum R)}
    (t : (FiniteAdeleRing R K)ˣ) {x y : ι → FiniteAdeleRing R K}
    (h : ∀ v ∈ S, ∀ i, x i v = y i v) : x - y ∈ scaledIntegralBox S t :=
  mem_scaledIntegralBox_iff_forall.2 fun v hv i ↦ by simp [sub_apply, h v hv i]

/-- A point of the scaled box `t B_S` projects onto `S` as `t` times an integral vector. -/
theorem exists_projectPlaces_eq_smul_of_mem_scaledIntegralBox {S : Set (HeightOneSpectrum R)}
    {t : (FiniteAdeleRing R K)ˣ} {x : ι → FiniteAdeleRing R K} (hx : x ∈ scaledIntegralBox S t) :
    ∃ v : ι → FiniteAdeleRing R K, (∀ i, v i ∈ integralAdeles R K) ∧
      projectPlaces S x = (t : FiniteAdeleRing R K) • v := by
  rw [mem_scaledIntegralBox] at hx
  exact ⟨projectPlaces S (t⁻¹ • x), (mem_integralBox_iff _ _).1 hx, by
    rw [projectPlaces_smul, ← Units.smul_def, smul_inv_smul]⟩

/-- A finite idele `t` that is integral at the places of `S` scales the box into itself:
`t B_S ≤ B_S`. -/
theorem _root_.TauCeti.scaledIntegralBox_le_integralBox {S : Set (HeightOneSpectrum R)}
    {t : (FiniteAdeleRing R K)ˣ}
    (ht : ∀ v ∈ S, (t : FiniteAdeleRing R K) v ∈ v.adicCompletionIntegers K) :
    scaledIntegralBox (K := K) (ι := ι) S t ≤ integralBox S := by
  intro x hx
  obtain ⟨u, hu, hpr⟩ := exists_projectPlaces_eq_smul_of_mem_scaledIntegralBox hx
  refine (mem_integralBox_iff S x).mpr fun i ↦ mem_integralAdeles.mpr fun w ↦ ?_
  by_cases hw : w ∈ S
  · rw [hpr, Pi.smul_apply, smul_eq_mul, mul_apply]
    exact mul_mem (ht w hw) (mem_integralAdeles.mp (hu i) w)
  · simp [hw]

open Topology in
/-- For every neighbourhood `V` of `0` there is an integral finite idele `t` such that the scaled
box `t B_S` projects into `V`: it suffices that `t Ôⁱ ⊆ V`. -/
theorem exists_mapsTo_projectPlaces_scaledIntegralBox (S : Set (HeightOneSpectrum R))
    {V : Set (ι → FiniteAdeleRing R K)} (hV : V ∈ 𝓝 0) :
    ∃ t : (FiniteAdeleRing R K)ˣ, (t : FiniteAdeleRing R K) ∈ integralAdeles R K ∧
      Set.MapsTo (projectPlaces S) (scaledIntegralBox (K := K) (ι := ι) S t : Set _) V := by
  -- A box of neighbourhoods of `0` inside `V`, and `r ≠ 0` with `r Ô` in each of them.
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I, T, hT, hIT⟩ := hV
  obtain ⟨r, hr, hrT⟩ := exists_ne_zero_forall_algebraMap_mul_mem (Filter.iInter_mem.2 hT)
  let t : (FiniteAdeleRing R K)ˣ :=
    (Units.mk0 (algebraMap R K r) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hr)).map
      (algebraMap K (FiniteAdeleRing R K)).toMonoidHom
  have ht : (t : FiniteAdeleRing R K) = algebraMap R (FiniteAdeleRing R K) r := by
    simp only [t, Units.coe_map, Units.val_mk0]
    exact (IsScalarTower.algebraMap_apply R K _ r).symm
  refine ⟨t, ht ▸ Subalgebra.algebraMap_mem _ r, fun u hu ↦ hIT fun i _ ↦ ?_⟩
  obtain ⟨v, hv, hpr⟩ := exists_projectPlaces_eq_smul_of_mem_scaledIntegralBox hu
  rw [hpr, Pi.smul_apply, smul_eq_mul, ht]
  exact Set.mem_iInter.1 (hrT _ (hv i)) i

end Box

/-- A locally constant function depending only on `S`, with compact support after projection
onto `S`. This does not require compact support in the ambient finite adelic space. -/
structure IsSchwartzBruhatAbove (S : Set (HeightOneSpectrum R))
    (f : (ι → FiniteAdeleRing R K) → ℂ) : Prop where
  isLocallyConstant : IsLocallyConstant f
  project_eq : ∀ x, f (projectPlaces S x) = f x
  isCompact_image_support : IsCompact (projectPlaces S '' support f)

variable {S : Set (HeightOneSpectrum R)} {f g : (ι → FiniteAdeleRing R K) → ℂ}

/-- The projected support is the intersection of the support with the fixed points of the
projection, for any function that depends only on the selected places. -/
theorem image_support_projectPlaces_eq {f : (ι → FiniteAdeleRing R K) → ℂ}
    (hp : ∀ x, f (projectPlaces S x) = f x) :
    projectPlaces S '' support f = support f ∩ {x | projectPlaces S x = x} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa only [mem_support, hp] using hy, projectPlaces_projectPlaces S y⟩
  · rintro ⟨hx, heq⟩
    exact ⟨x, hx, heq⟩

/-- Local constancy makes the projected support closed when the function depends only on `S`.
In particular, containment in a compact set suffices for compact projected support. -/
theorem isClosed_image_support_projectPlaces {f : (ι → FiniteAdeleRing R K) → ℂ}
    (hl : IsLocallyConstant f) (hp : ∀ x, f (projectPlaces S x) = f x) :
    IsClosed (projectPlaces S '' support f) := by
  rw [image_support_projectPlaces_eq hp]
  exact (⟨f, hl⟩ : LocallyConstant _ ℂ).isClopen_support.isClosed.inter
    (isClosed_eq (continuous_projectPlaces S) continuous_id)

/-- Schwartz–Bruhat above `S` means local constancy, dependence on the projection, and
containment of the projected support in a compact set. -/
theorem isSchwartzBruhatAbove_iff : IsSchwartzBruhatAbove S f ↔
    IsLocallyConstant f ∧ (∀ x, f (projectPlaces S x) = f x) ∧
      ∃ C, IsCompact C ∧ projectPlaces S '' support f ⊆ C := by
  constructor
  · intro hf
    exact ⟨hf.isLocallyConstant, hf.project_eq,
      _, hf.isCompact_image_support, Subset.rfl⟩
  · rintro ⟨hl, hp, C, hc, hC⟩
    exact ⟨hl, hp, hc.of_isClosed_subset (isClosed_image_support_projectPlaces hl hp) hC⟩

namespace IsSchwartzBruhatAbove

/-- The zero function is Schwartz–Bruhat above every set of places. -/
@[simp]
theorem zero : IsSchwartzBruhatAbove (K := K) (ι := ι) S 0 :=
  ⟨IsLocallyConstant.const _, fun _ ↦ rfl, by simp⟩

/-- Addition preserves Schwartz–Bruhat functions above `S`. -/
theorem add (hf : IsSchwartzBruhatAbove S f) (hg : IsSchwartzBruhatAbove S g) :
    IsSchwartzBruhatAbove S (f + g) := by
  have hp : ∀ x, (f + g) (projectPlaces S x) = (f + g) x := by
    intro x
    simp only [Pi.add_apply, hf.project_eq, hg.project_eq]
  have hl := hf.isLocallyConstant.add hg.isLocallyConstant
  have hs := isClosed_image_support_projectPlaces hl hp
  refine ⟨hl, hp, (hf.isCompact_image_support.union hg.isCompact_image_support).of_isClosed_subset
    hs ?_⟩
  exact (image_mono (support_add f g)).trans (by rw [image_union])

/-- Composing a Schwartz–Bruhat function above `S` with a map `φ : ℂ → ℂ` that fixes zero gives a
Schwartz–Bruhat function above `S`. -/
theorem comp_left (hf : IsSchwartzBruhatAbove S f) {φ : ℂ → ℂ} (hφ : φ 0 = 0) :
    IsSchwartzBruhatAbove S (φ ∘ f) :=
  isSchwartzBruhatAbove_iff.2 ⟨hf.isLocallyConstant.comp φ,
    fun x ↦ by simp only [comp_apply, hf.project_eq], _, hf.isCompact_image_support,
    image_mono (support_comp_subset hφ f)⟩

/-- Scalar multiplication preserves Schwartz–Bruhat functions above `S`. -/
theorem smul (hf : IsSchwartzBruhatAbove S f) (c : ℂ) : IsSchwartzBruhatAbove S (c • f) :=
  hf.comp_left (φ := (c • ·)) (smul_zero c)

/-- A translate of a Schwartz–Bruhat function above `S` is Schwartz–Bruhat above `S`. -/
theorem comp_add (hf : IsSchwartzBruhatAbove S f) (y : ι → FiniteAdeleRing R K) :
    IsSchwartzBruhatAbove S fun x ↦ f (x + y) := by
  refine isSchwartzBruhatAbove_iff.2 ⟨hf.isLocallyConstant.comp_continuous
    (continuous_id.add continuous_const), fun x ↦ ?_, (· - projectPlaces S y) '' (projectPlaces S ''
    support f), hf.isCompact_image_support.image (continuous_sub_right _), ?_⟩
  · rw [← hf.project_eq (projectPlaces S x + y), ← hf.project_eq (x + y)]
    simp only [projectPlaces_add, projectPlaces_projectPlaces]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨projectPlaces S (x + y), ⟨x + y, hx, rfl⟩, by simp⟩

/-- The product of a Schwartz–Bruhat function above `S` with a locally constant function that
depends only on the projection onto `S` is Schwartz–Bruhat above `S`. -/
theorem mul_left (hf : IsSchwartzBruhatAbove S f) {φ : (ι → FiniteAdeleRing R K) → ℂ}
    (hφ : IsLocallyConstant φ) (hφS : ∀ x, φ (projectPlaces S x) = φ x) :
    IsSchwartzBruhatAbove S fun x ↦ φ x * f x :=
  isSchwartzBruhatAbove_iff.2 ⟨hφ.mul hf.isLocallyConstant,
    fun x ↦ by simp only [hφS, hf.project_eq], _, hf.isCompact_image_support,
    image_mono fun _ hx ↦ right_ne_zero_of_mul hx⟩

/-- A Schwartz–Bruhat function above `S` is unchanged by projecting onto any set of places
containing `S`. -/
theorem project_eq_of_subset {U : Set (HeightOneSpectrum R)} (hf : IsSchwartzBruhatAbove S f)
    (h : S ⊆ U) (x : ι → FiniteAdeleRing R K) : f (projectPlaces U x) = f x := by
  rw [← hf.project_eq (projectPlaces U x), projectPlaces_projectPlaces_eq_inter, inter_eq_left.2 h,
    hf.project_eq]

/-- The product of a Schwartz–Bruhat function above `S` and a Schwartz–Bruhat function above `T`
is Schwartz–Bruhat above `S ∪ T`. -/
theorem mul {T : Set (HeightOneSpectrum R)} (hf : IsSchwartzBruhatAbove S f)
    (hg : IsSchwartzBruhatAbove T g) : IsSchwartzBruhatAbove (S ∪ T) (f * g) := by
  classical
  -- The projection onto `S ∪ T` is determined by the projections onto `S` and onto `T`.
  have hST (x : ι → FiniteAdeleRing R K) : projectPlaces (S ∪ T) x =
      projectPlaces S x + projectPlaces (T \ S) (projectPlaces T x) := by
    ext i v
    by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;> simp [hS, hT]
  refine isSchwartzBruhatAbove_iff.2 ⟨hf.isLocallyConstant.mul hg.isLocallyConstant, fun x ↦ ?_,
    (fun p : (ι → FiniteAdeleRing R K) × (ι → FiniteAdeleRing R K) ↦
      p.1 + projectPlaces (T \ S) p.2) '' ((projectPlaces S '' support f) ×ˢ
        (projectPlaces T '' support g)),
    (hf.isCompact_image_support.prod hg.isCompact_image_support).image (by fun_prop), ?_⟩
  · simp only [Pi.mul_apply, hf.project_eq_of_subset subset_union_left,
      hg.project_eq_of_subset subset_union_right]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(projectPlaces S x, projectPlaces T x),
      ⟨⟨x, left_ne_zero_of_mul hx, rfl⟩, ⟨x, right_ne_zero_of_mul hx, rfl⟩⟩, (hST x).symm⟩

open Classical in
/-- A Schwartz–Bruhat function above `S` has a finite expansion in cosets of any open additive
subgroup containing the kernel of the projection and fixing the function on its support.
Representatives lie in its support, are distinct modulo the subgroup, and the coefficients
are the values of the function at those representatives. -/
theorem exists_eq_sum_cosetIndicator (hf : IsSchwartzBruhatAbove S f)
    (H : OpenAddSubgroup (ι → FiniteAdeleRing R K))
    (hH : ∀ x, projectPlaces S x = 0 → x ∈ H)
    (hinv : ∀ x ∈ support f, ∀ u ∈ H, f (x + u) = f x) :
    ∃ s : Finset (ι → FiniteAdeleRing R K), (∀ y ∈ s, f y ≠ 0) ∧
      (∀ y ∈ s, ∀ z ∈ s, y - z ∈ H → y = z) ∧
      ∀ x, f x = ∑ y ∈ s, if x - y ∈ H then f y else 0 := by
  apply H.exists_eq_sum_indicator_sub_mem hinv ⟨projectPlaces S, continuous_projectPlaces S⟩
    _ hf.isCompact_image_support
  intro x
  apply hH
  simp

open Classical in
/-- The box-coset expansion: a Schwartz–Bruhat function above `S` constant on cosets of
`t B_S` is a finite sum of indicators of those cosets, with coefficients its values. -/
theorem exists_eq_sum_scaledIntegralBox [Finite ι] (hf : IsSchwartzBruhatAbove S f)
    (t : (FiniteAdeleRing R K)ˣ)
    (hinv : ∀ x ∈ support f, ∀ u ∈ scaledIntegralBox S t, f (x + u) = f x) :
    ∃ s : Finset (ι → FiniteAdeleRing R K), (∀ y ∈ s, f y ≠ 0) ∧
      (∀ y ∈ s, ∀ z ∈ s, y - z ∈ scaledIntegralBox S t → y = z) ∧
      ∀ x, f x = ∑ y ∈ s, if x - y ∈ scaledIntegralBox S t then f y else 0 := by
  apply hf.exists_eq_sum_cosetIndicator (scaledIntegralBox S t) _ hinv
  intro x hx
  rw [mem_scaledIntegralBox]
  apply mem_integralBox_of_projectPlaces_eq_zero
  simp [hx]

/-- **A criterion for membership in a subspace.** Let `f` be Schwartz–Bruhat above `S` and `P` a
subspace of functions. Suppose each `y` in the projected support of `f` has a neighbourhood `U`
such that `P` contains the indicator of every coset `z + t B_S`, for `t` an integral finite idele,
whose points
`x` all have their projection onto `S` in `U`. Then `f ∈ P`. -/
theorem mem_of_indicator_scaledIntegralBox_sub_mem [Finite ι] (hf : IsSchwartzBruhatAbove S f)
    (P : Submodule ℂ ((ι → FiniteAdeleRing R K) → ℂ))
    (hP : ∀ y ∈ projectPlaces S '' support f, ∃ U ∈ 𝓝 y, ∀ (t : (FiniteAdeleRing R K)ˣ)
      (z : ι → FiniteAdeleRing R K), (t : FiniteAdeleRing R K) ∈ integralAdeles R K →
      (∀ x, x - z ∈ scaledIntegralBox S t → projectPlaces S x ∈ U) →
      (fun x ↦ (scaledIntegralBox (K := K) (ι := ι) S t : Set (ι → FiniteAdeleRing R K)).indicator
        (fun _ ↦ (1 : ℂ)) (x - z)) ∈ P) :
    f ∈ P := by
  classical
  choose! U hU hUP using hP
  -- One neighbourhood `V` of `0` such that, around each point of the projected support, `f` is
  -- constant on the `V`-translate and the translate lies in one of the sets `U y`.
  obtain ⟨V, hV, hVC⟩ := hf.isCompact_image_support.lebesgue_number_lemma_nhds_zero
    (U := fun y ↦ U y ∩ {x | f x = f y})
    fun y hy ↦ Filter.inter_mem (hU y hy) (hf.isLocallyConstant.eventually_eq y)
  have hV0 : (0 : ι → FiniteAdeleRing R K) ∈ V := mem_of_mem_nhds hV
  obtain ⟨t, htint, hsmall⟩ := exists_mapsTo_projectPlaces_scaledIntegralBox S hV
  -- So `f` is constant on the cosets of `t B_S` through its support.
  have hconst : ∀ x ∈ support f, ∀ u ∈ scaledIntegralBox S t, f (x + u) = f x := by
    intro x hx u hu
    obtain ⟨y, -, hy⟩ := hVC _ ⟨x, hx, rfl⟩
    have hx0 : f (projectPlaces S x) = f y := by simpa using (hy 0 hV0).2
    have hxu : f (projectPlaces S x + projectPlaces S u) = f y := (hy _ (hsmall hu)).2
    rw [← hf.project_eq (x + u), projectPlaces_add, hxu, ← hx0, hf.project_eq]
  obtain ⟨s, hs0, -, hsum⟩ := hf.exists_eq_sum_scaledIntegralBox t hconst
  have hfun : f = ∑ z ∈ s, f z • fun x ↦
      (scaledIntegralBox (K := K) (ι := ι) S t : Set (ι → FiniteAdeleRing R K)).indicator
        (fun _ ↦ (1 : ℂ)) (x - z) := by
    funext x
    rw [hsum x, Finset.sum_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Pi.smul_apply, Set.indicator_apply, SetLike.mem_coe, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  rw [hfun]
  refine P.sum_mem fun z hz ↦ P.smul_mem _ ?_
  -- Each coset through the support lies in some `U y` after projection.
  obtain ⟨y, hyC, hy⟩ := hVC _ ⟨z, hs0 z hz, rfl⟩
  refine hUP y hyC t z htint fun x hx ↦ ?_
  have hxy := (hy _ (hsmall hx)).1
  rwa [← projectPlaces_add, add_sub_cancel] at hxy

end IsSchwartzBruhatAbove

/-- The indicator of the integral box is Schwartz–Bruhat above `S`, provided the local integer
rings at places in `S` are compact. It is nonzero even when `S` is empty. -/
theorem isSchwartzBruhatAbove_integralBox [Finite ι] (S : Set (HeightOneSpectrum R))
    [∀ v : S, CompactSpace (v.val.adicCompletionIntegers K)] :
    IsSchwartzBruhatAbove S
      (((integralBox (K := K) (ι := ι) S).toAddSubgroup :
        Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ (1 : ℂ))) := by
  classical
  let f : (ι → FiniteAdeleRing R K) → ℂ :=
    ((integralBox (K := K) (ι := ι) S).toAddSubgroup :
      Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ 1)
  have hl : IsLocallyConstant f :=
    (LocallyConstant.charFn ℂ (integralBox S).isClopen).isLocallyConstant
  have hp (x : ι → FiniteAdeleRing R K) : f (projectPlaces S x) = f x := by
    simp only [f, indicator_apply]
    congr 1
    exact propext (projectPlaces_mem_integralBox S x)
  have heq : projectPlaces S '' support f =
      projectPlaces S '' (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ integralBox S := by simpa [f, mem_support] using hy
      exact ⟨projectPlaces S y,
        (mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles S y).mp hy',
        projectPlaces_projectPlaces S y⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      have hy' : y ∈ integralBox S := by
        rw [mem_integralBox_iff]
        intro i
        rw [projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul]
        exact (integralAdeles R K).mul_mem (indicatorOne_mem_integralAdeles S)
          (mem_piIntegralAdeles.mp hy i)
      simp [f, hy']
  refine ⟨hl, hp, ?_⟩
  rw [heq]
  exact isCompact_projectPlaces_piIntegralAdeles S

/-- Cutting any function whose projected support on `S` is contained in a compact set `C` to the
integral box outside `S` gives a compactly supported function on the whole adelic vector space,
when the local integer rings outside `S` are compact. -/
theorem hasCompactSupport_indicator_integralBox_compl [Finite ι]
    {E : Type*} [Zero E] {S : Set (HeightOneSpectrum R)}
    [∀ v : (Sᶜ : Set (HeightOneSpectrum R)), CompactSpace (v.val.adicCompletionIntegers K)]
    {f : (ι → FiniteAdeleRing R K) → E} {C : Set (ι → FiniteAdeleRing R K)} (hC : IsCompact C)
    (hsupp : projectPlaces S '' support f ⊆ C) :
    HasCompactSupport ((integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hC.add (isCompact_projectPlaces_piIntegralAdeles Sᶜ)) fun x hx ↦ ?_
  rw [support_indicator] at hx
  refine Set.mem_add.mpr ⟨projectPlaces S x, hsupp ⟨x, hx.2, rfl⟩, projectPlaces Sᶜ x,
    ⟨projectPlaces Sᶜ x,
      (mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ x).mp hx.1,
      projectPlaces_projectPlaces Sᶜ x⟩, ?_⟩
  simp only [projectPlaces_eq_smul, ← one_sub_indicatorOne, smul_add_one_sub_smul]

namespace IsSchwartzBruhatAbove

/-- Cutting a Schwartz–Bruhat function above `S` to the integral box outside `S` gives a locally
constant function on the whole adelic vector space. -/
theorem isLocallyConstant_indicator_integralBox_compl [Finite ι]
    {S : Set (HeightOneSpectrum R)} {f : (ι → FiniteAdeleRing R K) → ℂ}
    (hf : IsSchwartzBruhatAbove S f) :
    IsLocallyConstant ((integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator f) :=
  (LocallyConstant.indicator ⟨f, hf.isLocallyConstant⟩
    (integralBox (K := K) (ι := ι) Sᶜ).isClopen).isLocallyConstant

/-- Cutting a Schwartz–Bruhat function above `S` to the integral box outside `S` gives a continuous
function on the whole adelic vector space. -/
theorem continuous_indicator_integralBox_compl [Finite ι]
    {S : Set (HeightOneSpectrum R)} {f : (ι → FiniteAdeleRing R K) → ℂ}
    (hf : IsSchwartzBruhatAbove S f) :
    Continuous ((integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator f) :=
  hf.isLocallyConstant_indicator_integralBox_compl.continuous

/-- Cutting a Schwartz–Bruhat function above `S` to the integral box outside `S` gives a
compactly supported function on the whole adelic vector space, when the local integer rings outside
`S` are compact. -/
theorem hasCompactSupport_indicator_integralBox_compl [Finite ι]
    {S : Set (HeightOneSpectrum R)}
    [∀ v : (Sᶜ : Set (HeightOneSpectrum R)), CompactSpace (v.val.adicCompletionIntegers K)]
    {f : (ι → FiniteAdeleRing R K) → ℂ} (hf : IsSchwartzBruhatAbove S f) :
    HasCompactSupport ((integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator f) :=
  FiniteAdeleRing.hasCompactSupport_indicator_integralBox_compl hf.isCompact_image_support
    Set.Subset.rfl

end IsSchwartzBruhatAbove

/-- The indicator of a scaled box `t B_S` is Schwartz–Bruhat above `S`, provided the local
integer rings are compact: its projected support is the image under `t` of that of the box. -/
theorem isSchwartzBruhatAbove_scaledIntegralBox [Finite ι]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (S : Set (HeightOneSpectrum R)) (t : (FiniteAdeleRing R K)ˣ) :
    IsSchwartzBruhatAbove S
      ((scaledIntegralBox (K := K) (ι := ι) S t : Set (ι → FiniteAdeleRing R K)).indicator
        (fun _ ↦ (1 : ℂ))) := by
  have hB := isSchwartzBruhatAbove_integralBox (K := K) (ι := ι) S
  -- The scaled indicator is the box indicator precomposed with `x ↦ t⁻¹ • x`.
  have heq : (scaledIntegralBox (K := K) (ι := ι) S t : Set (ι → FiniteAdeleRing R K)).indicator
      (fun _ ↦ (1 : ℂ)) = fun x ↦ ((integralBox (K := K) (ι := ι) S).toAddSubgroup :
        Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ 1) (t⁻¹ • x) := by
    funext x
    classical
    simp only [Set.indicator_apply, SetLike.mem_coe, OpenAddSubgroup.mem_toAddSubgroup,
      mem_scaledIntegralBox]
  rw [heq]
  refine ⟨hB.isLocallyConstant.comp_continuous (continuous_const_smul _), fun x ↦ ?_, ?_⟩
  · rw [← projectPlaces_smul, hB.project_eq]
  · rw [support_comp_inv_smul, image_smul_comm _ _ _ (projectPlaces_smul S t)]
    exact hB.isCompact_image_support.smul t

end IsDedekindDomain.FiniteAdeleRing
