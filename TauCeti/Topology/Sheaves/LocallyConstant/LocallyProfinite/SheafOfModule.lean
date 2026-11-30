/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.LocallyConstant.LocallyProfinite.Basic

import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import TauCeti.Topology.LocallyConstant.Algebra
import TauCeti.Topology.Spectral.Prespectral

/-!
# The sheaf on a locally profinite set attached to a `C(X, Λ)`-module

Let `X` be a Hausdorff, totally disconnected space, `Λ` a commutative ring, and `M` a
`C(X, Λ)`-module (where `C(X, Λ) = LocallyConstant X Λ`).

* **Finite disjoint covers:** Using `IsOpenCover.exists_finite_nonempty_disjoint_clopen_cover`, any
  open cover of a compact open `U ⊆ X` refines to a finite partition of `U` into pairwise disjoint
  compact open sets (`TopologicalSpace.CompactOpens.exists_finite_disjoint_cover`), and `1_U` is
  the sum of the characteristic functions of the pieces
  (`TopologicalSpace.CompactOpens.charFn_eq_sum_of_partition`).
* **Sheaf attached to `M`:** `TopCat.sheafOfModule X Λ M` is the sheaf of `Λ`-modules whose
  sections over an open set `W` are compatible families `(x_U)_{U ⊆ W}` indexed by compact opens
  `U ⊆ W` satisfying `1_V • x_U = x_V` for `V ≤ U` (`TopCat.sheafOfModuleSections`). On each
  compact open `U`, `F_M(U)` identifies with `1_U • M` (`TopCat.sheafOfModuleCompactOpenEquiv`).
* **Global sections and completion:** `Γ(X, F_M)` identifies `C(X, Λ)`-linearly and naturally with
  the complete part `M^c` (`TopCat.globalSectionsSheafOfModuleNatIso`). When `X` is also locally
  compact, `M → M^c` induces a sheaf isomorphism `F_M ≅ F_{M^c}`
  (`TopCat.sheafOfModuleToCompletePartIso`).

## References

* David Hansen, Tasho Kaletha and Jared Weinstein, *On the Kottwitz conjecture for local shtuka
  spaces*, Forum of Mathematics, Pi 10 (2022), Appendix B.2, Lemmas B.2.4–B.2.5.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Function

universe u

noncomputable section

/-! ### Finite disjoint covers by compact opens -/

namespace TopologicalSpace.CompactOpens

section DisjointCover

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Any cover of a compact open subset `U` of a Hausdorff, totally disconnected space by open sets
can be refined to a finite partition of `U` into pairwise disjoint compact open sets. -/
theorem exists_finite_disjoint_cover [TotallyDisconnectedSpace X] {ι : Type*}
    (V : ι → Opens X) (U : CompactOpens X) (hU : (U : Set X) ⊆ ⋃ i, (V i : Set X)) :
    ∃ (n : ℕ) (P : Fin n → CompactOpens X),
      _root_.Pairwise (Disjoint on P) ∧ (∀ k, P k ≤ U) ∧
        (∀ k, ∃ i, (P k : Set X) ⊆ V i) ∧ Finset.univ.sup P = U := by
  let : CompactSpace ↥(U : Set X) := isCompact_iff_compactSpace.mp U.isCompact
  let W : ι → Opens ↥(U : Set X) :=
    fun i ↦ ⟨Subtype.val ⁻¹' (V i : Set X), (V i).isOpen.preimage continuous_subtypeVal⟩
  have hcov : IsOpenCover W :=
    IsOpenCover.of_sets (fun i ↦ (V i).isOpen.preimage continuous_subtypeVal)
    (Set.eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU x.property)
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨n, D, hDsub, hDcov, hDdisj⟩ := hcov.exists_finite_nonempty_disjoint_clopen_cover
  let P : Fin n → CompactOpens X := fun k ↦
    ⟨⟨Subtype.val '' (D k : Set ↥(U : Set X)),
        (D k).isClosed.isCompact.image continuous_subtypeVal⟩,
      U.isOpen.isOpenMap_subtypeVal _ (D k).isOpen⟩
  refine ⟨n, P, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [Function.onFun]
    rw [disjoint_iff]
    apply SetLike.coe_injective
    refine Set.eq_empty_of_forall_notMem fun x ⟨hxa, hxb⟩ ↦ ?_
    obtain ⟨y₁, hy₁, rfl⟩ := hxa
    obtain ⟨y₂, hy₂, heq⟩ := hxb
    have heq' : y₂ = y₁ := Subtype.val_injective heq
    subst heq'
    exact (hDdisj hab).le_bot ⟨hy₁, hy₂⟩
  · rintro k _ ⟨y, -, rfl⟩
    exact y.property
  · intro k
    obtain ⟨i, hi⟩ := (hDsub k).2
    refine ⟨i, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hi hy
  · apply SetLike.coe_injective
    simp only [coe_finsetSup]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun k _ _ ⟨y, _, hy⟩ ↦ hy ▸ y.property)
      fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hDcov (Set.mem_univ (⟨x, hx⟩ : ↥(U : Set X))))
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, ⟨⟨x, hx⟩, hk, rfl⟩⟩

/-- The characteristic function of a compact open set partitioned by finitely many pairwise disjoint
compact open subsets is the sum of their characteristic functions. -/
theorem charFn_eq_sum_of_partition (Λ : Type*) [NonAssocSemiring Λ] {n : ℕ}
    (P : Fin n → CompactOpens X) (U : CompactOpens X)
    (hdisj : _root_.Pairwise (Disjoint on P)) (hsup : Finset.univ.sup P = U) :
    ∑ k : Fin n, (P k).charFn Λ = U.charFn Λ := by
  ext x
  rw [LocallyConstant.finsetSum_apply]
  by_cases hx : x ∈ U
  · have hx' : x ∈ (Finset.univ.sup P : CompactOpens X) := hsup ▸ hx
    simp only [← SetLike.mem_coe, coe_finsetSup, Set.mem_iUnion] at hx'
    obtain ⟨k₀, _, hk₀⟩ := hx'
    rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ k₀)]
    · rw [CompactOpens.charFn_apply_of_mem hk₀, CompactOpens.charFn_apply_of_mem hx]
    · intro k _ hne
      have hnot : x ∉ P k := fun hk ↦ (hdisj hne).le_bot ⟨hk, hk₀⟩
      exact CompactOpens.charFn_apply_of_notMem hnot
  · have hnot : ∀ k : Fin n, x ∉ P k :=
      fun k hk ↦ hx (hsup ▸ (Finset.le_sup (f := P) (Finset.mem_univ k) hk))
    simp only [CompactOpens.charFn_apply_of_notMem (hnot _), Finset.sum_const_zero,
      CompactOpens.charFn_apply_of_notMem hx]

end DisjointCover

end TopologicalSpace.CompactOpens

/-! ### The sheaf of `Λ`-modules attached to a `C(X, Λ)`-module -/

namespace TopCat

section SheafOfModule

variable (X : TopCat.{u}) (Λ : Type u) [CommRing Λ] [T2Space X]
  (M : Type u) [AddCommGroup M] [Module (LocallyConstant X Λ) M]

/-- The `C(X, Λ)`-submodule of sections over an open set `W` of the sheaf `F_M` attached to a
`C(X, Λ)`-module `M`: compatible families `(x_U)_{U ⊆ W}` indexed by compact opens `U ⊆ W` with
`1_V • x_U = x_V` for `V ⊆ U`. -/
@[expose]
def sheafOfModuleSections (W : Opens X) :
    Submodule (LocallyConstant X Λ) ({U : CompactOpens X // (U : Set X) ⊆ W} → M) where
  carrier := {x | ∀ (U : {U : CompactOpens X // (U : Set X) ⊆ W}) (V : CompactOpens X)
    (hV : V ≤ U.val), V.charFn Λ • x U = x ⟨V, Set.Subset.trans hV U.property⟩}
  add_mem' hx hy U V hV := by
    simp only [Pi.add_apply, smul_add, hx U V hV, hy U V hV]
  zero_mem' U V hV := by simp
  smul_mem' c x hx U V hV := by
    simp only [Pi.smul_apply]
    rw [← hx U V hV, ← mul_smul, mul_comm, mul_smul]

variable {X Λ M}

@[simp]
theorem mem_sheafOfModuleSections_iff {W : Opens X}
    {x : {U : CompactOpens X // (U : Set X) ⊆ W} → M} :
    x ∈ sheafOfModuleSections X Λ M W ↔
      ∀ (U : {U : CompactOpens X // (U : Set X) ⊆ W}) (V : CompactOpens X) (hV : V ≤ U.val),
        V.charFn Λ • x U = x ⟨V, Set.Subset.trans hV U.property⟩ :=
  Iff.rfl

/-- Two sections in `sheafOfModuleSections` over `W` are equal when they agree on all compact opens
contained in `W`. -/
@[ext]
theorem sheafOfModuleSections.ext {W : Opens X} {x y : sheafOfModuleSections X Λ M W}
    (h : ∀ (U : CompactOpens X) (hU : (U : Set X) ⊆ W), x.val ⟨U, hU⟩ = y.val ⟨U, hU⟩) :
    x = y :=
  Subtype.ext (funext fun ⟨U, hU⟩ ↦ h U hU)

/-- Every coordinate `x ⟨U, hU⟩` of a section in `sheafOfModuleSections` is fixed by `1_U`. -/
theorem sheafOfModuleSections.charFn_smul_apply {W : Opens X}
    (x : sheafOfModuleSections X Λ M W) (U : CompactOpens X) (hU : (U : Set X) ⊆ W) :
    U.charFn Λ • x.val ⟨U, hU⟩ = x.val ⟨U, hU⟩ :=
  x.property ⟨U, hU⟩ U le_rfl

/-- Restriction compatibility between any two compact open subsets of `W`:
`1_V • x_U = 1_U • x_V`. -/
theorem sheafOfModuleSections.charFn_smul_pair_eq {W : Opens X}
    (x : sheafOfModuleSections X Λ M W) {U V : CompactOpens X}
    (hU : (U : Set X) ⊆ W) (hV : (V : Set X) ⊆ W) :
    V.charFn Λ • x.val ⟨U, hU⟩ = U.charFn Λ • x.val ⟨V, hV⟩ := by
  calc
    V.charFn Λ • x.val ⟨U, hU⟩ = V.charFn Λ • U.charFn Λ • x.val ⟨U, hU⟩ := by
      rw [sheafOfModuleSections.charFn_smul_apply x U hU]
    _ = (U ⊓ V).charFn Λ • x.val ⟨U, hU⟩ := by
      rw [← mul_smul, mul_comm, ← CompactOpens.charFn_inf]
    _ = x.val ⟨U ⊓ V, Set.inter_subset_left.trans hU⟩ :=
      x.property ⟨U, hU⟩ (U ⊓ V) inf_le_left
    _ = (U ⊓ V).charFn Λ • x.val ⟨V, hV⟩ :=
      (x.property ⟨V, hV⟩ (U ⊓ V) inf_le_right).symm
    _ = U.charFn Λ • V.charFn Λ • x.val ⟨V, hV⟩ := by
      rw [CompactOpens.charFn_inf, mul_smul]
    _ = U.charFn Λ • x.val ⟨V, hV⟩ := by
      rw [sheafOfModuleSections.charFn_smul_apply x V hV]

variable (X Λ M)

/-- The presheaf of `Λ`-modules `F_M` attached to a `C(X, Λ)`-module `M`. -/
@[expose]
def sheafOfModulePresheaf : X.Presheaf (ModuleCat.{u} Λ) where
  obj W := (ModuleCat.restrictScalars (algebraMap Λ (LocallyConstant X Λ))).obj
    (ModuleCat.of (LocallyConstant X Λ) (sheafOfModuleSections X Λ M W.unop))
  map {W₁ W₂} i := (ModuleCat.restrictScalars (algebraMap Λ (LocallyConstant X Λ))).map
    (ModuleCat.ofHom
      { toFun := fun x ↦
          ⟨fun ⟨U, hU⟩ ↦ x.val ⟨U, hU.trans i.unop.le⟩,
            fun ⟨U, hU⟩ V hV ↦ x.property ⟨U, hU.trans i.unop.le⟩ V hV⟩
        map_add' := fun _ _ ↦ by
          ext U hU
          rfl
        map_smul' := fun _ _ ↦ by
          ext U hU
          rfl })
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

variable {X Λ M}

/-- Additive equivalence uncovering the underlying `sheafOfModuleSections` of
`(sheafOfModulePresheaf X Λ M).obj (op W)`. -/
@[expose]
def sheafOfModulePresheafAddEquiv {W : Opens X} :
    (sheafOfModulePresheaf X Λ M).obj (op W) ≃+ sheafOfModuleSections X Λ M W :=
  AddEquiv.refl _

@[simp]
theorem sheafOfModulePresheafAddEquiv_smul {W : Opens X} (r : Λ)
    (x : (sheafOfModulePresheaf X Λ M).obj (op W)) :
    sheafOfModulePresheafAddEquiv (r • x) =
      algebraMap Λ (LocallyConstant X Λ) r • sheafOfModulePresheafAddEquiv x :=
  (rfl)

@[simp]
theorem sheafOfModulePresheafAddEquiv_symm_smul {W : Opens X} (r : Λ)
    (x : sheafOfModuleSections X Λ M W) :
    (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).symm
        (algebraMap Λ (LocallyConstant X Λ) r • x) =
      r • (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).symm x :=
  (rfl)

@[simp]
theorem sheafOfModulePresheafAddEquiv_map {W₁ W₂ : Opens X} (i : W₁ ⟶ W₂)
    (x : (sheafOfModulePresheaf X Λ M).obj (op W₂)) (U : CompactOpens X)
    (hU : (U : Set X) ⊆ W₁) :
    (sheafOfModulePresheafAddEquiv ((sheafOfModulePresheaf X Λ M).map i.op x)).val ⟨U, hU⟩ =
      (sheafOfModulePresheafAddEquiv x).val ⟨U, hU.trans i.le⟩ :=
  (rfl)

private lemma sheafOfModule_gluing_partition_eq
    {ι : Type u} {W : ι → Opens X} (sf : ∀ i, sheafOfModuleSections X Λ M (W i))
    (hsf : ∀ i j (K : CompactOpens X) (hi : (K : Set X) ⊆ W i) (hj : (K : Set X) ⊆ W j),
      (sf i).val ⟨K, hi⟩ = (sf j).val ⟨K, hj⟩)
    {U V : CompactOpens X} (hVU : V ≤ U)
    {n : ℕ} {P : Fin n → CompactOpens X} (hPdisj : _root_.Pairwise (Disjoint on P))
    (hPsup : Finset.univ.sup P = U)
    {idx : Fin n → ι} (hidx : ∀ k, (P k : Set X) ⊆ W (idx k))
    {n' : ℕ} {P' : Fin n' → CompactOpens X} (hP'disj : _root_.Pairwise (Disjoint on P'))
    (hP'sub : ∀ l, P' l ≤ V) (hP'sup : Finset.univ.sup P' = V)
    {idx' : Fin n' → ι} (hidx' : ∀ l, (P' l : Set X) ⊆ W (idx' l)) :
    ∑ l : Fin n', (sf (idx' l)).val ⟨P' l, hidx' l⟩ =
      V.charFn Λ • ∑ k : Fin n, (sf (idx k)).val ⟨P k, hidx k⟩ := by
  have h1 : ∀ l : Fin n', (sf (idx' l)).val ⟨P' l, hidx' l⟩ =
      ∑ k : Fin n, (sf (idx' l)).val
        ⟨P' l ⊓ P k, Set.inter_subset_left.trans (hidx' l)⟩ := by
    intro l
    have hP'sum : ∑ k : Fin n, (P' l ⊓ P k).charFn Λ = (P' l).charFn Λ := by
      simp_rw [CompactOpens.charFn_inf, ← Finset.mul_sum,
        CompactOpens.charFn_eq_sum_of_partition Λ P U hPdisj hPsup,
        CompactOpens.charFn_mul_charFn_of_le Λ ((hP'sub l).trans hVU)]
    calc
      (sf (idx' l)).val ⟨P' l, hidx' l⟩
          = (P' l).charFn Λ • (sf (idx' l)).val ⟨P' l, hidx' l⟩ :=
        (sheafOfModuleSections.charFn_smul_apply (sf (idx' l)) (P' l) (hidx' l)).symm
      _ = (∑ k : Fin n, (P' l ⊓ P k).charFn Λ) • (sf (idx' l)).val ⟨P' l, hidx' l⟩ := by
        rw [hP'sum]
      _ = ∑ k : Fin n, (P' l ⊓ P k).charFn Λ • (sf (idx' l)).val ⟨P' l, hidx' l⟩ :=
        Finset.sum_smul
      _ = ∑ k : Fin n,
          (sf (idx' l)).val ⟨P' l ⊓ P k, Set.inter_subset_left.trans (hidx' l)⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (sf (idx' l)).property ⟨P' l, hidx' l⟩ (P' l ⊓ P k) inf_le_left
  have h2 : ∀ k : Fin n, V.charFn Λ • (sf (idx k)).val ⟨P k, hidx k⟩ =
      ∑ l : Fin n', (sf (idx k)).val
        ⟨P' l ⊓ P k, Set.inter_subset_right.trans (hidx k)⟩ := by
    intro k
    have hPsum : ∑ l : Fin n', (P' l ⊓ P k).charFn Λ = (V ⊓ P k).charFn Λ := by
      simp_rw [CompactOpens.charFn_inf, ← Finset.sum_mul,
        CompactOpens.charFn_eq_sum_of_partition Λ P' V hP'disj hP'sup]
    calc
      V.charFn Λ • (sf (idx k)).val ⟨P k, hidx k⟩
          = V.charFn Λ • (P k).charFn Λ • (sf (idx k)).val ⟨P k, hidx k⟩ := by
        rw [sheafOfModuleSections.charFn_smul_apply (sf (idx k)) (P k) (hidx k)]
      _ = (V ⊓ P k).charFn Λ • (sf (idx k)).val ⟨P k, hidx k⟩ := by
        rw [← mul_smul, CompactOpens.charFn_inf]
      _ = (∑ l : Fin n', (P' l ⊓ P k).charFn Λ) • (sf (idx k)).val ⟨P k, hidx k⟩ := by
        rw [hPsum]
      _ = ∑ l : Fin n', (P' l ⊓ P k).charFn Λ • (sf (idx k)).val ⟨P k, hidx k⟩ :=
        Finset.sum_smul
      _ = ∑ l : Fin n',
          (sf (idx k)).val ⟨P' l ⊓ P k, Set.inter_subset_right.trans (hidx k)⟩ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact (sf (idx k)).property ⟨P k, hidx k⟩ (P' l ⊓ P k) inf_le_right
  calc
    ∑ l : Fin n', (sf (idx' l)).val ⟨P' l, hidx' l⟩
        = ∑ l : Fin n', ∑ k : Fin n,
            (sf (idx' l)).val ⟨P' l ⊓ P k, Set.inter_subset_left.trans (hidx' l)⟩ :=
      Finset.sum_congr rfl fun l _ ↦ h1 l
    _ = ∑ l : Fin n', ∑ k : Fin n,
          (sf (idx k)).val ⟨P' l ⊓ P k, Set.inter_subset_right.trans (hidx k)⟩ :=
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
        hsf (idx' l) (idx k) (P' l ⊓ P k) _ _
    _ = ∑ k : Fin n, ∑ l : Fin n',
          (sf (idx k)).val ⟨P' l ⊓ P k, Set.inter_subset_right.trans (hidx k)⟩ :=
      Finset.sum_comm
    _ = ∑ k : Fin n, V.charFn Λ • (sf (idx k)).val ⟨P k, hidx k⟩ :=
      Finset.sum_congr rfl fun k _ ↦ (h2 k).symm
    _ = V.charFn Λ • ∑ k : Fin n, (sf (idx k)).val ⟨P k, hidx k⟩ :=
      Finset.smul_sum.symm

variable (X Λ M)

/-- When `X` is Hausdorff and totally disconnected, `sheafOfModulePresheaf X Λ M` is a sheaf. -/
theorem isSheaf_sheafOfModulePresheaf [TotallyDisconnectedSpace X] :
    (sheafOfModulePresheaf X Λ M).IsSheaf := by
  refine (Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι W sf hsf ↦ ?_
  let s (i : ι) : sheafOfModuleSections X Λ M (W i) := sheafOfModulePresheafAddEquiv (sf i)
  have hscompat : ∀ i j (K : CompactOpens X)
      (hi : (K : Set X) ⊆ W i) (hj : (K : Set X) ⊆ W j),
      (s i).val ⟨K, hi⟩ = (s j).val ⟨K, hj⟩ := fun i j K hi hj ↦ by
    have hij := congrArg sheafOfModulePresheafAddEquiv (hsf i j)
    exact congrFun (congrArg Subtype.val hij) ⟨K, Set.subset_inter hi hj⟩
  have hcov (U : CompactOpens X) (hU : (U : Set X) ⊆ (iSup W : Opens X)) :
      ∃ (n : ℕ) (P : Fin n → CompactOpens X),
        _root_.Pairwise (Disjoint on P) ∧ (∀ k, P k ≤ U) ∧
          (∀ k, ∃ i, (P k : Set X) ⊆ W i) ∧ Finset.univ.sup P = U :=
    CompactOpens.exists_finite_disjoint_cover W U fun x hx ↦
      Set.mem_iUnion.mpr (Opens.mem_iSup.mp (hU hx))
  let gfun (U : {U : CompactOpens X // (U : Set X) ⊆ (iSup W : Opens X)}) : M :=
    let n := (hcov U.val U.property).choose
    let P := (hcov U.val U.property).choose_spec.choose
    let hP := (hcov U.val U.property).choose_spec.choose_spec
    ∑ k : Fin n, (s (hP.2.2.1 k).choose).val ⟨P k, (hP.2.2.1 k).choose_spec⟩
  have hgfun_eq {U : CompactOpens X} (hU : (U : Set X) ⊆ (iSup W : Opens X))
      {n : ℕ} {P : Fin n → CompactOpens X} (hPdisj : _root_.Pairwise (Disjoint on P))
      (hPsub : ∀ k, P k ≤ U) (hPsup : Finset.univ.sup P = U)
      {idx : Fin n → ι} (hidx : ∀ k, (P k : Set X) ⊆ W (idx k)) :
      gfun ⟨U, hU⟩ = ∑ k : Fin n, (s (idx k)).val ⟨P k, hidx k⟩ := by
    have hsmul : U.charFn Λ • ∑ k : Fin n, (s (idx k)).val ⟨P k, hidx k⟩ =
        ∑ k : Fin n, (s (idx k)).val ⟨P k, hidx k⟩ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sheafOfModuleSections.charFn_smul_apply (s (idx k)) (P k) (hidx k), ← mul_smul,
        CompactOpens.charFn_mul_charFn_of_ge Λ (hPsub k),
        sheafOfModuleSections.charFn_smul_apply (s (idx k)) (P k) (hidx k)]
    have hbase := (hcov U hU).choose_spec.choose_spec
    exact (sheafOfModule_gluing_partition_eq s hscompat (le_refl U)
      hPdisj hPsup hidx hbase.1 hbase.2.1 hbase.2.2.2
      (fun k ↦ (hbase.2.2.1 k).choose_spec)).trans hsmul
  have hgmem : gfun ∈ sheafOfModuleSections X Λ M (iSup W) := fun ⟨U, hU⟩ V hV ↦ by
    have hUspec := (hcov U hU).choose_spec.choose_spec
    have hVspec := (hcov V (Set.Subset.trans hV hU)).choose_spec.choose_spec
    exact (sheafOfModule_gluing_partition_eq s hscompat hV
      hUspec.1 hUspec.2.2.2 (fun k ↦ (hUspec.2.2.1 k).choose_spec)
      hVspec.1 hVspec.2.1 hVspec.2.2.2 (fun l ↦ (hVspec.2.2.1 l).choose_spec)).symm
  let g : (sheafOfModulePresheaf X Λ M).obj (op (iSup W)) :=
    (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).symm ⟨gfun, hgmem⟩
  refine ⟨g, fun i ↦ ?_, fun t ht ↦ ?_⟩
  · apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).injective
    ext U hU
    rw [sheafOfModulePresheafAddEquiv_map, AddEquiv.apply_symm_apply]
    let P : Fin 1 → CompactOpens X := fun _ ↦ U
    have hPdisj : _root_.Pairwise (Disjoint on P) :=
      fun a b hab ↦ False.elim (hab (Fin.ext (by omega)))
    have hPsup : Finset.univ.sup P = U := by
      apply le_antisymm
      · exact Finset.sup_le fun _ _ ↦ le_rfl
      · exact Finset.le_sup (f := P) (Finset.mem_univ (0 : Fin 1))
    have h := hgfun_eq (hU.trans (Opens.leSupr W i).le) hPdisj (fun _ ↦ le_rfl) hPsup
      (idx := fun _ ↦ i) (fun _ ↦ hU)
    simpa [P] using h
  · apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).injective
    ext U hU
    rw [AddEquiv.apply_symm_apply]
    have hspec := (hcov U hU).choose_spec.choose_spec
    let n := (hcov U hU).choose
    let P := (hcov U hU).choose_spec.choose
    calc
      (sheafOfModulePresheafAddEquiv t).val ⟨U, hU⟩
          = U.charFn Λ • (sheafOfModulePresheafAddEquiv t).val ⟨U, hU⟩ :=
        (sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv t) U hU).symm
      _ = (∑ k : Fin n, (P k).charFn Λ) •
          (sheafOfModulePresheafAddEquiv t).val ⟨U, hU⟩ := by
        rw [CompactOpens.charFn_eq_sum_of_partition Λ P U hspec.1 hspec.2.2.2]
      _ = ∑ k : Fin n, (P k).charFn Λ • (sheafOfModulePresheafAddEquiv t).val ⟨U, hU⟩ :=
        Finset.sum_smul
      _ = ∑ k : Fin n, (sheafOfModulePresheafAddEquiv t).val
          ⟨P k, Set.Subset.trans (hspec.2.1 k) hU⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (sheafOfModulePresheafAddEquiv t).property ⟨U, hU⟩ (P k) (hspec.2.1 k)
      _ = ∑ k : Fin n, (s (hspec.2.2.1 k).choose).val ⟨P k, (hspec.2.2.1 k).choose_spec⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have htk := congrArg sheafOfModulePresheafAddEquiv (ht (hspec.2.2.1 k).choose)
        exact congrFun (congrArg Subtype.val htk) ⟨P k, (hspec.2.2.1 k).choose_spec⟩

/-- The sheaf `F_M` of `Λ`-modules on a Hausdorff totally disconnected space `X` attached to a
`C(X, Λ)`-module `M`. -/
@[expose]
def sheafOfModule [TotallyDisconnectedSpace X] (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    X.Sheaf (ModuleCat.{u} Λ) :=
  ⟨sheafOfModulePresheaf X Λ M, isSheaf_sheafOfModulePresheaf X Λ M⟩

/-- Morphism `F_M ⟶ F_N` induced by a `C(X, Λ)`-linear map `M ⟶ N`. -/
def sheafOfModuleMap [TotallyDisconnectedSpace X] {M N : ModuleCat.{u} (LocallyConstant X Λ)}
    (f : M ⟶ N) : sheafOfModule X Λ M ⟶ sheafOfModule X Λ N where
  hom :=
    { app := fun W ↦ (ModuleCat.restrictScalars (algebraMap Λ (LocallyConstant X Λ))).map
        (ModuleCat.ofHom
          { toFun := fun x ↦
              ⟨fun ⟨U, hU⟩ ↦ f (x.val ⟨U, hU⟩),
                fun ⟨U, hU⟩ V hV ↦ by
                  dsimp only
                  rw [← map_smul, x.property ⟨U, hU⟩ V hV]⟩
            map_add' := fun _ _ ↦ by
              ext U hU
              exact map_add f.hom _ _
            map_smul' := fun _ _ ↦ by
              ext U hU
              exact map_smul f.hom _ _ })
      naturality := fun _ _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ by
        apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := N)).injective
        ext U hU
        rfl }

@[simp]
theorem sheafOfModuleMap_app_apply [TotallyDisconnectedSpace X]
    {M N : ModuleCat.{u} (LocallyConstant X Λ)} (f : M ⟶ N)
    (W : Opens X) (x : (sheafOfModule X Λ M).obj.obj (op W))
    (U : CompactOpens X) (hU : (U : Set X) ⊆ W) :
    (sheafOfModulePresheafAddEquiv ((sheafOfModuleMap X Λ f).hom.app (op W) x)).val ⟨U, hU⟩ =
      f ((sheafOfModulePresheafAddEquiv x).val ⟨U, hU⟩) :=
  (rfl)

/-- The functor sending a `C(X, Λ)`-module `M` to its associated sheaf `F_M` of `Λ`-modules on a
Hausdorff totally disconnected space `X`. -/
@[expose]
def sheafOfModuleFunctor [TotallyDisconnectedSpace X] :
    ModuleCat.{u} (LocallyConstant X Λ) ⥤ X.Sheaf (ModuleCat.{u} Λ) where
  obj := sheafOfModule X Λ
  map := sheafOfModuleMap X Λ
  map_id M := by
    ext W x
    apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).injective
    ext U hU
    rfl
  map_comp {M N P} f g := by
    ext W x
    apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := P)).injective
    ext U hU
    rfl

variable {X Λ}

/-- On any compact open `U`, the sections of `F_M` over `U` identify `Λ`-linearly with
`1_U • M`. -/
def sheafOfModuleCompactOpenEquiv [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) (U : CompactOpens X) :
    (sheafOfModule X Λ M).presheaf.obj (op U.toOpens) ≃ₗ[Λ]
      RestrictScalars Λ (LocallyConstant X Λ)
        (LinearMap.range (LinearMap.lsmul (LocallyConstant X Λ) M (U.charFn Λ))) where
  toFun x := (RestrictScalars.addEquiv _ _ _).symm
    ⟨(sheafOfModulePresheafAddEquiv x).val ⟨U, Set.Subset.rfl⟩,
      (sheafOfModulePresheafAddEquiv x).val ⟨U, Set.Subset.rfl⟩,
      by
        simpa only [LinearMap.lsmul_apply] using
          sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv x) U
            Set.Subset.rfl⟩
  map_add' _ _ := (RestrictScalars.addEquiv _ _ _).injective (Subtype.ext rfl)
  map_smul' r x := (RestrictScalars.addEquiv _ _ _).injective <| Subtype.ext rfl
  invFun m := (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).symm
    ⟨fun ⟨V, _⟩ ↦ V.charFn Λ • (RestrictScalars.addEquiv _ _ _ m).val,
      fun ⟨V, _⟩ W hW ↦ by
        dsimp only
        rw [← mul_smul, CompactOpens.charFn_mul_charFn_of_le Λ hW]⟩
  left_inv x := by
    apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).injective
    ext V hV
    rw [AddEquiv.apply_symm_apply]
    dsimp only
    rw [AddEquiv.apply_symm_apply]
    exact (sheafOfModulePresheafAddEquiv x).property ⟨U, Set.Subset.rfl⟩ V hV
  right_inv m := by
    apply (RestrictScalars.addEquiv _ _ _).injective
    ext1
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    obtain ⟨n, hn⟩ := (RestrictScalars.addEquiv _ _ _ m).property
    dsimp only
    rw [← hn, LinearMap.lsmul_apply, ← mul_smul, (U.isIdempotentElem_charFn Λ).eq]

@[simp]
theorem sheafOfModuleCompactOpenEquiv_apply_coe [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) (U : CompactOpens X)
    (x : (sheafOfModule X Λ M).presheaf.obj (op U.toOpens)) :
    (RestrictScalars.addEquiv _ _ _ (sheafOfModuleCompactOpenEquiv M U x)).val =
      (sheafOfModulePresheafAddEquiv x).val ⟨U, Set.Subset.rfl⟩ :=
  (rfl)

private lemma locallyConstant_smul_sheafOfModule_top [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ))
    (f : LocallyConstant X Λ) (s : (sheafOfModule X Λ M).presheaf.obj (op ⊤))
    (U : CompactOpens X) :
    (sheafOfModulePresheafAddEquiv (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M)
        (f • (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M)).symm s))).val
        ⟨U, Set.subset_univ _⟩ =
      f • (sheafOfModulePresheafAddEquiv s).val ⟨U, Set.subset_univ _⟩ := by
  let F := sheafOfModule X Λ M
  let fTop := locallyConstantTopRingEquiv X Λ f
  let V : Λ → Opens X := fun r ↦ ⟨{x : X | f x = r}, f.isLocallyConstant.isOpen_fiber r⟩
  have hVcov : (U : Set X) ⊆ ⋃ r : Λ, (V r : Set X) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨f x, rfl⟩
  obtain ⟨n, P, hPdisj, hPsub, hPV, hPsup⟩ :=
    CompactOpens.exists_finite_disjoint_cover V U hVcov
  have hP_smul (k : Fin n) :
      (sheafOfModulePresheafAddEquiv (F.presheaf.map (homOfLE (le_top : (P k).toOpens ≤ ⊤)).op
        (fTop • s))).val ⟨P k, Set.Subset.rfl⟩ =
      f • (sheafOfModulePresheafAddEquiv s).val ⟨P k, Set.subset_univ _⟩ := by
    obtain ⟨r, hr⟩ := hPV k
    have hconst : ∀ x : (P k).toOpens, fTop ⟨x.val, Opens.mem_top x.val⟩ = r := fun x ↦
      (locallyConstantTopRingEquiv_apply X Λ f ⟨x.val, Opens.mem_top x.val⟩).trans
        (hr x.property)
    have heq := (Sheaf.eq_smul_iff F fTop s (fTop • s)).1 rfl (P k).toOpens
      (homOfLE le_top) r hconst
    have hPk : (sheafOfModulePresheafAddEquiv (fTop • s)).val ⟨P k, Set.subset_univ _⟩ =
        algebraMap Λ (LocallyConstant X Λ) r •
          (sheafOfModulePresheafAddEquiv s).val ⟨P k, Set.subset_univ _⟩ :=
      congrArg (fun z ↦ (sheafOfModulePresheafAddEquiv z).val ⟨P k, Set.Subset.rfl⟩) heq
    have hfk : (P k).charFn Λ * f = LocallyConstant.const X r * (P k).charFn Λ := by
      ext x
      by_cases hx : x ∈ P k
      · have hfx : f x = r := hr hx
        simp [hx, hfx, mul_comm]
      · simp [hx]
    calc
      (sheafOfModulePresheafAddEquiv (F.presheaf.map (homOfLE (le_top : (P k).toOpens ≤ ⊤)).op
          (fTop • s))).val ⟨P k, Set.Subset.rfl⟩
          = algebraMap Λ (LocallyConstant X Λ) r •
              (sheafOfModulePresheafAddEquiv s).val ⟨P k, Set.subset_univ _⟩ := hPk
      _ = LocallyConstant.const X r •
          ((P k).charFn Λ • (sheafOfModulePresheafAddEquiv s).val
            ⟨P k, Set.subset_univ _⟩) := by
        rw [sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv s)
          (P k) (Set.subset_univ _)]
        rfl
      _ = ((P k).charFn Λ * f) • (sheafOfModulePresheafAddEquiv s).val
          ⟨P k, Set.subset_univ _⟩ := by
        rw [← mul_smul, hfk]
      _ = (P k).charFn Λ • f • (sheafOfModulePresheafAddEquiv s).val
          ⟨P k, Set.subset_univ _⟩ :=
        mul_smul _ _ _
      _ = f • (sheafOfModulePresheafAddEquiv s).val ⟨P k, Set.subset_univ _⟩ := by
        rw [← mul_smul, mul_comm, mul_smul,
          sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv s)
            (P k) (Set.subset_univ _)]
  have hs_act : Sheaf.globalSectionsAddEquiv F
      (f • (Sheaf.globalSectionsAddEquiv F).symm s) = fTop • s := by
    rw [Sheaf.globalSectionsAddEquiv_smul, AddEquiv.apply_symm_apply]
  rw [hs_act]
  calc
    (sheafOfModulePresheafAddEquiv (fTop • s)).val ⟨U, Set.subset_univ _⟩
        = U.charFn Λ • (sheafOfModulePresheafAddEquiv (fTop • s)).val
          ⟨U, Set.subset_univ _⟩ :=
      (sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv (fTop • s)) U
        (Set.subset_univ _)).symm
    _ = (∑ k : Fin n, (P k).charFn Λ) •
        (sheafOfModulePresheafAddEquiv (fTop • s)).val ⟨U, Set.subset_univ _⟩ := by
      rw [CompactOpens.charFn_eq_sum_of_partition Λ P U hPdisj hPsup]
    _ = ∑ k : Fin n, (P k).charFn Λ •
        (sheafOfModulePresheafAddEquiv (fTop • s)).val ⟨U, Set.subset_univ _⟩ :=
      Finset.sum_smul
    _ = ∑ k : Fin n, (sheafOfModulePresheafAddEquiv (fTop • s)).val
        ⟨P k, Set.subset_univ _⟩ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (sheafOfModulePresheafAddEquiv (fTop • s)).property ⟨U, Set.subset_univ _⟩
        (P k) (hPsub k)
    _ = ∑ k : Fin n, f • (sheafOfModulePresheafAddEquiv s).val ⟨P k, Set.subset_univ _⟩ :=
      Finset.sum_congr rfl fun k _ ↦ hP_smul k
    _ = f • ∑ k : Fin n, (sheafOfModulePresheafAddEquiv s).val ⟨P k, Set.subset_univ _⟩ :=
      Finset.smul_sum.symm
    _ = f • (sheafOfModulePresheafAddEquiv s).val ⟨U, Set.subset_univ _⟩ := by
      congr 1
      calc
        ∑ k : Fin n, (sheafOfModulePresheafAddEquiv s).val ⟨P k, Set.subset_univ _⟩
            = ∑ k : Fin n, (P k).charFn Λ •
              (sheafOfModulePresheafAddEquiv s).val ⟨U, Set.subset_univ _⟩ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact ((sheafOfModulePresheafAddEquiv s).property ⟨U, Set.subset_univ _⟩
            (P k) (hPsub k)).symm
        _ = (∑ k : Fin n, (P k).charFn Λ) •
            (sheafOfModulePresheafAddEquiv s).val ⟨U, Set.subset_univ _⟩ := Finset.sum_smul.symm
        _ = U.charFn Λ • (sheafOfModulePresheafAddEquiv s).val ⟨U, Set.subset_univ _⟩ := by
          rw [CompactOpens.charFn_eq_sum_of_partition Λ P U hPdisj hPsup]
        _ = (sheafOfModulePresheafAddEquiv s).val ⟨U, Set.subset_univ _⟩ :=
          sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv s) U
            (Set.subset_univ _)

/-- The global sections `F_M(X)` identify `C(X, Λ)`-linearly with the complete part `M^c`. -/
def globalSectionsSheafOfModuleEquiv [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (globalSectionsFunctor X Λ).obj (sheafOfModule X Λ M) ≃ₗ[LocallyConstant X Λ]
      TauCeti.completePart X Λ M where
  toFun s := ⟨fun U ↦ (sheafOfModulePresheafAddEquiv
      (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M) s)).val ⟨U, Set.subset_univ _⟩,
    TauCeti.mem_completePart_iff.mpr fun U V ↦ by
      let hx := sheafOfModulePresheafAddEquiv
        (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M) s)
      calc
        V.charFn Λ • hx.val ⟨U, Set.subset_univ _⟩
            = V.charFn Λ • U.charFn Λ • hx.val ⟨U, Set.subset_univ _⟩ := by
          rw [sheafOfModuleSections.charFn_smul_apply hx U (Set.subset_univ _)]
        _ = (U ⊓ V).charFn Λ • hx.val ⟨U, Set.subset_univ _⟩ := by
          rw [← mul_smul, mul_comm, ← CompactOpens.charFn_inf]
        _ = hx.val ⟨U ⊓ V, Set.subset_univ _⟩ :=
          hx.property ⟨U, Set.subset_univ _⟩ (U ⊓ V) inf_le_left⟩
  map_add' _ _ := TauCeti.completePart.ext fun _ ↦ rfl
  map_smul' f s := TauCeti.completePart.ext fun U ↦ by
    simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply]
    have h := locallyConstant_smul_sheafOfModule_top M f
      (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M) s) U
    rwa [AddEquiv.symm_apply_apply] at h
  invFun x := (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M)).symm
    ((sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).symm
      ⟨fun ⟨U, _⟩ ↦ (x : CompactOpens X → M) U,
        fun ⟨U, _⟩ V hV ↦
          TauCeti.charFn_smul_apply_of_le_of_mem_completePart x.property hV⟩)
  left_inv s := by
    apply (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M)).injective
    apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).injective
    ext U hU
    rfl
  right_inv x := TauCeti.completePart.ext fun U ↦ rfl

@[simp]
theorem globalSectionsSheafOfModuleEquiv_apply_coe [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ))
    (s : (globalSectionsFunctor X Λ).obj (sheafOfModule X Λ M)) (U : CompactOpens X) :
    (globalSectionsSheafOfModuleEquiv M s : CompactOpens X → M) U =
      (sheafOfModulePresheafAddEquiv
        (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M) s)).val ⟨U, Set.subset_univ _⟩ :=
  (rfl)

variable (X Λ)

/-- Natural isomorphism `Γ(X, F_(-)) ≅ (-)^c` from global sections of `F_M` to the complete part
functor. -/
def globalSectionsSheafOfModuleNatIso [TotallyDisconnectedSpace X] :
    sheafOfModuleFunctor X Λ ⋙ globalSectionsFunctor X Λ ≅ TauCeti.completePartFunctor X Λ :=
  NatIso.ofComponents (fun M ↦ (globalSectionsSheafOfModuleEquiv M).toModuleIso)
    fun {M N} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦
      TauCeti.completePart.ext fun U ↦ by
      have hL : (((sheafOfModuleFunctor X Λ ⋙ globalSectionsFunctor X Λ).map f ≫
          ((globalSectionsSheafOfModuleEquiv N).toModuleIso.hom :
            (sheafOfModuleFunctor X Λ ⋙ globalSectionsFunctor X Λ).obj N ⟶
              (TauCeti.completePartFunctor X Λ).obj N)).hom s).val U =
          f.hom ((sheafOfModulePresheafAddEquiv
            (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M) s)).val
              ⟨U, Set.subset_univ _⟩) :=
        rfl
      have hR : ((((globalSectionsSheafOfModuleEquiv M).toModuleIso.hom :
            (sheafOfModuleFunctor X Λ ⋙ globalSectionsFunctor X Λ).obj M ⟶
              (TauCeti.completePartFunctor X Λ).obj M) ≫
          (TauCeti.completePartFunctor X Λ).map f).hom s).val U =
          (TauCeti.completePartMap X Λ f.hom (globalSectionsSheafOfModuleEquiv M s)).val U :=
        rfl
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [TauCeti.completePartMap_apply_coe]
      rfl

@[simp]
theorem globalSectionsSheafOfModuleNatIso_hom_app [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (globalSectionsSheafOfModuleNatIso X Λ).hom.app M =
      (globalSectionsSheafOfModuleEquiv M).toModuleIso.hom :=
  (rfl)

theorem globalSectionsSheafOfModuleNatIso_hom_app_apply_coe [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ))
    (s : (globalSectionsFunctor X Λ).obj (sheafOfModule X Λ M)) (U : CompactOpens X) :
    ((globalSectionsSheafOfModuleNatIso X Λ).hom.app M s).val U =
      (sheafOfModulePresheafAddEquiv
        (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M) s)).val ⟨U, Set.subset_univ _⟩ :=
  (rfl)

/-- For a locally profinite space `X` and any `C(X, Λ)`-module `M`, the canonical map
`M → M^c` induces an isomorphism of sheaves `F_M ≅ F_{M^c}`. -/
def sheafOfModuleToCompletePartIso [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    sheafOfModule X Λ M ≅
      sheafOfModule X Λ (ModuleCat.of (LocallyConstant X Λ) (TauCeti.completePart X Λ M)) :=
  have : IsIso (sheafOfModuleMap X Λ
      (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M))) := by
    let : PrespectralSpace X := PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace
    have hbasis : Opens.IsBasis (Set.range (CompactOpens.toOpens (α := X))) := by
      have hset : {U : Opens X | IsCompact (U : Set X)} =
          Set.range (CompactOpens.toOpens (α := X)) :=
        Set.ext fun W ↦ ⟨fun hW ↦ ⟨⟨⟨W, hW⟩, W.isOpen⟩, rfl⟩,
          fun ⟨U, hU⟩ ↦ hU ▸ U.isCompact⟩
      exact hset ▸ PrespectralSpace.isBasis_opens X
    refine TopCat.Sheaf.isIso_iff_isIso_basis (B := CompactOpens.toOpens (α := X))
      hbasis fun U ↦ ?_
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
    · apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).injective
      ext V hV
      have h' := congrArg (fun z ↦ ((sheafOfModulePresheafAddEquiv z).val ⟨V, hV⟩ :
          TauCeti.completePart X Λ M)) h
      have hx_eq : (sheafOfModulePresheafAddEquiv ((sheafOfModuleMap X Λ
          (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M))).hom.app (op U.toOpens) x)).val
          ⟨V, hV⟩ =
          TauCeti.toCompletePart X Λ M ((sheafOfModulePresheafAddEquiv x).val ⟨V, hV⟩) :=
        rfl
      have hy_eq : (sheafOfModulePresheafAddEquiv ((sheafOfModuleMap X Λ
          (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M))).hom.app (op U.toOpens) y)).val
          ⟨V, hV⟩ =
          TauCeti.toCompletePart X Λ M ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩) :=
        rfl
      have hV' : (V.charFn Λ • (sheafOfModulePresheafAddEquiv x).val ⟨V, hV⟩) =
          (V.charFn Λ • (sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩) := by
        have h1 := TauCeti.completePart.ext_iff.1 h' V
        rw [hx_eq, hy_eq, TauCeti.toCompletePart_apply_coe, TauCeti.toCompletePart_apply_coe] at h1
        exact h1
      rwa [sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv x) V hV,
        sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv y) V hV] at hV'
    · let x₀ : {V : CompactOpens X // (V : Set X) ⊆ U.toOpens} → M := fun ⟨V, hV⟩ ↦
        ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩ : CompactOpens X → M) V
      have hx₀_mem : x₀ ∈ sheafOfModuleSections X Λ M U.toOpens :=
        fun ⟨V, hV⟩ W hW ↦ by
        have hprop := congrArg Subtype.val
          ((sheafOfModulePresheafAddEquiv y).property ⟨V, hV⟩ W hW)
        have hW' := congrFun hprop W
        simp only [Submodule.coe_smul, Pi.smul_apply] at hW'
        have hyV := TauCeti.charFn_smul_apply_of_le_of_mem_completePart
          ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩).property hW
        calc
          W.charFn Λ • x₀ ⟨V, hV⟩
              = W.charFn Λ • ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩ :
                  CompactOpens X → M) V := rfl
          _ = ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩ : CompactOpens X → M) W := hyV
          _ = W.charFn Λ • ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩ :
                CompactOpens X → M) W :=
            (TauCeti.charFn_smul_apply_self_of_mem_completePart
              ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩).property W).symm
          _ = ((sheafOfModulePresheafAddEquiv y).val ⟨W, Set.Subset.trans hW hV⟩ :
                CompactOpens X → M) W := hW'
          _ = x₀ ⟨W, Set.Subset.trans hW hV⟩ := rfl
      refine ⟨(sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).symm
          ⟨x₀, hx₀_mem⟩, ?_⟩
      apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
        (M := ModuleCat.of (LocallyConstant X Λ) (TauCeti.completePart X Λ M))).injective
      ext V hV K
      have hVy := sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv y) V hV
      have hx₀_def : x₀ ⟨V, hV⟩ =
          ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩ : CompactOpens X → M) V :=
        rfl
      have hmap_eq : (sheafOfModulePresheafAddEquiv ((sheafOfModuleMap X Λ
          (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M))).hom.app (op U.toOpens)
          ((sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).symm
            ⟨x₀, hx₀_mem⟩))).val
          ⟨V, hV⟩ = TauCeti.toCompletePart X Λ M (x₀ ⟨V, hV⟩) :=
        rfl
      have hKV := TauCeti.completePart.ext_iff.1 hVy K
      simp only [Submodule.coe_smul, Pi.smul_apply] at hKV
      have h1 := TauCeti.mem_completePart_iff.1
        ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩).property V K
      have h2 := TauCeti.mem_completePart_iff.1
        ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩).property K V
      rw [hmap_eq, TauCeti.toCompletePart_apply_coe, hx₀_def, h1, inf_comm, ← h2, hKV]
  asIso (sheafOfModuleMap X Λ (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M)))

@[simp]
theorem sheafOfModuleToCompletePartIso_hom [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (sheafOfModuleToCompletePartIso X Λ M).hom =
      sheafOfModuleMap X Λ (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M)) :=
  (rfl)

end SheafOfModule

end TopCat
