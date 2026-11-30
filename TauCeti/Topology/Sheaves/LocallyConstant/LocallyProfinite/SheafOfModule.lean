/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.LocallyConstant.LocallyProfinite.Basic

import Mathlib.Topology.Sheaves.SheafCondition.Sites
import TauCeti.Topology.LocallyConstant.Algebra
import TauCeti.Topology.LocallyConstant.CharFn
import TauCeti.Topology.Sets.CompactOpens
import TauCeti.Topology.Spectral.Prespectral

/-!
# The sheaf on a locally profinite set attached to a `C(X, Λ)`-module

Let `X` be a Hausdorff, totally disconnected space, `Λ` a commutative ring, and `M` a
`C(X, Λ)`-module (where `C(X, Λ) = LocallyConstant X Λ`).

* **Sheaf attached to `M`:** `TopCat.sheafOfModule X Λ M` is the sheaf of `Λ`-modules whose
  sections over an open set `W` are compatible families `(x_U)_{U ⊆ W}` indexed by compact opens
  `U ⊆ W` satisfying `1_V • x_U = x_V` for `V ≤ U` (`TopCat.sheafOfModuleSections`). On each
  compact open `U`, `F_M(U)` identifies with `1_U • M` (`TopCat.sheafOfModuleCompactOpenEquiv`).
  The sheaf condition uses finite disjoint compact open partitions
  (`TopologicalSpace.CompactOpens.exists_finite_disjoint_cover`,
  `TopologicalSpace.CompactOpens.sum_charFn_eq_of_partition`).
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

/-- Multiplying `x ⟨U, hU⟩` by `1_V` restricts to `U ⊓ V`. -/
theorem sheafOfModuleSections.charFn_smul_apply_eq_inf {W : Opens X}
    (x : sheafOfModuleSections X Λ M W) {U V : CompactOpens X}
    (hU : (U : Set X) ⊆ W) :
    V.charFn Λ • x.val ⟨U, hU⟩ = x.val ⟨U ⊓ V, Set.inter_subset_left.trans hU⟩ := by
  calc
    V.charFn Λ • x.val ⟨U, hU⟩ = V.charFn Λ • U.charFn Λ • x.val ⟨U, hU⟩ := by
      rw [sheafOfModuleSections.charFn_smul_apply x U hU]
    _ = (U ⊓ V).charFn Λ • x.val ⟨U, hU⟩ := by
      rw [← mul_smul, mul_comm, ← CompactOpens.charFn_inf]
    _ = x.val ⟨U ⊓ V, Set.inter_subset_left.trans hU⟩ :=
      x.property ⟨U, hU⟩ (U ⊓ V) inf_le_left

/-- Restriction compatibility between any two compact open subsets of `W`:
`1_V • x_U = 1_U • x_V`. -/
theorem sheafOfModuleSections.charFn_smul_pair_eq {W : Opens X}
    (x : sheafOfModuleSections X Λ M W) {U V : CompactOpens X}
    (hU : (U : Set X) ⊆ W) (hV : (V : Set X) ⊆ W) :
    V.charFn Λ • x.val ⟨U, hU⟩ = U.charFn Λ • x.val ⟨V, hV⟩ := by
  have hUV : (⟨U ⊓ V, Set.inter_subset_left.trans hU⟩ :
      {K : CompactOpens X // (K : Set X) ⊆ W}) =
      ⟨V ⊓ U, Set.inter_subset_left.trans hV⟩ := Subtype.ext (inf_comm U V)
  exact (sheafOfModuleSections.charFn_smul_apply_eq_inf x hU).trans
    ((congrArg x.val hUV).trans (sheafOfModuleSections.charFn_smul_apply_eq_inf x hV).symm)

/-- A section in `sheafOfModuleSections` evaluated at `U` equals the sum of its values over any
finite disjoint compact open partition of `U`. -/
theorem sheafOfModuleSections.sum_partition_eq {W : Opens X}
    (x : sheafOfModuleSections X Λ M W) {U : CompactOpens X} (hU : (U : Set X) ⊆ W)
    {n : ℕ} {P : Fin n → CompactOpens X} (hPdisj : _root_.Pairwise (Disjoint on P))
    (hPsub : ∀ k, P k ≤ U) (hPsup : Finset.univ.sup P = U) :
    ∑ k : Fin n, x.val ⟨P k, Set.Subset.trans (hPsub k) hU⟩ = x.val ⟨U, hU⟩ := by
  calc
    ∑ k : Fin n, x.val ⟨P k, Set.Subset.trans (hPsub k) hU⟩
        = ∑ k : Fin n, (P k).charFn Λ • x.val ⟨U, hU⟩ :=
      Finset.sum_congr rfl fun k _ ↦ (x.property ⟨U, hU⟩ (P k) (hPsub k)).symm
    _ = (∑ k : Fin n, (P k).charFn Λ) • x.val ⟨U, hU⟩ := Finset.sum_smul.symm
    _ = U.charFn Λ • x.val ⟨U, hU⟩ := by
      rw [CompactOpens.sum_charFn_eq_of_partition Λ P U hPdisj hPsup]
    _ = x.val ⟨U, hU⟩ := sheafOfModuleSections.charFn_smul_apply x U hU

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
        (LocallyConstant.const X r • x) =
      r • (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).symm x :=
  (rfl)

@[simp]
theorem sheafOfModulePresheafAddEquiv_map {W₁ W₂ : Opens X} (i : W₁ ⟶ W₂)
    (x : (sheafOfModulePresheaf X Λ M).obj (op W₂)) (U : CompactOpens X)
    (hU : (U : Set X) ⊆ W₁) :
    (sheafOfModulePresheafAddEquiv ((sheafOfModulePresheaf X Λ M).map i.op x)).val ⟨U, hU⟩ =
      (sheafOfModulePresheafAddEquiv x).val ⟨U, hU.trans i.le⟩ :=
  (rfl)

private lemma sheafOfModule_piece_eq_sum_inter {W : Opens X} (x : sheafOfModuleSections X Λ M W)
    {U K : CompactOpens X} (hK : (K : Set X) ⊆ W) (hKU : K ≤ U)
    {n : ℕ} {P : Fin n → CompactOpens X} (hPdisj : _root_.Pairwise (Disjoint on P))
    (hPsup : Finset.univ.sup P = U) :
    x.val ⟨K, hK⟩ = ∑ k : Fin n, x.val ⟨K ⊓ P k, Set.inter_subset_left.trans hK⟩ := by
  have hsum : ∑ k : Fin n, (K ⊓ P k).charFn Λ = K.charFn Λ := by
    simp_rw [CompactOpens.charFn_inf, ← Finset.mul_sum,
      CompactOpens.sum_charFn_eq_of_partition Λ P U hPdisj hPsup,
      CompactOpens.charFn_mul_charFn_of_le Λ hKU]
  calc
    x.val ⟨K, hK⟩ = K.charFn Λ • x.val ⟨K, hK⟩ :=
      (sheafOfModuleSections.charFn_smul_apply x K hK).symm
    _ = (∑ k : Fin n, (K ⊓ P k).charFn Λ) • x.val ⟨K, hK⟩ := by rw [hsum]
    _ = ∑ k : Fin n, (K ⊓ P k).charFn Λ • x.val ⟨K, hK⟩ := Finset.sum_smul
    _ = ∑ k : Fin n, x.val ⟨K ⊓ P k, Set.inter_subset_left.trans hK⟩ :=
      Finset.sum_congr rfl fun k _ ↦ x.property ⟨K, hK⟩ (K ⊓ P k) inf_le_left

private lemma sheafOfModule_charFn_smul_piece_eq_sum_inter {W : Opens X}
    (x : sheafOfModuleSections X Λ M W) {V K : CompactOpens X} (hK : (K : Set X) ⊆ W)
    {n' : ℕ} {P' : Fin n' → CompactOpens X} (hP'disj : _root_.Pairwise (Disjoint on P'))
    (hP'sup : Finset.univ.sup P' = V) :
    V.charFn Λ • x.val ⟨K, hK⟩ =
      ∑ l : Fin n', x.val ⟨P' l ⊓ K, Set.inter_subset_right.trans hK⟩ := by
  have hsum : ∑ l : Fin n', (P' l ⊓ K).charFn Λ = (V ⊓ K).charFn Λ := by
    simp_rw [CompactOpens.charFn_inf, ← Finset.sum_mul,
      CompactOpens.sum_charFn_eq_of_partition Λ P' V hP'disj hP'sup]
  calc
    V.charFn Λ • x.val ⟨K, hK⟩ = V.charFn Λ • K.charFn Λ • x.val ⟨K, hK⟩ := by
      rw [sheafOfModuleSections.charFn_smul_apply x K hK]
    _ = (V ⊓ K).charFn Λ • x.val ⟨K, hK⟩ := by rw [← mul_smul, CompactOpens.charFn_inf]
    _ = (∑ l : Fin n', (P' l ⊓ K).charFn Λ) • x.val ⟨K, hK⟩ := by rw [hsum]
    _ = ∑ l : Fin n', (P' l ⊓ K).charFn Λ • x.val ⟨K, hK⟩ := Finset.sum_smul
    _ = ∑ l : Fin n', x.val ⟨P' l ⊓ K, Set.inter_subset_right.trans hK⟩ :=
      Finset.sum_congr rfl fun l _ ↦ x.property ⟨K, hK⟩ (P' l ⊓ K) inf_le_right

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
  calc
    ∑ l : Fin n', (sf (idx' l)).val ⟨P' l, hidx' l⟩
        = ∑ l : Fin n', ∑ k : Fin n,
            (sf (idx' l)).val ⟨P' l ⊓ P k, Set.inter_subset_left.trans (hidx' l)⟩ :=
      Finset.sum_congr rfl fun l _ ↦ sheafOfModule_piece_eq_sum_inter
        (sf (idx' l)) (hidx' l) ((hP'sub l).trans hVU) hPdisj hPsup
    _ = ∑ l : Fin n', ∑ k : Fin n,
          (sf (idx k)).val ⟨P' l ⊓ P k, Set.inter_subset_right.trans (hidx k)⟩ :=
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
        hsf (idx' l) (idx k) (P' l ⊓ P k) _ _
    _ = ∑ k : Fin n, ∑ l : Fin n',
          (sf (idx k)).val ⟨P' l ⊓ P k, Set.inter_subset_right.trans (hidx k)⟩ :=
      Finset.sum_comm
    _ = ∑ k : Fin n, V.charFn Λ • (sf (idx k)).val ⟨P k, hidx k⟩ :=
      Finset.sum_congr rfl fun k _ ↦ (sheafOfModule_charFn_smul_piece_eq_sum_inter
        (sf (idx k)) (hidx k) hP'disj hP'sup).symm
    _ = V.charFn Λ • ∑ k : Fin n, (sf (idx k)).val ⟨P k, hidx k⟩ :=
      Finset.smul_sum.symm

private lemma exists_compactOpens_cover_of_subset_iSup [TotallyDisconnectedSpace X]
    {ι : Type*} (W : ι → Opens X) (U : CompactOpens X) (hU : (U : Set X) ⊆ (iSup W : Opens X)) :
    ∃ (n : ℕ) (P : Fin n → CompactOpens X),
      _root_.Pairwise (Disjoint on P) ∧ (∀ k, P k ≤ U) ∧
        (∀ k, ∃ i, (P k : Set X) ⊆ W i) ∧ Finset.univ.sup P = U :=
  CompactOpens.exists_finite_disjoint_cover W U fun _ hx ↦
    Set.mem_iUnion.mpr (Opens.mem_iSup.mp (hU hx))

private def sheafOfModuleGluingFun [TotallyDisconnectedSpace X]
    {ι : Type u} {W : ι → Opens X} (s : ∀ i, sheafOfModuleSections X Λ M (W i))
    (U : {U : CompactOpens X // (U : Set X) ⊆ (iSup W : Opens X)}) : M :=
  let h := (exists_compactOpens_cover_of_subset_iSup W U.val U.property).choose_spec.choose_spec
  ∑ k : Fin (exists_compactOpens_cover_of_subset_iSup W U.val U.property).choose,
    (s (h.2.2.1 k).choose).val
      ⟨(exists_compactOpens_cover_of_subset_iSup W U.val U.property).choose_spec.choose k,
        (h.2.2.1 k).choose_spec⟩

private lemma sheafOfModuleGluingFun_eq [TotallyDisconnectedSpace X]
    {ι : Type u} {W : ι → Opens X} (s : ∀ i, sheafOfModuleSections X Λ M (W i))
    (hs : ∀ i j (K : CompactOpens X) (hi : (K : Set X) ⊆ W i) (hj : (K : Set X) ⊆ W j),
      (s i).val ⟨K, hi⟩ = (s j).val ⟨K, hj⟩)
    {U : CompactOpens X} (hU : (U : Set X) ⊆ (iSup W : Opens X))
    {n : ℕ} {P : Fin n → CompactOpens X} (hPdisj : _root_.Pairwise (Disjoint on P))
    (hPsub : ∀ k, P k ≤ U) (hPsup : Finset.univ.sup P = U)
    {idx : Fin n → ι} (hidx : ∀ k, (P k : Set X) ⊆ W (idx k)) :
    sheafOfModuleGluingFun s ⟨U, hU⟩ = ∑ k : Fin n, (s (idx k)).val ⟨P k, hidx k⟩ := by
  have hsmul : U.charFn Λ • ∑ k : Fin n, (s (idx k)).val ⟨P k, hidx k⟩ =
      ∑ k : Fin n, (s (idx k)).val ⟨P k, hidx k⟩ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sheafOfModuleSections.charFn_smul_apply (s (idx k)) (P k) (hidx k), ← mul_smul,
      CompactOpens.charFn_mul_charFn_of_ge Λ (hPsub k),
      sheafOfModuleSections.charFn_smul_apply (s (idx k)) (P k) (hidx k)]
  have hbase := (exists_compactOpens_cover_of_subset_iSup W U hU).choose_spec.choose_spec
  exact (sheafOfModule_gluing_partition_eq s hs (le_refl U)
    hPdisj hPsup hidx hbase.1 hbase.2.1 hbase.2.2.2
    (fun k ↦ (hbase.2.2.1 k).choose_spec)).trans hsmul

private lemma sheafOfModuleGluingFun_mem [TotallyDisconnectedSpace X]
    {ι : Type u} {W : ι → Opens X} (s : ∀ i, sheafOfModuleSections X Λ M (W i))
    (hs : ∀ i j (K : CompactOpens X) (hi : (K : Set X) ⊆ W i) (hj : (K : Set X) ⊆ W j),
      (s i).val ⟨K, hi⟩ = (s j).val ⟨K, hj⟩) :
    sheafOfModuleGluingFun s ∈ sheafOfModuleSections X Λ M (iSup W) := fun ⟨U, hU⟩ V hV ↦ by
  have hUspec := (exists_compactOpens_cover_of_subset_iSup W U hU).choose_spec.choose_spec
  have hVspec :=
    (exists_compactOpens_cover_of_subset_iSup W V (Set.Subset.trans hV hU)).choose_spec.choose_spec
  exact (sheafOfModule_gluing_partition_eq s hs hV
    hUspec.1 hUspec.2.2.2 (fun k ↦ (hUspec.2.2.1 k).choose_spec)
    hVspec.1 hVspec.2.1 hVspec.2.2.2 (fun l ↦ (hVspec.2.2.1 l).choose_spec)).symm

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
  let g : (sheafOfModulePresheaf X Λ M).obj (op (iSup W)) :=
    (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).symm
      ⟨sheafOfModuleGluingFun s, sheafOfModuleGluingFun_mem s hscompat⟩
  refine ⟨g, fun i ↦ ?_, fun t ht ↦ ?_⟩
  · apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).injective
    ext U hU
    rw [sheafOfModulePresheafAddEquiv_map, AddEquiv.apply_symm_apply]
    let P : Fin 1 → CompactOpens X := fun _ ↦ U
    have hPdisj : _root_.Pairwise (Disjoint on P) :=
      fun a b hab ↦ False.elim (hab (Fin.ext (by omega)))
    have hPsup : Finset.univ.sup P = U :=
      le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) (Finset.le_sup (f := P) (Finset.mem_univ 0))
    simpa [P] using sheafOfModuleGluingFun_eq s hscompat (hU.trans (Opens.leSupr W i).le)
      hPdisj (fun _ ↦ le_rfl) hPsup (idx := fun _ ↦ i) (fun _ ↦ hU)
  · apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).injective
    ext U hU
    rw [AddEquiv.apply_symm_apply]
    have hspec := (exists_compactOpens_cover_of_subset_iSup W U hU).choose_spec.choose_spec
    refine (sheafOfModuleSections.sum_partition_eq (sheafOfModulePresheafAddEquiv t) hU
      hspec.1 hspec.2.1 hspec.2.2.2).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htk := congrArg sheafOfModulePresheafAddEquiv (ht (hspec.2.2.1 k).choose)
    exact congrFun (congrArg Subtype.val htk) ⟨_, (hspec.2.2.1 k).choose_spec⟩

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

/-- On objects, `sheafOfModuleFunctor` sends `M` to `sheafOfModule X Λ M`. -/
@[simp]
theorem sheafOfModuleFunctor_obj [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (sheafOfModuleFunctor X Λ).obj M = sheafOfModule X Λ M :=
  (rfl)

/-- On morphisms, `sheafOfModuleFunctor` sends `f` to `sheafOfModuleMap X Λ f`. -/
@[simp]
theorem sheafOfModuleFunctor_map [TotallyDisconnectedSpace X]
    {M N : ModuleCat.{u} (LocallyConstant X Λ)} (f : M ⟶ N) :
    (sheafOfModuleFunctor X Λ).map f = sheafOfModuleMap X Λ f :=
  (rfl)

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

private lemma locallyConstant_smul_sheafOfModule_piece [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ))
    (f : LocallyConstant X Λ) (s : (sheafOfModule X Λ M).presheaf.obj (op ⊤))
    (P : CompactOpens X) {r : Λ} (hr : (P : Set X) ⊆ {x : X | f x = r}) :
    (sheafOfModulePresheafAddEquiv (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M)
        (f • (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M)).symm s))).val
        ⟨P, Set.subset_univ _⟩ =
      f • (sheafOfModulePresheafAddEquiv s).val ⟨P, Set.subset_univ _⟩ := by
  let F := sheafOfModule X Λ M
  let fTop := locallyConstantTopRingEquiv X Λ f
  have hconst : ∀ x : P.toOpens, fTop ⟨x.val, Opens.mem_top x.val⟩ = r := fun x ↦
    (locallyConstantTopRingEquiv_apply X Λ f ⟨x.val, Opens.mem_top x.val⟩).trans (hr x.property)
  have heq := (Sheaf.eq_smul_iff F fTop s (fTop • s)).1 rfl P.toOpens (homOfLE le_top) r hconst
  have hPk : (sheafOfModulePresheafAddEquiv (fTop • s)).val ⟨P, Set.subset_univ _⟩ =
      algebraMap Λ (LocallyConstant X Λ) r •
        (sheafOfModulePresheafAddEquiv s).val ⟨P, Set.subset_univ _⟩ :=
    congrArg (fun z ↦ (sheafOfModulePresheafAddEquiv z).val ⟨P, Set.Subset.rfl⟩) heq
  have hfk : P.charFn Λ * f = LocallyConstant.const X r * P.charFn Λ := by
    ext x
    by_cases hx : x ∈ P
    · have hfx : f x = r := hr hx
      simp [hx, hfx, mul_comm]
    · simp [hx]
  rw [Sheaf.globalSectionsAddEquiv_smul, AddEquiv.apply_symm_apply]
  calc
    (sheafOfModulePresheafAddEquiv (fTop • s)).val ⟨P, Set.subset_univ _⟩
        = algebraMap Λ (LocallyConstant X Λ) r •
            (sheafOfModulePresheafAddEquiv s).val ⟨P, Set.subset_univ _⟩ := hPk
    _ = LocallyConstant.const X r •
        (P.charFn Λ • (sheafOfModulePresheafAddEquiv s).val ⟨P, Set.subset_univ _⟩) := by
      rw [sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv s)
        P (Set.subset_univ _), LocallyConstant.algebraMap_eq_const, Algebra.algebraMap_self_apply]
    _ = (P.charFn Λ * f) • (sheafOfModulePresheafAddEquiv s).val ⟨P, Set.subset_univ _⟩ := by
      rw [← mul_smul, hfk]
    _ = P.charFn Λ • f • (sheafOfModulePresheafAddEquiv s).val ⟨P, Set.subset_univ _⟩ :=
      mul_smul _ _ _
    _ = f • (sheafOfModulePresheafAddEquiv s).val ⟨P, Set.subset_univ _⟩ := by
      rw [← mul_smul, mul_comm, mul_smul,
        sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv s)
          P (Set.subset_univ _)]

private lemma locallyConstant_smul_sheafOfModule_top [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ))
    (f : LocallyConstant X Λ) (s : (sheafOfModule X Λ M).presheaf.obj (op ⊤))
    (U : CompactOpens X) :
    (sheafOfModulePresheafAddEquiv (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M)
        (f • (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M)).symm s))).val
        ⟨U, Set.subset_univ _⟩ =
      f • (sheafOfModulePresheafAddEquiv s).val ⟨U, Set.subset_univ _⟩ := by
  let V : Λ → Opens X := fun r ↦ ⟨{x : X | f x = r}, f.isLocallyConstant.isOpen_fiber r⟩
  have hVcov : (U : Set X) ⊆ ⋃ r : Λ, (V r : Set X) := fun x _ ↦ Set.mem_iUnion.mpr ⟨f x, rfl⟩
  obtain ⟨n, P, hPdisj, hPsub, hPV, hPsup⟩ :=
    CompactOpens.exists_finite_disjoint_cover V U hVcov
  let lhs := sheafOfModulePresheafAddEquiv (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M)
    (f • (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M)).symm s))
  calc
    lhs.val ⟨U, Set.subset_univ _⟩
        = ∑ k : Fin n, lhs.val ⟨P k, Set.subset_univ _⟩ :=
      (sheafOfModuleSections.sum_partition_eq lhs (Set.subset_univ _) hPdisj hPsub hPsup).symm
    _ = ∑ k : Fin n, f • (sheafOfModulePresheafAddEquiv s).val ⟨P k, Set.subset_univ _⟩ :=
      Finset.sum_congr rfl fun k _ ↦ by
        obtain ⟨r, hr⟩ := hPV k
        exact locallyConstant_smul_sheafOfModule_piece M f s (P k) hr
    _ = f • ∑ k : Fin n, (sheafOfModulePresheafAddEquiv s).val ⟨P k, Set.subset_univ _⟩ :=
      Finset.smul_sum.symm
    _ = f • (sheafOfModulePresheafAddEquiv s).val ⟨U, Set.subset_univ _⟩ := by
      rw [sheafOfModuleSections.sum_partition_eq (sheafOfModulePresheafAddEquiv s)
        (Set.subset_univ _) hPdisj hPsub hPsup]

/-- The global sections `F_M(X)` identify `C(X, Λ)`-linearly with the complete part `M^c`. -/
def globalSectionsSheafOfModuleEquiv [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (globalSectionsFunctor X Λ).obj (sheafOfModule X Λ M) ≃ₗ[LocallyConstant X Λ]
      TauCeti.completePart X Λ M where
  toFun s := ⟨fun U ↦ (sheafOfModulePresheafAddEquiv
      (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M) s)).val ⟨U, Set.subset_univ _⟩,
    TauCeti.mem_completePart_iff.mpr fun U V ↦
      sheafOfModuleSections.charFn_smul_apply_eq_inf
        (sheafOfModulePresheafAddEquiv
          (Sheaf.globalSectionsAddEquiv (sheafOfModule X Λ M) s))
        (Set.subset_univ _)⟩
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
    fun {M _} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦
      TauCeti.completePart.ext fun U ↦
        (TauCeti.completePartMap_apply_coe f.hom (globalSectionsSheafOfModuleEquiv M s) U).symm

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

private lemma sheafOfModuleMap_toCompletePart_app_apply [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) (W : Opens X)
    (x : (sheafOfModule X Λ (ModuleCat.of (LocallyConstant X Λ) ↥M)).obj.obj (op W))
    (U : CompactOpens X) (hU : (U : Set X) ⊆ W) :
    ((sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := TauCeti.completePart X Λ M)
      ((sheafOfModuleMap X Λ (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M))).hom.app
        (op W) x)).val ⟨U, hU⟩ : TauCeti.completePart X Λ M) =
      TauCeti.toCompletePart X Λ M ((sheafOfModulePresheafAddEquiv x).val ⟨U, hU⟩) :=
  rfl

private lemma sheafOfModuleToCompletePart_app_injective [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) (U : CompactOpens X) :
    Function.Injective ((sheafOfModuleMap X Λ
      (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M))).hom.app (op U.toOpens)) := by
  intro x y h
  apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).injective
  ext V hV
  have h' := congrArg (fun z ↦ (sheafOfModulePresheafAddEquiv z).val ⟨V, hV⟩) h
  have h1 := TauCeti.completePart.ext_iff.1 h' V
  simp only [sheafOfModuleMap_toCompletePart_app_apply, TauCeti.toCompletePart_apply_coe] at h1
  rwa [sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv x) V hV,
    sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv y) V hV] at h1

private def sheafOfModuleToCompletePartPreimage [TotallyDisconnectedSpace X]
    {M : ModuleCat.{u} (LocallyConstant X Λ)} {U : CompactOpens X}
    (y : (sheafOfModule X Λ
      (ModuleCat.of (LocallyConstant X Λ) (TauCeti.completePart X Λ M))).presheaf.obj
        (op U.toOpens)) :
    {V : CompactOpens X // (V : Set X) ⊆ U.toOpens} → M :=
  fun ⟨V, hV⟩ ↦ ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩ : CompactOpens X → M) V

private lemma sheafOfModuleToCompletePartPreimage_mem [TotallyDisconnectedSpace X]
    {M : ModuleCat.{u} (LocallyConstant X Λ)} {U : CompactOpens X}
    (y : (sheafOfModule X Λ
      (ModuleCat.of (LocallyConstant X Λ) (TauCeti.completePart X Λ M))).presheaf.obj
        (op U.toOpens)) :
    sheafOfModuleToCompletePartPreimage X Λ y ∈ sheafOfModuleSections X Λ M U.toOpens :=
  fun ⟨V, hV⟩ W hW ↦ by
    have hprop := congrArg Subtype.val ((sheafOfModulePresheafAddEquiv y).property ⟨V, hV⟩ W hW)
    have hW' := congrFun hprop W
    simp only [Submodule.coe_smul, Pi.smul_apply] at hW'
    have hyV := TauCeti.charFn_smul_apply_of_le_of_mem_completePart
      ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩).property hW
    calc
      W.charFn Λ • sheafOfModuleToCompletePartPreimage X Λ y ⟨V, hV⟩
          = ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩ : CompactOpens X → M) W := hyV
      _ = W.charFn Λ • ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩ :
            CompactOpens X → M) W :=
        (TauCeti.charFn_smul_apply_self_of_mem_completePart
          ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩).property W).symm
      _ = sheafOfModuleToCompletePartPreimage X Λ y ⟨W, Set.Subset.trans hW hV⟩ := hW'

private lemma sheafOfModuleToCompletePart_app_surjective [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) (U : CompactOpens X) :
    Function.Surjective ((sheafOfModuleMap X Λ
      (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M))).hom.app (op U.toOpens)) := by
  intro y
  let x₀ : (sheafOfModule X Λ (ModuleCat.of (LocallyConstant X Λ) ↥M)).obj.obj
      (op U.toOpens) :=
    (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M)).symm
      ⟨sheafOfModuleToCompletePartPreimage X Λ y,
        sheafOfModuleToCompletePartPreimage_mem X Λ y⟩
  refine ⟨x₀, ?_⟩
  apply (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
    (M := TauCeti.completePart X Λ M)).injective
  ext V hV K
  have hVy := sheafOfModuleSections.charFn_smul_apply (sheafOfModulePresheafAddEquiv y) V hV
  have hKV := TauCeti.completePart.ext_iff.1 hVy K
  simp only [Submodule.coe_smul, Pi.smul_apply] at hKV
  have h1 := TauCeti.mem_completePart_iff.1
    ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩).property V K
  have h2 := TauCeti.mem_completePart_iff.1
    ((sheafOfModulePresheafAddEquiv y).val ⟨V, hV⟩).property K V
  rw [sheafOfModuleMap_toCompletePart_app_apply, TauCeti.toCompletePart_apply_coe]
  simp only [x₀, AddEquiv.apply_symm_apply, sheafOfModuleToCompletePartPreimage]
  exact (h1.trans (by rw [inf_comm, ← h2])).trans hKV

/-- For a locally profinite space `X` and any `C(X, Λ)`-module `M`, the canonical map
`M → M^c` induces an isomorphism of sheaves `F_M ≅ F_{M^c}`. -/
def sheafOfModuleToCompletePartIso [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    sheafOfModule X Λ M ≅
      sheafOfModule X Λ (ModuleCat.of (LocallyConstant X Λ) (TauCeti.completePart X Λ M)) :=
  have : IsIso (sheafOfModuleMap X Λ (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M))) :=
    TopCat.Sheaf.isIso_iff_isIso_basis (B := CompactOpens.toOpens (α := X))
      CompactOpens.isBasis_range_toOpens_of_locallyCompactSpace fun U ↦
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨sheafOfModuleToCompletePart_app_injective X Λ M U,
          sheafOfModuleToCompletePart_app_surjective X Λ M U⟩
  asIso (sheafOfModuleMap X Λ (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M)))

@[simp]
theorem sheafOfModuleToCompletePartIso_hom [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (sheafOfModuleToCompletePartIso X Λ M).hom =
      sheafOfModuleMap X Λ (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M)) :=
  (rfl)

end SheafOfModule

end TopCat
