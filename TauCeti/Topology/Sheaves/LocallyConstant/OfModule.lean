/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Topology.Sets.CompactOpens
public import TauCeti.Topology.Sheaves.LocallyConstant.GlobalSections

/-!
# The sheaf attached to a module over locally constant functions

Let `X` be a Hausdorff space whose compact open subsets form a basis (a locally profinite set),
`Λ` a commutative ring and `M` a module over the ring `C(X, Λ) = LocallyConstant X Λ`. For a
compact open `W`, multiplication by the idempotent `1_W` projects `M` onto `1_W·M`. This file
builds the sheaf `F_M` of `Λ`-modules on `X` with `F_M(W) = 1_W·M` for compact open `W` and with
restriction from `W` to a compact open `V ⊆ W` given by multiplication by `1_V`.

A section of `F_M` over an arbitrary open `U` is a compatible family of vectors over the compact
opens inside `U` (`TauCeti.compactOpensSections`): a family `x` with `1_V • x W = x (W ∩ V)` for
all compact opens `W ⊆ U` and `V`. Over a compact open `W` such a family is determined by its
value at `W`, an arbitrary vector of `1_W·M` (`TauCeti.compactOpensSectionsEquivCharFnRange`).
Over the whole space it is a point of the complete part `M^c = lim_W 1_W·M`
(`TauCeti.compactOpensSectionsTopEquiv`).

The sheaf property rests on gluing two vectors over compact opens `A` and `B` that agree over
`A ∩ B` (`TauCeti.exists_charFn_smul_eq_and_charFn_smul_eq`), together with compactness: every
compact open inside a union of opens is a finite union of compact opens inside the members.

The construction is functorial in `M` (`TauCeti.compactOpensSheafFunctor`). On the sections of
`F_M`, the action of `C(X, Λ)` that every sheaf of `Λ`-modules carries
(`TopCat.Sheaf.instModuleLocallyConstant`) is the action on families of vectors
(`TauCeti.compactOpensSheaf_smul`), so the global sections of `F_M` are `M^c` as a
`C(X, Λ)`-module (`TauCeti.globalSectionsCompactOpensSheafIso`), naturally in `M`
(`TauCeti.compactOpensSheafFunctorCompGlobalSectionsIso`).

## Main definitions

* `TauCeti.compactOpensSections X Λ M U`: the compatible families over the compact opens in `U`.
* `TauCeti.compactOpensSheaf X Λ M`: the sheaf `F_M` of `Λ`-modules on `X`.
* `TauCeti.compactOpensSheafFunctor X Λ`: the functor `M ↦ F_M`.
* `TauCeti.compactOpensSectionsEquivCharFnRange`: `F_M(W) ≅ 1_W·M` for a compact open `W`, under
  which restriction to a compact open `V ⊆ W` is multiplication by `1_V`
  (`TauCeti.compactOpensSectionsEquivCharFnRange_restrict`).
* `TauCeti.compactOpensSheafSectionsEquiv`: the sections of `F_M`, with the action of `C(X, Λ)`
  they carry as sections of a sheaf of `Λ`-modules, are the compatible families.
* `TauCeti.globalSectionsCompactOpensSheafIso`: `F_M(X) ≅ M^c` as `C(X, Λ)`-modules.
* `TauCeti.compactOpensSheafFunctorCompGlobalSectionsIso`: the global sections of `M ↦ F_M` are
  the complete part functor `M ↦ M^c`.

## Main results

* `TauCeti.isSheaf_compactOpensPresheaf`: compatible families over compact opens glue.
* `TauCeti.compactOpensSheaf_smul`: the two actions of `C(X, Λ)` on sections agree.

## References

* David Hansen, Tasho Kaletha and Jared Weinstein, *On the Kottwitz conjecture for local shtuka
  spaces*, Forum of Mathematics, Pi 10 (2022), Appendix B.2, Lemma B.2.5 (the sheaf `F_M` of a
  smooth or complete module, with `F_M(U) = 1_U·M` for compact open `U` and `F_M(X) = M^c`).
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

namespace TauCeti

variable {X : TopCat.{u}} [T2Space X]

/-! ### Compatible families over compact opens -/

section Sections

variable (X) (Λ : Type*) [CommRing Λ] (M : Type*) [AddCommGroup M]
  [Module (LocallyConstant X Λ) M]

/-- The sections over an open `U` of the sheaf attached to a `C(X, Λ)`-module `M`: the families
`x` of vectors indexed by the compact opens `W ⊆ U` with `1_V • x W = x (W ∩ V)` for every
compact open `V`. For `V = W` this says that `x W` lies in `1_W·M`, and for `V ⊆ W` it says that
`x` is compatible with multiplication by `1_V`. -/
def compactOpensSections (U : Opens X) :
    Submodule (LocallyConstant X Λ) ({W : CompactOpens X // (W : Set X) ⊆ U} → M) where
  carrier := {x | ∀ W V, V.charFn Λ • x W = x ⟨W.val ⊓ V, fun _ hy ↦ W.property hy.1⟩}
  add_mem' hx hy W V := by simp [hx W V, hy W V]
  zero_mem' W V := by simp
  smul_mem' c x hx W V := by
    simp only [Pi.smul_apply]
    rw [← hx W V, smul_comm]

variable {X Λ M}

theorem mem_compactOpensSections_iff {U : Opens X}
    {x : {W : CompactOpens X // (W : Set X) ⊆ U} → M} :
    x ∈ compactOpensSections X Λ M U ↔
      ∀ W V, V.charFn Λ • x W = x ⟨W.val ⊓ V, fun _ hy ↦ W.property hy.1⟩ :=
  Iff.rfl

namespace compactOpensSections

variable {U : Opens X}

/-- Two sections are equal when all their coordinates are. -/
@[ext]
theorem ext {x y : compactOpensSections X Λ M U} (h : ∀ W, x.val W = y.val W) : x = y :=
  Subtype.ext (funext h)

/-- The coordinate of a section at `W` lies in `1_W·M`. -/
@[simp]
theorem charFn_smul_apply_self (x : compactOpensSections X Λ M U)
    (W : {W : CompactOpens X // (W : Set X) ⊆ U}) : W.val.charFn Λ • x.val W = x.val W := by
  rw [x.property W W.val]
  exact congrArg x.val (Subtype.ext (inf_idem _))

/-- The coordinates of a section are compatible with multiplication by `1_V` for `V ⊆ W`. -/
theorem charFn_smul_apply_of_le (x : compactOpensSections X Λ M U)
    {W V : {W : CompactOpens X // (W : Set X) ⊆ U}} (h : V.val ≤ W.val) :
    V.val.charFn Λ • x.val W = x.val V := by
  rw [x.property W V.val]
  exact congrArg x.val (Subtype.ext (inf_eq_right.2 h))

/-- A section is determined by its coordinates at the compact opens that lie in some member of a
cover of `U`. -/
theorem ext_of_cover [PrespectralSpace X] {ι : Type*} {U' : ι → Opens X} (hU : U ≤ iSup U')
    {x y : compactOpensSections X Λ M U}
    (h : ∀ (W : {W : CompactOpens X // (W : Set X) ⊆ U}) (i : ι), (W.val : Set X) ⊆ U' i →
      x.val W = y.val W) : x = y := by
  ext W
  refine eq_of_forall_charFn_smul_eq
    (fun _ hz ↦ CompactOpens.exists_le_and_subset_of_mem_iSup (fun _ hy ↦ hU (W.property hy)) hz)
    (charFn_smul_apply_self x W) (charFn_smul_apply_self y W) ?_
  rintro V ⟨hVW, i, hVU⟩
  let V' : {W : CompactOpens X // (W : Set X) ⊆ U} := ⟨V, fun _ hz ↦ W.property (hVW hz)⟩
  rw [charFn_smul_apply_of_le x (V := V') hVW, charFn_smul_apply_of_le y (V := V') hVW,
    h V' i hVU]

/-- Restriction of sections from `U` to an open `U' ⊆ U`. -/
def restrict {U' : Opens X} (h : U' ≤ U) :
    compactOpensSections X Λ M U →ₗ[LocallyConstant X Λ] compactOpensSections X Λ M U' where
  toFun x := ⟨fun W ↦ x.val ⟨W.val, W.property.trans h⟩,
    fun W V ↦ x.property ⟨W.val, W.property.trans h⟩ V⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrict_apply {U' : Opens X} (h : U' ≤ U) (x : compactOpensSections X Λ M U)
    (W : {W : CompactOpens X // (W : Set X) ⊆ U'}) :
    (restrict h x).val W = x.val ⟨W.val, W.property.trans h⟩ :=
  (rfl)

@[simp]
theorem restrict_id (x : compactOpensSections X Λ M U) : restrict le_rfl x = x :=
  (rfl)

@[simp]
theorem restrict_restrict {U' U'' : Opens X} (h : U' ≤ U) (h' : U'' ≤ U')
    (x : compactOpensSections X Λ M U) : restrict h' (restrict h x) = restrict (h'.trans h) x :=
  (rfl)

/-- A locally constant function that is constant on `U` acts on sections over `U` as the constant
function with the same value. -/
theorem smul_eq_const_smul {f : LocallyConstant X Λ} {r : Λ} (hf : ∀ x ∈ U, f x = r)
    (x : compactOpensSections X Λ M U) : f • x = LocallyConstant.const X r • x := by
  ext W
  simp only [SetLike.val_smul, Pi.smul_apply]
  have hW : f * W.val.charFn Λ = LocallyConstant.const X r * W.val.charFn Λ := by
    ext y
    by_cases hy : y ∈ W.val
    · simp [CompactOpens.charFn_apply_of_mem hy, hf y (W.property hy)]
    · simp [CompactOpens.charFn_apply_of_notMem hy]
  rw [← charFn_smul_apply_self x W, smul_smul, smul_smul, hW]

variable {N : Type*} [AddCommGroup N] [Module (LocallyConstant X Λ) N]

variable (U) in
/-- A linear map `f : M → N` acts on sections by applying `f` to each coordinate. -/
def map (f : M →ₗ[LocallyConstant X Λ] N) :
    compactOpensSections X Λ M U →ₗ[LocallyConstant X Λ] compactOpensSections X Λ N U :=
  LinearMap.restrict (LinearMap.compLeft f _) fun x hx W V ↦ by
    simp only [LinearMap.compLeft_apply, Function.comp_apply, ← map_smul, hx W V]

@[simp]
theorem map_apply (f : M →ₗ[LocallyConstant X Λ] N) (x : compactOpensSections X Λ M U)
    (W : {W : CompactOpens X // (W : Set X) ⊆ U}) : (map U f x).val W = f (x.val W) :=
  (rfl)

@[simp]
theorem map_id : map U (LinearMap.id : M →ₗ[LocallyConstant X Λ] M) = LinearMap.id :=
  (rfl)

theorem map_comp {P : Type*} [AddCommGroup P] [Module (LocallyConstant X Λ) P]
    (g : N →ₗ[LocallyConstant X Λ] P) (f : M →ₗ[LocallyConstant X Λ] N) :
    map U (g ∘ₗ f) = map U g ∘ₗ map U f :=
  (rfl)

theorem restrict_map {U' : Opens X} (h : U' ≤ U) (f : M →ₗ[LocallyConstant X Λ] N)
    (x : compactOpensSections X Λ M U) : restrict h (map U f x) = map U' f (restrict h x) :=
  (rfl)

end compactOpensSections

/-! ### Sections over a compact open and over the whole space -/

/-- Over a compact open `W`, a section is determined by its value at `W`, which can be any vector
of `1_W·M`: the sections over `W` are `1_W·M`. -/
def compactOpensSectionsEquivCharFnRange (W : CompactOpens X) :
    compactOpensSections X Λ M W.toOpens ≃ₗ[LocallyConstant X Λ]
      LinearMap.range (LinearMap.lsmul (LocallyConstant X Λ) M (W.charFn Λ)) where
  toFun x := ⟨x.val ⟨W, subset_rfl⟩,
    ⟨_, compactOpensSections.charFn_smul_apply_self x ⟨W, subset_rfl⟩⟩⟩
  invFun m := ⟨fun V ↦ V.val.charFn Λ • (m : M), fun V V' ↦ by
    simp only [smul_smul, mul_comm, CompactOpens.charFn_inf]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := compactOpensSections.ext fun V ↦
    compactOpensSections.charFn_smul_apply_of_le x (W := ⟨W, subset_rfl⟩) V.property
  right_inv m := by
    obtain ⟨n, hn⟩ := m.property
    refine Subtype.ext ?_
    simp only [← hn, LinearMap.lsmul_apply, smul_smul,
      (CompactOpens.isIdempotentElem_charFn Λ W).eq]

@[simp]
theorem compactOpensSectionsEquivCharFnRange_apply_coe (W : CompactOpens X)
    (x : compactOpensSections X Λ M W.toOpens) :
    (compactOpensSectionsEquivCharFnRange W x : M) = x.val ⟨W, subset_rfl⟩ :=
  (rfl)

@[simp]
theorem compactOpensSectionsEquivCharFnRange_symm_apply_coe (W : CompactOpens X)
    (m : LinearMap.range (LinearMap.lsmul (LocallyConstant X Λ) M (W.charFn Λ)))
    (V : {V : CompactOpens X // (V : Set X) ⊆ W.toOpens}) :
    ((compactOpensSectionsEquivCharFnRange W).symm m).val V = V.val.charFn Λ • (m : M) :=
  (rfl)

/-- Under the identification of sections over compact opens with `1_W·M`, restriction from `W` to
a compact open `V ⊆ W` is multiplication by `1_V`. -/
theorem compactOpensSectionsEquivCharFnRange_restrict {V W : CompactOpens X} (h : V ≤ W)
    (x : compactOpensSections X Λ M W.toOpens) :
    (compactOpensSectionsEquivCharFnRange V (compactOpensSections.restrict (U' := V.toOpens)
      (fun _ hy ↦ h hy) x) : M) = V.charFn Λ • (compactOpensSectionsEquivCharFnRange W x : M) :=
  (compactOpensSections.charFn_smul_apply_of_le x (W := ⟨W, subset_rfl⟩) (V := ⟨V, h⟩) h).symm

/-- The sections over the whole space are the points of the complete part
`M^c = lim_W 1_W·M`. -/
def compactOpensSectionsTopEquiv :
    compactOpensSections X Λ M ⊤ ≃ₗ[LocallyConstant X Λ] completePart X Λ M where
  toFun x := ⟨fun W ↦ x.val ⟨W, Set.subset_univ _⟩,
    mem_completePart_iff.2 fun W V ↦ x.property ⟨W, Set.subset_univ _⟩ V⟩
  invFun x := ⟨fun W ↦ x.val W.val, fun W V ↦ mem_completePart_iff.1 x.property W.val V⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem compactOpensSectionsTopEquiv_apply_coe (x : compactOpensSections X Λ M ⊤)
    (W : CompactOpens X) :
    (compactOpensSectionsTopEquiv x).val W = x.val ⟨W, Set.subset_univ _⟩ :=
  (rfl)

@[simp]
theorem compactOpensSectionsTopEquiv_symm_apply_coe (x : completePart X Λ M)
    (W : {W : CompactOpens X // (W : Set X) ⊆ (⊤ : Opens X)}) :
    (compactOpensSectionsTopEquiv.symm x).val W = x.val W.val :=
  (rfl)

/-- The identification of global sections with the complete part is natural in the module. -/
theorem compactOpensSectionsTopEquiv_map {N : Type*} [AddCommGroup N]
    [Module (LocallyConstant X Λ) N] (f : M →ₗ[LocallyConstant X Λ] N)
    (x : compactOpensSections X Λ M ⊤) :
    compactOpensSectionsTopEquiv (compactOpensSections.map ⊤ f x) =
      completePartMap X Λ f (compactOpensSectionsTopEquiv x) :=
  completePart.ext fun _ ↦ by simp

end Sections

/-! ### The sheaf condition -/

section Glue

variable {Λ : Type*} [CommRing Λ] {M : Type*} [AddCommGroup M] [Module (LocallyConstant X Λ) M]
  {ι : Type*} {U : ι → Opens X} {s : ∀ i, compactOpensSections X Λ M (U i)}

/-- A vector `m` glues the family `s` over the compact open `W` if `m` lies in `1_W·M` and
`1_V • m` is the coordinate of `s i` at `V` for every compact open `V ⊆ W` inside `U i`. -/
private def IsGlued (s : ∀ i, compactOpensSections X Λ M (U i)) (W : CompactOpens X) (m : M) :
    Prop :=
  W.charFn Λ • m = m ∧ ∀ i (V : CompactOpens X) (hV : (V : Set X) ⊆ U i), V ≤ W →
    V.charFn Λ • m = (s i).val ⟨V, hV⟩

/-- A gluing over `W` acts through `1_V` as the coordinate at `V ∩ W`, for any compact open `V`
inside a member of the cover. -/
private theorem IsGlued.charFn_smul {W : CompactOpens X} {m : M} (hm : IsGlued s W m) {i : ι}
    {V : CompactOpens X} (hV : (V : Set X) ⊆ U i) :
    V.charFn Λ • m = (s i).val ⟨V ⊓ W, fun _ hx ↦ hV hx.1⟩ := by
  rw [← hm.2 i (V ⊓ W) (fun _ hx ↦ hV hx.1) inf_le_right, CompactOpens.charFn_inf, mul_smul,
    hm.1]

/-- Gluings over a compact open `A` inside a member of the cover and over a compact open `B`
glue to a gluing over `A ∪ B`. -/
private theorem IsGlued.exists_sup {A B : CompactOpens X} {a b : M} {i₀ : ι}
    (hA : (A : Set X) ⊆ U i₀) (ha : IsGlued s A a) (hb : IsGlued s B b) :
    ∃ c, IsGlued s (A ⊔ B) c := by
  have hab : B.charFn Λ • a = A.charFn Λ • b := by
    have h₁ : B.charFn Λ • a = (A ⊓ B).charFn Λ • a := by
      rw [CompactOpens.charFn_inf, mul_smul, smul_comm, ha.1]
    have h₂ : A.charFn Λ • b = (A ⊓ B).charFn Λ • b := by
      rw [CompactOpens.charFn_inf, mul_smul, hb.1]
    rw [h₁, h₂, ha.2 i₀ (A ⊓ B) (fun _ hx ↦ hA hx.1) inf_le_left,
      hb.2 i₀ (A ⊓ B) (fun _ hx ↦ hA hx.1) inf_le_right]
  obtain ⟨c, hc, hcA, hcB⟩ := exists_charFn_smul_eq_and_charFn_smul_eq ha.1 hb.1 hab
  refine ⟨c, hc, fun i V hV hVW ↦ ?_⟩
  -- The difference of the two sides is supported on `V = (V ∩ A) ∪ (V ∩ B)` and is killed by
  -- `1_(V ∩ A)` and by `1_(V ∩ B)`.
  have hpiece {C : CompactOpens X} {c' : M} (hcC : C.charFn Λ • c = c') (hgC : IsGlued s C c') :
      (V ⊓ C).charFn Λ • (V.charFn Λ • c - (s i).val ⟨V, hV⟩) = 0 := by
    have hVC : (V ⊓ C).charFn Λ * V.charFn Λ = V.charFn Λ * C.charFn Λ := by
      rw [CompactOpens.charFn_inf, mul_right_comm, (CompactOpens.isIdempotentElem_charFn Λ V).eq]
    rw [smul_sub, smul_smul, hVC, mul_smul, hcC, hgC.charFn_smul hV,
      compactOpensSections.charFn_smul_apply_of_le (s i) (V := ⟨V ⊓ C, fun _ hx ↦ hV hx.1⟩)
        inf_le_left, sub_self]
  have hd : V.charFn Λ • (V.charFn Λ • c - (s i).val ⟨V, hV⟩) =
      V.charFn Λ • c - (s i).val ⟨V, hV⟩ := by
    rw [smul_sub, smul_smul, (CompactOpens.isIdempotentElem_charFn Λ V).eq,
      compactOpensSections.charFn_smul_apply_self (s i) ⟨V, hV⟩]
  have hcover : (V ⊓ A) ⊔ (V ⊓ B) = V := by rw [← inf_sup_left, inf_eq_left.2 hVW]
  have h := charFn_sup_smul_eq_zero (hpiece hcA ha) (hpiece hcB hb)
  rw [hcover, hd] at h
  exact sub_eq_zero.1 h

variable (hs : ∀ i j (W : CompactOpens X) (hi : (W : Set X) ⊆ U i) (hj : (W : Set X) ⊆ U j),
  (s i).val ⟨W, hi⟩ = (s j).val ⟨W, hj⟩)
include hs

/-- Over a compact open inside one member of the cover, the coordinate of that member's section
glues the family. -/
private theorem isGlued_apply {i : ι} {W : CompactOpens X} (hW : (W : Set X) ⊆ U i) :
    IsGlued s W ((s i).val ⟨W, hW⟩) :=
  ⟨compactOpensSections.charFn_smul_apply_self (s i) ⟨W, hW⟩, fun j V hV hVW ↦
    (compactOpensSections.charFn_smul_apply_of_le (s i) (V := ⟨V, fun _ hx ↦ hW (hVW hx)⟩)
      hVW).trans (hs i j V _ hV)⟩

/-- Every finite union of compact opens, each inside some member of the cover, carries a gluing
of the family. -/
private theorem exists_isGlued_finsetSup {κ : Type*} (t : Finset κ) {f : κ → CompactOpens X}
    (hf : ∀ k, ∃ i, (f k : Set X) ⊆ U i) : ∃ m, IsGlued s (t.sup f) m := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, fun i V hV hV' ↦ ?_⟩
    rw [Finset.sup_empty, le_bot_iff] at hV'
    subst hV'
    rw [← compactOpensSections.charFn_smul_apply_self (s i) ⟨⊥, hV⟩]
    simp
  | insert a t _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨i, hi⟩ := hf a
    rw [Finset.sup_insert]
    exact (isGlued_apply hs hi).exists_sup hi hm

variable [PrespectralSpace X]

/-- Every compact open inside the union of the cover carries a gluing of the family. -/
private theorem exists_isGlued {W : CompactOpens X} (hW : (W : Set X) ⊆ (iSup U : Opens X)) :
    ∃ m, IsGlued s W m := by
  obtain ⟨t, ht⟩ := CompactOpens.exists_finset_le_sup_of_forall_mem fun _ hx ↦
    CompactOpens.exists_le_and_subset_of_mem_iSup hW hx
  have hsup : t.sup Subtype.val = W := le_antisymm (Finset.sup_le fun V _ ↦ V.property.1) ht
  rw [← hsup]
  exact exists_isGlued_finsetSup hs t fun V ↦ V.property.2

omit hs in
/-- A gluing over a compact open inside the union of the cover is unique. -/
private theorem IsGlued.unique {W : CompactOpens X} (hW : (W : Set X) ⊆ (iSup U : Opens X))
    {m m' : M} (hm : IsGlued s W m) (hm' : IsGlued s W m') : m = m' :=
  eq_of_forall_charFn_smul_eq (fun _ hx ↦ CompactOpens.exists_le_and_subset_of_mem_iSup hW hx)
    hm.1 hm'.1 fun V ⟨hVW, i, hVU⟩ ↦ by rw [hm.2 i V hVU hVW, hm'.2 i V hVU hVW]

/-- A family of sections over a cover that agree at every compact open inside two members glues
to a section over the union. -/
theorem compactOpensSections.exists_restrict_eq :
    ∃ x : compactOpensSections X Λ M (iSup U), ∀ i, restrict (le_iSup U i) x = s i := by
  choose m hm using fun W : {W : CompactOpens X // (W : Set X) ⊆ (iSup U : Opens X)} ↦
    exists_isGlued hs W.property
  refine ⟨⟨m, fun W V ↦ IsGlued.unique (s := s) (W := W.val ⊓ V) (fun _ hx ↦ W.property hx.1)
    ⟨?_, fun i V' hV' hV'W ↦ ?_⟩ (hm ⟨W.val ⊓ V, fun _ hx ↦ W.property hx.1⟩)⟩,
    fun i ↦ compactOpensSections.ext fun W ↦ IsGlued.unique (W.property.trans (le_iSup U i))
      (hm ⟨W.val, W.property.trans (le_iSup U i)⟩) (isGlued_apply hs W.property)⟩
  · rw [smul_smul, CompactOpens.charFn_inf, mul_assoc,
      (CompactOpens.isIdempotentElem_charFn Λ V).eq, mul_comm, mul_smul, (hm W).1]
  · rw [smul_smul, CompactOpens.charFn_mul_charFn_of_le Λ (hV'W.trans inf_le_right)]
    exact (hm W).2 i V' hV' (hV'W.trans inf_le_left)

end Glue

/-! ### The sheaf -/

section Sheaf

variable (X) (Λ : Type u) [CommRing Λ] (M : Type u) [AddCommGroup M]
  [Module (LocallyConstant X Λ) M]

/-- The presheaf `U ↦ compactOpensSections X Λ M U` of `C(X, Λ)`-modules, with restriction of
families as restriction maps. The definition is exposed so that its sections can be used directly
as compatible families. -/
@[expose] def compactOpensPresheaf : X.Presheaf (ModuleCat.{u} (LocallyConstant X Λ)) where
  obj U := ModuleCat.of _ (compactOpensSections X Λ M U.unop)
  map i := ModuleCat.ofHom (compactOpensSections.restrict i.unop.le)

@[simp]
theorem compactOpensPresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (x : (compactOpensPresheaf X Λ M).obj U) :
    (compactOpensPresheaf X Λ M).map i x = compactOpensSections.restrict i.unop.le x :=
  (rfl)

/-- Compatible families over compact opens glue: `compactOpensPresheaf X Λ M` is a sheaf. -/
theorem isSheaf_compactOpensPresheaf [PrespectralSpace X] :
    (compactOpensPresheaf X Λ M).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  simp only [TopCat.Presheaf.IsCompatible, compactOpensPresheaf_map_apply] at hs
  obtain ⟨x, hx⟩ := compactOpensSections.exists_restrict_eq (s := s) fun i j W hi hj ↦
    (compactOpensSections.restrict_apply inf_le_left (s i) ⟨W, fun _ hx ↦ ⟨hi hx, hj hx⟩⟩).symm
      |>.trans ((congrArg (fun y ↦ y.val ⟨W, fun _ hx ↦ ⟨hi hx, hj hx⟩⟩) (hs i j)).trans
        (compactOpensSections.restrict_apply inf_le_right (s j) _))
  refine ⟨x, hx, fun y hy ↦ compactOpensSections.ext_of_cover le_rfl fun W i hWi ↦ ?_⟩
  simp only [TopCat.Presheaf.IsGluing, compactOpensPresheaf_map_apply] at hy
  exact (compactOpensSections.restrict_apply (le_iSup U i) y ⟨W, hWi⟩).symm.trans
    ((congrArg (fun z ↦ z.val ⟨W, hWi⟩) ((hy i).trans (hx i).symm)).trans
      (compactOpensSections.restrict_apply (le_iSup U i) x ⟨W, hWi⟩))

variable [PrespectralSpace X]

/-- The sheaf `F_M` of `Λ`-modules attached to a `C(X, Λ)`-module `M`. Its sections over an open
`U` are the compatible families `compactOpensSections X Λ M U` over the compact opens inside `U`,
restriction restricts families, and `Λ` acts through the constant functions. The definition is
exposed so that its sections can be used directly as compatible families. -/
@[expose] def compactOpensSheaf : X.Sheaf (ModuleCat.{u} Λ) :=
  (sheafCompose (Opens.grothendieckTopology X)
    (ModuleCat.restrictScalars.{u} (LocallyConstant.constRingHom : Λ →+* LocallyConstant X Λ))).obj
    ⟨compactOpensPresheaf X Λ M, isSheaf_compactOpensPresheaf X Λ M⟩

@[simp]
theorem compactOpensSheaf_presheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (x : compactOpensSections X Λ M U.unop) :
    (compactOpensSheaf X Λ M).presheaf.map i x = compactOpensSections.restrict i.unop.le x :=
  (rfl)

/-- A scalar `r : Λ` acts on the sections of `F_M` as the constant function `r`. -/
theorem compactOpensSheaf_smul_eq_const_smul {U : Opens X} (r : Λ)
    (x : compactOpensSections X Λ M U) :
    @HSMul.hSMul Λ ((compactOpensSheaf X Λ M).presheaf.obj (op U)) _ _ r x =
      LocallyConstant.const X r • x :=
  (rfl)

variable {X Λ M} in
/-- The action of a global locally constant function on the sections of `F_M`, which every sheaf
of `Λ`-modules carries (`TopCat.Sheaf.instModuleLocallyConstant`), is its action on compatible
families of vectors. -/
theorem compactOpensSheaf_smul {U : Opens X} (f : LocallyConstant X Λ)
    (x : compactOpensSections X Λ M U) :
    @HSMul.hSMul (LocallyConstant U Λ) ((compactOpensSheaf X Λ M).presheaf.obj (op U)) _ _
        (f.comap ⟨Subtype.val, continuous_subtypeVal⟩) x = f • x := by
  refine (((compactOpensSheaf X Λ M).eq_smul_iff (f.comap ⟨Subtype.val, continuous_subtypeVal⟩) x
    (f • x)).2 fun V i r hr ↦ ?_).symm
  rw [compactOpensSheaf_presheaf_map_apply, compactOpensSheaf_presheaf_map_apply,
    compactOpensSheaf_smul_eq_const_smul, map_smul]
  exact compactOpensSections.smul_eq_const_smul (fun y hy ↦ hr ⟨y, hy⟩) _

/-- The sections of `F_M` over `U`, as a module over `C(X, Λ)` through the action that every sheaf
of `Λ`-modules carries, are the compatible families over the compact opens inside `U`. -/
def compactOpensSheafSectionsEquiv (U : Opens X) :
    (compactOpensSheaf X Λ M).sectionsLocallyConstantModule U ≃ₗ[LocallyConstant X Λ]
      compactOpensSections X Λ M U where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' f x := compactOpensSheaf_smul f x
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem compactOpensSheafSectionsEquiv_apply (U : Opens X) (x : compactOpensSections X Λ M U) :
    compactOpensSheafSectionsEquiv X Λ M U x = x :=
  (rfl)

@[simp]
theorem compactOpensSheafSectionsEquiv_symm_apply (U : Opens X)
    (x : compactOpensSections X Λ M U) : (compactOpensSheafSectionsEquiv X Λ M U).symm x = x :=
  (rfl)

/-- The global sections of `F_M`, with their action of `C(X, Λ)`, are the complete part
`M^c = lim_W 1_W·M`. -/
def globalSectionsCompactOpensSheafIso :
    (TopCat.Sheaf.globalSectionsLocallyConstant X Λ).obj (compactOpensSheaf X Λ M) ≅
      ModuleCat.of (LocallyConstant X Λ) (completePart X Λ M) :=
  ((compactOpensSheafSectionsEquiv X Λ M ⊤).trans compactOpensSectionsTopEquiv).toModuleIso

@[simp]
theorem globalSectionsCompactOpensSheafIso_hom_apply_coe (x : compactOpensSections X Λ M ⊤)
    (W : CompactOpens X) :
    ((globalSectionsCompactOpensSheafIso X Λ M).hom x).val W = x.val ⟨W, Set.subset_univ _⟩ :=
  (rfl)

@[simp]
theorem globalSectionsCompactOpensSheafIso_inv_apply_coe (x : completePart X Λ M)
    (W : {W : CompactOpens X // (W : Set X) ⊆ (⊤ : Opens X)}) :
    (((globalSectionsCompactOpensSheafIso X Λ M).inv x : compactOpensSections X Λ M ⊤)).val W =
      x.val W.val :=
  (rfl)

/-- The sheaf `F_M` as a functor of the `C(X, Λ)`-module `M`: a linear map acts on sections by
applying it to each coordinate. -/
@[expose] def compactOpensSheafFunctor :
    ModuleCat.{u} (LocallyConstant X Λ) ⥤ X.Sheaf (ModuleCat.{u} Λ) where
  obj M := compactOpensSheaf X Λ M
  map f := (sheafCompose (Opens.grothendieckTopology X)
    (ModuleCat.restrictScalars.{u} (LocallyConstant.constRingHom : Λ →+* LocallyConstant X Λ))).map
    ⟨{ app U := ModuleCat.ofHom (compactOpensSections.map U.unop f.hom) }⟩

@[simp]
theorem compactOpensSheafFunctor_obj (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (compactOpensSheafFunctor X Λ).obj M = compactOpensSheaf X Λ M :=
  (rfl)

@[simp]
theorem compactOpensSheafFunctor_map_hom_app_apply {M N : ModuleCat.{u} (LocallyConstant X Λ)}
    (f : M ⟶ N) (U : (Opens X)ᵒᵖ) (x : compactOpensSections X Λ M U.unop) :
    ((compactOpensSheafFunctor X Λ).map f).hom.app U x = compactOpensSections.map U.unop f.hom x :=
  (rfl)

/-- The sheaf map `F_M → F_N` induced by `f : M ⟶ N` applies `f` to each coordinate. -/
theorem compactOpensSheafFunctor_map_hom_app_apply_coe {M N : ModuleCat.{u} (LocallyConstant X Λ)}
    (f : M ⟶ N) (U : (Opens X)ᵒᵖ) (x : compactOpensSections X Λ M U.unop)
    (W : {W : CompactOpens X // (W : Set X) ⊆ U.unop}) :
    (((compactOpensSheafFunctor X Λ).map f).hom.app U x : compactOpensSections X Λ N U.unop).val W =
      f.hom (x.val W) :=
  (rfl)

/-- The identification `F_M(X) ≅ M^c` of `globalSectionsCompactOpensSheafIso` is natural in `M`:
the global sections of `M ↦ F_M`, with their action of `C(X, Λ)`, are the complete part functor. -/
def compactOpensSheafFunctorCompGlobalSectionsIso :
    compactOpensSheafFunctor X Λ ⋙ TopCat.Sheaf.globalSectionsLocallyConstant X Λ ≅
      completePartFunctor X Λ :=
  NatIso.ofComponents (fun M ↦ globalSectionsCompactOpensSheafIso X Λ M) fun f ↦ by
    ext x
    -- Intended defeq: `globalSectionsLocallyConstant`, `sheafCompose` with `restrictScalars`,
    -- `compactOpensSheafSectionsEquiv` and `toModuleIso` leave the underlying families unchanged,
    -- so the square is `compactOpensSectionsTopEquiv_map`. Their simp lemmas state the section
    -- with different (only definitionally equal) carriers, so they cannot rewrite this goal.
    exact compactOpensSectionsTopEquiv_map f.hom x

@[simp]
theorem compactOpensSheafFunctorCompGlobalSectionsIso_hom_app
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (compactOpensSheafFunctorCompGlobalSectionsIso X Λ).hom.app M =
      (globalSectionsCompactOpensSheafIso X Λ M).hom :=
  (rfl)

@[simp]
theorem compactOpensSheafFunctorCompGlobalSectionsIso_inv_app
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (compactOpensSheafFunctorCompGlobalSectionsIso X Λ).inv.app M =
      (globalSectionsCompactOpensSheafIso X Λ M).inv :=
  (rfl)

end Sheaf

end TauCeti
