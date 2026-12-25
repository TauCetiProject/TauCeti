/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.Topology.Sheaves.Constructible.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Finite colimits of constructible sheaves

Let `Λ` be a ring and `X` a quasi-compact and quasi-separated space with a basis of quasi-compact
open sets, for example a spectral space. The constructible sheaves of `Λ`-modules on `X` are closed
under finite colimits. The ring need not be noetherian: a morphism between constant sheaves with
finitely generated source is locally given by a homomorphism of modules, so a morphism of
constructible sheaves is constant on the members of a finite stratification.

## Main results

* `TopCat.Sheaf.IsConstructible.biprod`: the direct sum of two constructible sheaves on a
  quasi-compact and quasi-separated space is constructible.
* `TopCat.Sheaf.IsConstructible.cokernel`: on a quasi-compact and quasi-separated space with a
  basis of quasi-compact open sets, the cokernel of a morphism of constructible sheaves is
  constructible.
* `TopCat.Sheaf.isClosedUnderFiniteColimits_isConstructible`: on such a space, constructible
  sheaves are closed under finite colimits.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Remark 20.3 and Lemma 20.4.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite

universe u

namespace TopCat.Sheaf

variable {Λ : Type u} [Ring Λ] {X T Y : TopCat.{u}}

-- The five abbreviations of this file only shorten statements; rewriting must see through them.
private noncomputable abbrev cst (T : TopCat.{u}) :
    ModuleCat.{u} Λ ⥤ T.Sheaf (ModuleCat.{u} Λ) :=
  constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} Λ)

private noncomputable abbrev cadj (T : TopCat.{u}) :
    cst (Λ := Λ) T ⊣ (sheafSections (Opens.grothendieckTopology T) (ModuleCat.{u} Λ)).obj (op ⊤) :=
  constantSheafAdj (Opens.grothendieckTopology T) (ModuleCat.{u} Λ)
    (isTerminalTop (α := Opens T))

/-- The constant global section of the constant sheaf given by `m`. -/
private noncomputable abbrev sec (M : ModuleCat.{u} Λ) (m : M) : ((cst T).obj M).obj.obj (op ⊤) :=
  ((cadj T).unit.app M) m

private lemma map_sec {M N : ModuleCat.{u} Λ} (φ : M ⟶ N) (m : M) :
    ((cst T).map φ).hom.app (op ⊤) (sec M m) = sec N (φ m) :=
  (ConcreteCategory.congr_hom ((cadj T).unit.naturality φ) m).symm

private lemma germ_sec (M : ModuleCat.{u} Λ) (m : M) (t : T) :
    TopCat.Presheaf.germ ((cst T).obj M).obj ⊤ t (Opens.mem_top t) (sec M m) =
      (stalkConstantSheafIso M t).inv m := by
  have h : TopCat.Presheaf.germ ((Functor.const (Opens T)ᵒᵖ).obj M : T.Presheaf _) ⊤ t
        (Opens.mem_top t) =
      (TopCat.Presheaf.stalkConstIso M t).inv := by
    rw [← Category.id_comp (TopCat.Presheaf.stalkConstIso M t).inv, Iso.eq_comp_inv]
    exact TopCat.Presheaf.germ_stalkConstIso_hom M ⊤ t (Opens.mem_top t)
  rw [stalkConstantSheafIso_inv, ← h]
  -- the unit of the constant sheaf adjunction is by definition the map to the sheafification
  change _ = (TopCat.Presheaf.stalkFunctor _ t).map
    (toSheafify (Opens.grothendieckTopology T) ((Functor.const (Opens T)ᵒᵖ).obj M))
      (TopCat.Presheaf.germ ((Functor.const (Opens T)ᵒᵖ).obj M : T.Presheaf _) ⊤ t
        (Opens.mem_top t) m)
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  rfl

/-- A map of constant sheaves with finitely generated source agrees with the constant map given by
its stalk near each point. -/
private lemma exists_nhds_eq {M N : ModuleCat.{u} Λ} [Module.Finite Λ M]
    (f : (cst T).obj M ⟶ (cst T).obj N) (t : T) :
    ∃ (φ : M ⟶ N) (W : Opens T), t ∈ W ∧ ∀ m : M,
      ((cst T).obj N).obj.map (homOfLE (le_top : W ≤ ⊤)).op (f.hom.app (op ⊤) (sec M m)) =
        ((cst T).obj N).obj.map (homOfLE (le_top : W ≤ ⊤)).op (sec N (φ m)) := by
  let φ : M ⟶ N := (stalkConstantSheafIso M t).inv ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} Λ) t).map f.hom ≫ (stalkConstantSheafIso N t).hom
  have key : ∀ m : M, ∃ W : Opens T, t ∈ W ∧
      ((cst T).obj N).obj.map (homOfLE (le_top : W ≤ ⊤)).op (f.hom.app (op ⊤) (sec M m)) =
        ((cst T).obj N).obj.map (homOfLE (le_top : W ≤ ⊤)).op (sec N (φ m)) := by
    intro m
    have h : TopCat.Presheaf.germ ((cst T).obj N).obj ⊤ t (Opens.mem_top t)
          (f.hom.app (op ⊤) (sec M m)) =
        TopCat.Presheaf.germ ((cst T).obj N).obj ⊤ t (Opens.mem_top t) (sec N (φ m)) := by
      rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply, germ_sec, germ_sec]
      simp [φ]
    obtain ⟨W, hW, _, _, e⟩ :=
      TopCat.Presheaf.germ_eq _ t (Opens.mem_top t) (Opens.mem_top t) _ _ h
    exact ⟨W, hW, e⟩
  choose W hW hW' using key
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Λ) (M := M)
  let V : Opens T := s.inf W
  have hV : t ∈ V := by
    rw [← SetLike.mem_coe, Opens.coe_finset_inf]
    simp [hW]
  refine ⟨φ, V, hV, fun m ↦ ?_⟩
  let res := ((cst T).obj N).obj.map (homOfLE (le_top : V ≤ ⊤)).op
  have : Set.EqOn (((cadj T).unit.app M ≫ (f.hom.app (op ⊤)) ≫ res).hom)
      ((φ ≫ (cadj T).unit.app N ≫ res).hom) (s : Set M) := by
    intro a ha
    have hle : V ≤ W a := Finset.inf_le ha
    have := congr(((cst T).obj N).obj.map (homOfLE hle).op $(hW' a))
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Category.assoc]
      at this ⊢
    exact this
  exact LinearMap.congr_fun (LinearMap.ext_on hs this) m

/-- Two maps out of a constant sheaf which agree on the constant sections over an open set `W` have
equal inverse images along any map with values in `W`. -/
private lemma pullback_map_eq {M : ModuleCat.{u} Λ} {H : T.Sheaf (ModuleCat.{u} Λ)}
    (f g : (cst T).obj M ⟶ H) (ι : Y ⟶ T) (W : Opens T) (hι : ∀ y, ι y ∈ W)
    (h : ∀ m : M, H.obj.map (homOfLE (le_top : W ≤ ⊤)).op (f.hom.app (op ⊤) (sec M m)) =
      H.obj.map (homOfLE (le_top : W ≤ ⊤)).op (g.hom.app (op ⊤) (sec M m))) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).map f =
      (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).map g := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} Λ) ι
  suffices f ≫ adj.unit.app H = g ≫ adj.unit.app H by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, adj.unit_naturality,
      adj.unit_naturality]
    exact this
  apply ((cadj T).homEquiv _ _).injective
  ext m
  -- the adjunction of the constant sheaf evaluates a morphism at the constant sections
  change (adj.unit.app H).hom.app (op ⊤) (f.hom.app (op ⊤) (sec M m)) =
    (adj.unit.app H).hom.app (op ⊤) (g.hom.app (op ⊤) (sec M m))
  have htop : (Opens.map ι).obj ⊤ ≤ (Opens.map ι).obj W := fun y _ ↦ hι y
  have res : ∀ x : H.obj.obj (op ⊤),
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} Λ) ι).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).obj H)).obj.map
          (homOfLE (le_top : W ≤ ⊤)).op ((adj.unit.app H).hom.app (op ⊤) x) =
      (adj.unit.app H).hom.app (op W) (H.obj.map (homOfLE (le_top : W ≤ ⊤)).op x) := fun x ↦
    (ConcreteCategory.congr_hom ((adj.unit.app H).hom.naturality
      (homOfLE (le_top : W ≤ ⊤)).op) x).symm
  have inj : Function.Injective (((TopCat.Sheaf.pushforward (ModuleCat.{u} Λ) ι).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).obj H)).obj.map
        (homOfLE (le_top : W ≤ ⊤)).op) := by
    have : IsIso ((Opens.map ι).map (homOfLE (le_top : W ≤ ⊤))) :=
      ⟨homOfLE htop, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    -- sections of a direct image are by definition sections over the preimage
    change Function.Injective (((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).obj H).obj.map
      ((Opens.map ι).map (homOfLE (le_top : W ≤ ⊤))).op)
    exact (ConcreteCategory.bijective_of_isIso _).injective
  exact inj (by rw [res, res, h])

/-- The inclusion of a subset, as a morphism of topological spaces. -/
private abbrev incl (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- The restriction of `f` to `A` is a morphism of constant sheaves given by a homomorphism of
finitely generated modules. -/
private def IsFiniteConstantMapOn {F G : X.Sheaf (ModuleCat.{u} Λ)} (f : F ⟶ G)
    (A : Set X) : Prop :=
  ∃ (M N : ModuleCat.{u} Λ) (φ : M ⟶ N), Module.Finite Λ M ∧ Module.Finite Λ N ∧
    Nonempty (Arrow.mk ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl A)).map f) ≅
      Arrow.mk ((cst (TopCat.of A)).map φ))

/-- The inverse image of a constant sheaf is the constant sheaf with the same value. -/
private noncomputable abbrev pullbackCst (ι : Y ⟶ T) (M : ModuleCat.{u} Λ) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).obj ((cst T).obj M) ≅ (cst Y).obj M :=
  (Opens.map ι).sheafPullbackConstantSheafIso (ModuleCat.{u} Λ) _ _ M

private lemma pullbackCst_naturality (ι : Y ⟶ T) {M N : ModuleCat.{u} Λ} (φ : M ⟶ N) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).map ((cst T).map φ) ≫ (pullbackCst ι N).hom =
      (pullbackCst ι M).hom ≫ (cst Y).map φ := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  exact ((Opens.map ι).sheafPullbackConstantSheafIso_inv_naturality _ _ _ φ).symm

private lemma preservesZeroMorphisms_pullback (ι : Y ⟶ T) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_isLeftAdjoint _

private lemma preservesFiniteColimits_pullback (ι : Y ⟶ T) :
    PreservesFiniteColimits (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι) :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

section Atoms

/-- The atom of `x` for a family of sets: the points that lie in the same members as `x`. -/
private def atom (t : Finset (Set X)) (x : X) : Set X := {y | ∀ U ∈ t, (y ∈ U ↔ x ∈ U)}

private lemma atom_anti {s t : Finset (Set X)} (h : s ⊆ t) (x : X) : atom t x ⊆ atom s x :=
  fun _ hy U hU ↦ hy U (h hU)

/-- A finite family of quasi-compact open sets. -/
private def GoodFamily (t : Finset (Set X)) : Prop := ∀ U ∈ t, IsOpen U ∧ IsCompact U

private lemma GoodFamily.union [DecidableEq (Set X)] {s t : Finset (Set X)} (hs : GoodFamily s)
    (ht : GoodFamily t) : GoodFamily (s ∪ t) :=
  fun U hU ↦ (Finset.mem_union.1 hU).elim (hs U) (ht U)

private lemma finite_range_atom (t : Finset (Set X)) : (Set.range (atom t)).Finite := by
  classical
  refine Set.Finite.subset ((t.powerset.finite_toSet).image
    fun s ↦ {y | ∀ U ∈ t, (y ∈ U ↔ U ∈ s)}) ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨t.filter (x ∈ ·), Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
  ext y
  exact forall₂_congr fun U hU ↦ by simp [hU]

variable [CompactSpace X] [QuasiSeparatedSpace X]

private lemma isCompact_isConstructible_isLocallyClosed_atom {t : Finset (Set X)}
    (ht : GoodFamily t) (x : X) :
    IsCompact (atom t x) ∧ Topology.IsConstructible (atom t x) ∧ IsLocallyClosed (atom t x) := by
  classical
  suffices ∀ s ⊆ t, ∃ O C : Set X, atom s x = O ∩ C ∧ IsOpen O ∧ IsCompact O ∧ IsClosed C ∧
      Topology.IsConstructible C by
    obtain ⟨O, C, e, hO, hO', hC, hC'⟩ := this t subset_rfl
    rw [e]
    exact ⟨hO'.inter_right hC, (hO'.isConstructible hO).inter hC', hO.isLocallyClosed.inter
      hC.isLocallyClosed⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ ↦ ⟨Set.univ, Set.univ, by simp [atom], isOpen_univ, isCompact_univ, isClosed_univ,
      Topology.IsConstructible.univ⟩
  | insert U s _ ih =>
    intro hsub
    obtain ⟨O, C, e, hO, hO', hC, hC'⟩ := ih (fun V hV ↦ hsub (Finset.mem_insert_of_mem hV))
    obtain ⟨hU, hU'⟩ := ht U (hsub (Finset.mem_insert_self _ _))
    have hins : atom (insert U s) x = {y | (y ∈ U ↔ x ∈ U)} ∩ atom s x := by
      ext y
      simp [atom]
    by_cases hx : x ∈ U
    · refine ⟨U ∩ O, C, ?_, hU.inter hO, hU'.inter_of_isOpen hO' hU hO, hC, hC'⟩
      rw [hins, e, Set.inter_assoc]
      congr 1
      ext y
      simp [hx]
    · refine ⟨O, Uᶜ ∩ C, ?_, hO, hO', hU.isClosed_compl.inter hC,
        (hU'.isConstructible hU).compl.inter hC'⟩
      rw [hins, e, Set.inter_left_comm]
      congr 2
      ext y
      simp [hx]

/-- Finite constancy on the atoms of a family of quasi-compact opens gives constructibility. -/
private lemma isConstructible_of_atom {F : X.Sheaf (ModuleCat.{u} Λ)} {t : Finset (Set X)}
    (ht : GoodFamily t) (h : ∀ x, F.IsFiniteConstantOn (atom t x)) : F.IsConstructible := by
  have := (finite_range_atom t).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range (atom t))
  have hZ : ∀ i, ∃ x, (e.symm i).val = atom t x := fun i ↦ by
    obtain ⟨x, hx⟩ := (e.symm i).property
    exact ⟨x, hx.symm⟩
  refine isConstructible_iff.2
    ⟨n, fun i ↦ (e.symm i).val, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hZ i
    simp only [hx]
    exact (isCompact_isConstructible_isLocallyClosed_atom ht x).2
  · obtain ⟨x, hx⟩ := hZ i
    obtain ⟨y, hy⟩ := hZ j
    refine Set.disjoint_left.2 fun z hz hz' ↦ hij (e.symm.injective (Subtype.ext ?_))
    -- `Function.onFun` hides the two strata
    change z ∈ (e.symm i).val at hz
    change z ∈ (e.symm j).val at hz'
    rw [hx] at hz
    rw [hy] at hz'
    rw [hx, hy]
    ext w
    exact forall₂_congr fun U hU ↦ by rw [← hz U hU, ← hz' U hU]
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨e ⟨_, x, rfl⟩, ?_⟩
    rw [e.symm_apply_apply]
    exact fun U _ ↦ Iff.rfl
  · obtain ⟨x, hx⟩ := hZ i
    simp only [hx]
    exact h x

omit [QuasiSeparatedSpace X] in
/-- A constructible sheaf is finite constant on the atoms of a family of quasi-compact opens. -/
private lemma IsConstructible.exists_atom {F : X.Sheaf (ModuleCat.{u} Λ)}
    (hF : F.IsConstructible) :
    ∃ t : Finset (Set X), GoodFamily t ∧ ∀ x, F.IsFiniteConstantOn (atom t x) := by
  classical
  have sat : ∀ Z : Set X, Topology.IsConstructible Z →
      ∃ t : Finset (Set X), GoodFamily t ∧ ∀ x ∈ Z, atom t x ⊆ Z := by
    intro Z hZ
    suffices ∃ t : Finset (Set X), GoodFamily t ∧ ∀ x y, y ∈ atom t x → (y ∈ Z ↔ x ∈ Z) by
      obtain ⟨t, ht, h⟩ := this
      exact ⟨t, ht, fun x hx y hy ↦ (h x y hy).2 hx⟩
    induction hZ using Topology.IsConstructible.empty_union_induction with
    | open_retrocompact U hU hU' =>
      refine ⟨{U}, fun V hV ↦ ?_, fun x y hy ↦ hy U (Finset.mem_singleton_self _)⟩
      rw [Finset.mem_singleton.1 hV]
      exact ⟨hU, by simpa using hU' isCompact_univ isOpen_univ⟩
    | union s _ t _ ihs iht =>
      obtain ⟨a, ha, ha'⟩ := ihs
      obtain ⟨b, hb, hb'⟩ := iht
      exact ⟨a ∪ b, ha.union hb, fun x y hy ↦ or_congr
        (ha' x y (atom_anti Finset.subset_union_left x hy))
        (hb' x y (atom_anti Finset.subset_union_right x hy))⟩
    | compl s _ ih =>
      obtain ⟨a, ha, ha'⟩ := ih
      exact ⟨a, ha, fun x y hy ↦ not_congr (ha' x y hy)⟩
  obtain ⟨n, Z, hZ, _, hU, hc⟩ := isConstructible_iff.1 hF
  choose t ht h using fun i ↦ sat (Z i) (hZ i).1
  refine ⟨Finset.univ.biUnion t, fun U hU ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hU
    exact ht i U hi
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.symm ▸ Set.mem_univ x : x ∈ ⋃ i, Z i)
    exact (hc i).mono fun y hy ↦
      h i x hi (atom_anti (Finset.subset_biUnion_of_mem t (Finset.mem_univ i)) x hy)

/-- The direct sum of two constructible sheaves is constructible. -/
theorem IsConstructible.biprod {F G : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsConstructible)
    (hG : G.IsConstructible) : (F ⊞ G).IsConstructible := by
  classical
  obtain ⟨s, hs, hsF⟩ := hF.exists_atom
  obtain ⟨t, ht, htG⟩ := hG.exists_atom
  refine isConstructible_of_atom (hs.union ht) fun x ↦ ?_
  have := preservesZeroMorphisms_pullback (Λ := Λ) (incl (atom (s ∪ t) x))
  have := preservesFiniteColimits_pullback (Λ := Λ) (incl (atom (s ∪ t) x))
  have := preservesBinaryBiproduct_of_preservesBinaryCoproduct (X := F) (Y := G)
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl (atom (s ∪ t) x)))
  have := (cadj (Λ := Λ) (TopCat.of (atom (s ∪ t) x))).isLeftAdjoint
  obtain ⟨M, hM, ⟨eM⟩⟩ := isFiniteConstantOn_iff.1 ((hsF x).mono
    (atom_anti Finset.subset_union_left x))
  obtain ⟨N, hN, ⟨eN⟩⟩ := isFiniteConstantOn_iff.1 ((htG x).mono
    (atom_anti Finset.subset_union_right x))
  have := preservesBinaryBiproduct_of_preservesBinaryCoproduct (X := M) (Y := N)
    (cst (Λ := Λ) (TopCat.of (atom (s ∪ t) x)))
  have : Module.Finite Λ (ModuleCat.of Λ (M × N)) := inferInstanceAs (Module.Finite Λ (M × N))
  refine isFiniteConstantOn_iff.2 ⟨M ⊞ N,
    Module.Finite.equiv (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm, ⟨?_⟩⟩
  exact (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl (atom (s ∪ t) x))).mapBiprod F G ≪≫
    biprod.mapIso eM eN ≪≫ ((cst _).mapBiprod M N).symm

variable [PrespectralSpace X]

/-- A property of sets which holds locally on each atom, for all smaller sets, holds on the atoms
of a larger family. -/
private lemma exists_atom_of_local {Q : Set X → Prop} {r : Finset (Set X)} (hr : GoodFamily r)
    (h : ∀ x, ∀ z ∈ atom r x, ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ ∀ A ⊆ atom r x, A ⊆ V → Q A) :
    ∃ t : Finset (Set X), GoodFamily t ∧ ∀ x, Q (atom t x) := by
  classical
  have key : ∀ Z ∈ Set.range (atom r), ∃ o : Finset (Set X), GoodFamily o ∧
      ∀ y ∈ Z, ∃ O ∈ o, y ∈ O ∧ ∀ A ⊆ Z, A ⊆ O → Q A := by
    rintro _ ⟨x, rfl⟩
    have near : ∀ z : atom r x, ∃ O : Set X, IsOpen O ∧ IsCompact O ∧ z.val ∈ O ∧
        ∀ A ⊆ atom r x, A ⊆ O → Q A := fun z ↦ by
      obtain ⟨V, hV, hzV, hQ⟩ := h x z z.property
      obtain ⟨O, ⟨hO, hO'⟩, hzO, hOV⟩ :=
        PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hzV hV
      exact ⟨O, hO, hO', hzO, fun A hA hAO ↦ hQ A hA (hAO.trans hOV)⟩
    choose O hO hO' hzO hQ using near
    obtain ⟨b, hb⟩ := (isCompact_isConstructible_isLocallyClosed_atom hr x).1.elim_finite_subcover
      O hO fun y hy ↦ Set.mem_iUnion.2 ⟨⟨y, hy⟩, hzO _⟩
    refine ⟨b.image O, fun U hU ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hU
      exact ⟨hO z, hO' z⟩
    · obtain ⟨z, hz, hy'⟩ := Set.mem_iUnion₂.1 (hb hy)
      exact ⟨O z, Finset.mem_image_of_mem O hz, hy', hQ z⟩
  choose o ho hQ using key
  have hfin := finite_range_atom r
  let w := hfin.toFinset.attach.biUnion fun Z ↦ o Z.val (hfin.mem_toFinset.1 Z.property)
  refine ⟨r ∪ w, hr.union fun U hU ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨Z, _, hZ⟩ := Finset.mem_biUnion.1 hU
    exact ho _ _ U hZ
  · obtain ⟨U, hU, hxU, hUQ⟩ := hQ _ ⟨x, rfl⟩ x fun _ _ ↦ Iff.rfl
    have hUw : U ∈ w := Finset.mem_biUnion.2
      ⟨⟨_, hfin.mem_toFinset.2 ⟨x, rfl⟩⟩, Finset.mem_attach _ _, hU⟩
    exact hUQ _ (atom_anti Finset.subset_union_left x) fun y hy ↦
      (hy U (Finset.mem_union_right _ hUw)).2 hxU

omit [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X] in
/-- A morphism of sheaves which are finite constant on `Z` is finite constant near each point of
`Z`. -/
private lemma exists_isFiniteConstantMapOn {F G : X.Sheaf (ModuleCat.{u} Λ)} (f : F ⟶ G)
    {Z : Set X} (hF : F.IsFiniteConstantOn Z) (hG : G.IsFiniteConstantOn Z) {z : X} (hz : z ∈ Z) :
    ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ ∀ A ⊆ Z, A ⊆ V → IsFiniteConstantMapOn f A := by
  obtain ⟨M, hM, ⟨eM⟩⟩ := isFiniteConstantOn_iff.1 hF
  obtain ⟨N, hN, ⟨eN⟩⟩ := isFiniteConstantOn_iff.1 hG
  let g := eM.inv ≫ (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl Z)).map f ≫ eN.hom
  obtain ⟨φ, W, hzW, hW⟩ := exists_nhds_eq g ⟨z, hz⟩
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1 W.isOpen
  refine ⟨V, hV, (hVW.symm ▸ hzW : (⟨z, hz⟩ : Z) ∈ Subtype.val ⁻¹' V), fun A hA hAV ↦ ?_⟩
  let ι : TopCat.of A ⟶ TopCat.of Z := TopCat.ofHom ⟨Set.inclusion hA, continuous_inclusion hA⟩
  have hι : ∀ y, ι y ∈ W := fun y ↦ by
    rw [← SetLike.mem_coe, ← hVW]
    exact hAV y.property
  have hg := pullback_map_eq g ((cst _).map φ) ι W hι fun m ↦ by rw [map_sec]; exact hW m
  let P := TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι
  let comp : TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl Z) ⋙ P ≅
      TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl A) :=
    pullbackCompIsoOfEq (ModuleCat.{u} Λ) rfl
  have h1 : P.map g ≫ (pullbackCst ι N).hom = (pullbackCst ι M).hom ≫ (cst _).map φ := by
    rw [hg]
    exact pullbackCst_naturality ι φ
  refine ⟨M, N, φ, hM, hN, ⟨Arrow.isoMk ((comp.app F).symm ≪≫ P.mapIso eM ≪≫ pullbackCst ι M)
    ((comp.app G).symm ≪≫ P.mapIso eN ≪≫ pullbackCst ι N) ?_⟩⟩
  have h2 := comp.inv.naturality f
  simp only [g, Functor.map_comp, Category.assoc] at h1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Category.assoc,
    Arrow.mk_hom]
  rw [reassoc_of% h2, ← h1]
  simp only [Iso.hom_inv_id_map_assoc]

/-- A morphism of constructible sheaves is finite constant on the atoms of a family of
quasi-compact opens. -/
private lemma IsConstructible.exists_atom_map {F G : X.Sheaf (ModuleCat.{u} Λ)}
    (hF : F.IsConstructible) (hG : G.IsConstructible) (f : F ⟶ G) :
    ∃ t : Finset (Set X), GoodFamily t ∧ ∀ x, IsFiniteConstantMapOn f (atom t x) := by
  classical
  obtain ⟨s, hs, hsF⟩ := hF.exists_atom
  obtain ⟨t, ht, htG⟩ := hG.exists_atom
  exact exists_atom_of_local (hs.union ht) fun x z hz ↦ exists_isFiniteConstantMapOn f
    ((hsF x).mono (atom_anti Finset.subset_union_left x))
    ((htG x).mono (atom_anti Finset.subset_union_right x)) hz

/-- The cokernel of a morphism of constructible sheaves is constructible. -/
theorem IsConstructible.cokernel {F G : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsConstructible)
    (hG : G.IsConstructible) (f : F ⟶ G) : (Limits.cokernel f).IsConstructible := by
  obtain ⟨t, ht, h⟩ := hF.exists_atom_map hG f
  refine isConstructible_of_atom ht fun x ↦ ?_
  have := preservesZeroMorphisms_pullback (Λ := Λ) (incl (atom t x))
  have := preservesFiniteColimits_pullback (Λ := Λ) (incl (atom t x))
  obtain ⟨M, N, φ, _, _, ⟨e⟩⟩ := h x
  refine isFiniteConstantOn_iff.2 ⟨Limits.cokernel φ, Module.Finite.of_surjective
    (Limits.cokernel.π φ).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance), ⟨?_⟩⟩
  exact PreservesCokernel.iso _ f ≪≫ cokernel.mapIso _ _ (Arrow.leftFunc.mapIso e)
    (Arrow.rightFunc.mapIso e) (Arrow.w e.hom).symm ≪≫ (PreservesCokernel.iso (cst _) φ).symm

end Atoms

section ObjectProperty

/-- Constructibility of sheaves of modules is invariant under isomorphism. -/
instance isClosedUnderIsomorphisms_isConstructible : ObjectProperty.IsClosedUnderIsomorphisms
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) :=
  ⟨fun e h ↦ h.of_iso e⟩

/-- The zero sheaf is constructible. -/
instance containsZero_isConstructible : ObjectProperty.ContainsZero
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) :=
  have h := isZero_zero (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ))
  ⟨_, h, isConstructible_of_isZero h⟩

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- Constructible sheaves on a quasi-compact and quasi-separated space are closed under finite
direct sums. -/
instance isClosedUnderFiniteCoproducts_isConstructible :
    ObjectProperty.IsClosedUnderFiniteCoproducts
      (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) := by
  have : ObjectProperty.IsClosedUnderBinaryCoproducts
      (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) :=
    ⟨fun F ⟨p⟩ ↦ ((p.prop_diag_obj ⟨.left⟩).biprod (p.prop_diag_obj ⟨.right⟩)).of_iso
      ((BinaryBiproduct.isColimit _ _).coconePointsIsoOfNatIso p.isColimit
        (diagramIsoPair p.diag).symm)⟩
  exact .mk'

variable [PrespectralSpace X]

/-- Constructible sheaves on a quasi-compact and quasi-separated space with a basis of
quasi-compact open sets are closed under cokernels. -/
instance isClosedUnderCokernels_isConstructible : ObjectProperty.IsClosedUnderCokernels
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) where
  cokernels_le := fun _ ⟨f, _, hk, hF, hG⟩ ↦
    (hF.cokernel hG f).of_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso hk)

/-- Constructible sheaves on a quasi-compact and quasi-separated space with a basis of
quasi-compact open sets are closed under finite colimits. -/
instance isClosedUnderFiniteColimits_isConstructible : ObjectProperty.IsClosedUnderFiniteColimits
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) :=
  ObjectProperty.isClosedUnderFiniteColimits_of_isClosedUnderCokernels _

end ObjectProperty

end TopCat.Sheaf
