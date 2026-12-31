/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Fine
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Comparison
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
import TauCeti.CategoryTheory.Thin

/-!
# Fine sheaves have no higher Čech cohomology

Let `F` be a fine sheaf of abelian groups on a topological space `X` and let `U` be any open cover
of `X`. The augmented Čech complex `0 ⟶ F(X) ⟶ Č⁰(U, F) ⟶ Č¹(U, F) ⟶ ⋯` is exact
(`TopCat.Sheaf.quasiIso_cechAugmentation_of_isFine`). No separation or compactness assumption on
`X` and no finiteness assumption on `U` is made. This is the
counterpart for a single cover of the vanishing of sheaf cohomology
(`TopCat.Sheaf.IsFine.subsingleton_H_of_pos`).

Let `η i : F ⟶ F` be a sheaf partition of unity subordinate to `U`. For sections `x i` of `F` over
`U i ∩ W`, the section `η i (x i)` vanishes near the points of `W` outside the support of `η i`, so
it extends by zero to `W`, and the extensions form a locally finite family with a sum over `W`. If
the `x i` are the restrictions of a section over `W`, the sum is that section. So `F` is a retract
of the product of its restrictions to the members of `U`
(`TopCat.Sheaf.IsPartitionOfUnity.nonempty_retract_pi`), and such retracts are acyclic for `U`
(`TauCeti.CategoryTheory.quasiIso_cechAugmentation_of_retract_pi`). In terms of cochains this is the
contraction `(h c)_{i₀ ⋯ iₙ} = ∑ₖ η k (c_{k i₀ ⋯ iₙ})`.

With `TauCeti.CategoryTheory.homologyIsoHomologyCechComplex`, a resolution by fine sheaves which is
exact over the finite intersections of the members of `U` computes the Čech cohomology of the
resolved sheaf for `U`.

## Main results

* `TopCat.Sheaf.IsPartitionOfUnity.nonempty_retract_pi`: a sheaf with a partition of unity
  subordinate to `U` is a retract of the product of its restrictions to the members of `U`.
* `TopCat.Sheaf.quasiIso_cechAugmentation_of_isFine`: a fine sheaf of abelian groups is acyclic for
  every open cover.
* `TopCat.Sheaf.quasiIso_cechAugmentation_of_isFine_moduleCat`: the same for a sheaf of modules
  whose underlying sheaf of abelian groups is fine.

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958, §3.7.
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer, 1982, Proposition 8.5 (the contraction for the sheaves of differential forms).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

section AddCommGrpCat

variable {F : X.Sheaf AddCommGrpCat.{u}} {ι : Type u} {U : ι → Opens X}

/-- The product of the restrictions of a sheaf to the members of a family of opens. -/
private abbrev piRestrict (F : X.Sheaf AddCommGrpCat.{u}) (U : ι → Opens X) :
    (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj

/-- The section `η i (x i)` over an open `N`, for a family `x` of sections over the opens
`U i ∩ W`. It is only meaningful if `N` lies in `U i ∩ W`, and is zero by convention otherwise. -/
private def glueTerm (η : ι → (F ⟶ F)) {W : Opens X} (x : (piRestrict F U).obj (op W))
    (N : Opens X) (i : ι) : F.obj.obj (op N) :=
  open scoped Classical in
  if h : N ≤ (U i ⨯ W : Opens X) then
    (η i).hom.app (op N) (F.obj.map (homOfLE h).op
      ((Pi.π (fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj) i).app (op W) x))
  else 0

private lemma glueTerm_of_le {η : ι → (F ⟶ F)} {W : Opens X} (x : (piRestrict F U).obj (op W))
    {N : Opens X} {i : ι} (h : N ≤ (U i ⨯ W : Opens X)) :
    glueTerm η x N i = (η i).hom.app (op N) (F.obj.map (homOfLE h).op
      ((Pi.π (fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj) i).app (op W) x)) :=
  dite_eq_left h

private lemma le_prod {W N : Opens X} {i : ι} (h : N ≤ U i) (h' : N ≤ W) :
    N ≤ (U i ⨯ W : Opens X) :=
  (prod.lift (homOfLE h) (homOfLE h')).le

private lemma glueTerm_add (η : ι → (F ⟶ F)) {W : Opens X}
    (x y : (piRestrict F U).obj (op W)) (N : Opens X) (i : ι) :
    glueTerm η (x + y) N i = glueTerm η x N i + glueTerm η y N i := by
  by_cases h : N ≤ (U i ⨯ W : Opens X)
  · simp only [glueTerm_of_le _ h, map_add]
  · simp only [glueTerm, dite_eq_right h, add_zero]

private lemma glueTerm_restrict {η : ι → (F ⟶ F)} {W : Opens X}
    (x : (piRestrict F U).obj (op W)) {N N' : Opens X} (h : N' ≤ N) {i : ι}
    (hN : N ≤ (U i ⨯ W : Opens X)) :
    F.obj.map (homOfLE h).op (glueTerm η x N i) = glueTerm η x N' i := by
  rw [glueTerm_of_le x hN, glueTerm_of_le x (h.trans hN), ← ConcreteCategory.comp_apply,
    ← (η i).hom.naturality, ConcreteCategory.comp_apply]
  exact congrArg _ (F.obj.map_map_apply _ _ _ _)

private lemma glueTerm_map {η : ι → (F ⟶ F)} {W W' : Opens X} (g : W' ⟶ W)
    (x : (piRestrict F U).obj (op W)) {N : Opens X} {i : ι} (hN : N ≤ U i) (hN' : N ≤ W') :
    glueTerm η ((piRestrict F U).map g.op x) N i = glueTerm η x N i := by
  rw [glueTerm_of_le _ (le_prod hN hN'), glueTerm_of_le _ (le_prod hN (hN'.trans g.le)),
    ← ConcreteCategory.comp_apply ((piRestrict F U).map g.op), NatTrans.naturality,
    ConcreteCategory.comp_apply]
  exact congrArg _ (F.obj.map_map_apply _ _ _ _)

/-- The section `b` over `W` is the locally finite sum of the sections `η i (x i)`, extended by zero
outside `U i`. It is tested on the opens `N` which, for every `i`, lie in `U i` or in the open
`V i` on which `η i` vanishes, with only finitely many `i` of the first kind. -/
private def IsGlued (V : ι → Opens X) (η : ι → (F ⟶ F)) {W : Opens X}
    (x : (piRestrict F U).obj (op W)) (b : F.obj.obj (op W)) : Prop :=
  ∀ ⦃N : Opens X⦄ (hN : N ≤ W) (s : Finset ι), (∀ i ∈ s, N ≤ U i) → (∀ i ∉ s, N ≤ V i) →
    F.obj.map (homOfLE hN).op b = ∑ i ∈ s, glueTerm η x N i

/-- Every point of `W` has a neighbourhood in `W` of the kind used in `IsGlued`, on which the sum of
the finitely many remaining `η i` is the identity. -/
private lemma exists_nhds {V : ι → Opens X} {η : ι → (F ⟶ F)} (hV : ∀ i, U i ⊔ V i = ⊤)
    (hη : ∀ i ⦃W : Opens X⦄, W ≤ V i → (η i).hom.app (op W) = 0)
    (hloc : ∀ x : X, ∃ N : Opens X, x ∈ N ∧ ∃ s : Finset ι, (∀ i, i ∉ s → N ≤ V i) ∧
      ∀ ⦃W : Opens X⦄, W ≤ N → ∑ i ∈ s, (η i).hom.app (op W) = 𝟙 (F.obj.obj (op W)))
    {W : Opens X} {y : X} (hy : y ∈ W) :
    ∃ N ≤ W, y ∈ N ∧ ∃ s : Finset ι, (∀ i ∈ s, N ≤ U i) ∧ (∀ i ∉ s, N ≤ V i) ∧
      ∑ i ∈ s, (η i).hom.app (op N) = 𝟙 (F.obj.obj (op N)) := by
  classical
  obtain ⟨N₀, hyN₀, s₀, hs₀, hsum⟩ := hloc y
  let s := s₀.filter fun i ↦ y ∈ U i
  let N := N₀ ⊓ W ⊓ (s.inf U ⊓ (s₀ \ s).inf V)
  have hsU (i : ι) (hi : i ∈ s) : N ≤ U i :=
    inf_le_right.trans (inf_le_left.trans (Finset.inf_le hi))
  have hsV (i : ι) (hi : i ∉ s) : N ≤ V i := by
    by_cases hi₀ : i ∈ s₀
    · exact inf_le_right.trans (inf_le_right.trans
        (Finset.inf_le (Finset.mem_sdiff.2 ⟨hi₀, hi⟩)))
    · exact inf_le_left.trans (inf_le_left.trans (hs₀ i hi₀))
  refine ⟨N, inf_le_left.trans inf_le_right, ⟨⟨hyN₀, hy⟩, ?_, ?_⟩, s, hsU, hsV, ?_⟩
  · rw [Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter₂]
    exact fun i hi ↦ (Finset.mem_filter.1 hi).2
  · rw [Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter₂]
    intro i hi
    obtain ⟨hi₀, his⟩ := Finset.mem_sdiff.1 hi
    have : y ∈ U i ⊔ V i := hV i ▸ Opens.mem_top y
    exact this.resolve_left fun h ↦ his (Finset.mem_filter.2 ⟨hi₀, h⟩)
  · rw [← hsum (inf_le_left.trans inf_le_left : N ≤ N₀)]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hη i (hsV i hi)

/-- The finite sum of the sections `η i (x i)` over a small open does not depend on the finite set
of indices containing all those for which `η i` does not vanish. -/
private lemma sum_glueTerm_eq {η : ι → (F ⟶ F)} {V : ι → Opens X}
    (hη : ∀ i ⦃W : Opens X⦄, W ≤ V i → (η i).hom.app (op W) = 0) {W N : Opens X}
    (x : (piRestrict F U).obj (op W)) (hN : N ≤ W) {s t : Finset ι} (hs : ∀ i ∈ s, N ≤ U i)
    (hs' : ∀ i ∉ s, N ≤ V i) (ht : ∀ i ∈ t, N ≤ U i) (ht' : ∀ i ∉ t, N ≤ V i) :
    ∑ i ∈ s, glueTerm η x N i = ∑ i ∈ t, glueTerm η x N i := by
  classical
  have h {i : ι} (hU : N ≤ U i) (hV : N ≤ V i) : glueTerm η x N i = 0 := by
    rw [glueTerm_of_le x (le_prod hU hN), hη i hV]
    -- the zero morphism vanishes on elements
    rfl
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := t)) fun i hi hi' ↦
      h (hs i hi) (ht' i fun hit ↦ hi' (Finset.mem_inter.2 ⟨hi, hit⟩)),
    ← Finset.sum_subset (Finset.inter_subset_right (s₁ := s)) fun i hi hi' ↦
      h (ht i hi) (hs' i fun his ↦ hi' (Finset.mem_inter.2 ⟨his, hi⟩))]

/-- The locally finite sum of the sections `η i (x i)` exists and is unique. -/
private lemma existsUnique_isGlued {η : ι → (F ⟶ F)} {V : ι → Opens X}
    (hη : ∀ i ⦃W : Opens X⦄, W ≤ V i → (η i).hom.app (op W) = 0) {W : Opens X}
    (hW : ∀ y ∈ W, ∃ N ≤ W, y ∈ N ∧ ∃ s : Finset ι, (∀ i ∈ s, N ≤ U i) ∧ ∀ i ∉ s, N ≤ V i)
    (x : (piRestrict F U).obj (op W)) : ∃! b, IsGlued V η x b := by
  classical
  choose! N hNW hyN s hsU hsV using hW
  have hsum {N : Opens X} := sum_glueTerm_eq hη (N := N) x
  have hres {N N' : Opens X} (hN : N ≤ W) (hN' : N' ≤ N) {s : Finset ι} (hs : ∀ i ∈ s, N ≤ U i) :
      F.obj.map (homOfLE hN').op (∑ i ∈ s, glueTerm η x N i) = ∑ i ∈ s, glueTerm η x N' i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ glueTerm_restrict x hN' (le_prod (hs i hi) hN)
  have hcov : W ≤ ⨆ y : W, N y := fun y hy ↦
    Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyN y hy⟩
  obtain ⟨b, hb, -⟩ := F.existsUnique_gluing' (fun y : W ↦ N y) W
    (fun y ↦ homOfLE (hNW y y.property)) hcov (fun y ↦ ∑ i ∈ s y, glueTerm η x (N y) i)
    fun y z ↦ (hres (hNW y y.property) inf_le_left (hsU y y.property)).trans <|
      (hsum (inf_le_left.trans (hNW y y.property))
        (fun i hi ↦ inf_le_left.trans (hsU y y.property i hi))
        (fun i hi ↦ inf_le_left.trans (hsV y y.property i hi))
        (fun i hi ↦ inf_le_right.trans (hsU z z.property i hi))
        (fun i hi ↦ inf_le_right.trans (hsV z z.property i hi))).trans
      (hres (hNW z z.property) inf_le_right (hsU z z.property)).symm
  refine ⟨b, fun N' hN' t ht ht' ↦ ?_, fun b' hb' ↦ ?_⟩
  · -- compare on the cover of `N'` by the opens `N' ⊓ N y`
    refine F.eq_of_locally_eq' (fun y : W ↦ N' ⊓ N y) N' (fun _ ↦ homOfLE inf_le_left)
      (fun y hy ↦ Opens.mem_iSup.2 ⟨⟨y, hN' hy⟩, hy, hyN y (hN' hy)⟩) _ _ fun y ↦ ?_
    have hy : F.obj.map (homOfLE (inf_le_left.trans hN')).op b =
        ∑ i ∈ s y, glueTerm η x (N' ⊓ N y) i := by
      rw [← hres (hNW y y.property) (inf_le_right (a := N')) (hsU y y.property), ← hb y]
      exact (F.obj.map_map_apply (homOfLE (hNW y y.property)).op (homOfLE inf_le_right).op _ b).symm
    rw [hres hN' inf_le_left ht]
    exact ((F.obj.map_map_apply _ _ _ b).trans hy).trans <| hsum (inf_le_left.trans hN')
      (fun i hi ↦ inf_le_right.trans (hsU y y.property i hi))
      (fun i hi ↦ inf_le_right.trans (hsV y y.property i hi))
      (fun i hi ↦ inf_le_left.trans (ht i hi)) (fun i hi ↦ inf_le_left.trans (ht' i hi))
  · refine F.eq_of_locally_eq' (fun y : W ↦ N y) W (fun y ↦ homOfLE (hNW y y.property)) hcov _ _
      fun y ↦ ?_
    exact (hb' (hNW y y.property) (s y) (hsU y y.property) (hsV y y.property)).trans (hb y).symm

/-- The locally finite sums of the sections `η i (x i)`, as a morphism of presheaves. -/
private def glueHom (V : ι → Opens X) (η : ι → (F ⟶ F))
    (h : ∀ (W : Opens X) (x : (piRestrict F U).obj (op W)), ∃! b, IsGlued V η x b) :
    piRestrict F U ⟶ F.obj where
  app W := AddCommGrpCat.ofHom <| AddMonoidHom.mk' (fun x ↦ (h W.unop x).choose) fun x y ↦
    ((h W.unop (x + y)).choose_spec.2 _ fun N hN s hU hV ↦ by
      rw [map_add, (h W.unop x).choose_spec.1 hN s hU hV, (h W.unop y).choose_spec.1 hN s hU hV,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (glueTerm_add η x y N i).symm).symm
  naturality W W' g := by
    ext x
    refine ((h W'.unop _).choose_spec.2 _ fun N hN s hU hV ↦ ?_).symm
    refine (F.obj.map_map_apply g (homOfLE hN).op (homOfLE (hN.trans g.unop.le)).op _).trans ?_
    refine ((h W.unop x).choose_spec.1 (hN.trans g.unop.le) s hU hV).trans ?_
    exact Finset.sum_congr rfl fun i hi ↦ (glueTerm_map g.unop x (hU i hi) hN).symm

/-- The values of `glueHom` are the locally finite sums. -/
private lemma isGlued_glueHom {V : ι → Opens X} {η : ι → (F ⟶ F)}
    (h : ∀ (W : Opens X) (x : (piRestrict F U).obj (op W)), ∃! b, IsGlued V η x b) (W : Opens X)
    (x : (piRestrict F U).obj (op W)) : IsGlued V η x ((glueHom V η h).app (op W) x) :=
  (h W x).choose_spec.1

/-- Restriction of sections from `W` to `U ∩ W`, as a morphism of presheaves in `W`. -/
private def restrictHom (F : X.Sheaf AddCommGrpCat.{u}) (U : Opens X) :
    F.obj ⟶ (prod.functor.obj U).op ⋙ F.obj where
  app W := F.obj.map (prod.snd : U ⨯ W.unop ⟶ W.unop).op
  naturality _ _ _ := by
    rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)

/-- **A sheaf with a partition of unity is a retract of the product of its restrictions** to the
members of the cover: the restrictions are split by the locally finite sum
`(xᵢ)ᵢ ↦ ∑ᵢ η i (xᵢ)`, with each term extended by zero. -/
theorem IsPartitionOfUnity.nonempty_retract_pi {η : ι → (F ⟶ F)}
    (hη : F.IsPartitionOfUnity U η) :
    Nonempty (Retract F.obj (∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj)) := by
  obtain ⟨V, hV, hzero, hloc⟩ := isPartitionOfUnity_iff.1 hη
  have h (W : Opens X) (x : (piRestrict F U).obj (op W)) : ∃! b, IsGlued V η x b :=
    existsUnique_isGlued hzero (fun y hy ↦
      let ⟨N, hN, hyN, s, hsU, hsV, _⟩ := exists_nhds hV hzero hloc hy
      ⟨N, hN, hyN, s, hsU, hsV⟩) x
  refine ⟨⟨Pi.lift fun i ↦ restrictHom F (U i), glueHom V η h, ?_⟩⟩
  ext W t
  induction W using Opposite.rec with | op W
  choose! N hNW hyN s hsU hsV hsum using fun y (hy : y ∈ W) ↦ exists_nhds hV hzero hloc hy
  refine F.eq_of_locally_eq' (fun y : W ↦ N y) W (fun y ↦ homOfLE (hNW y y.property))
    (fun y hy ↦ Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyN y hy⟩) _ _ fun y ↦ ?_
  refine (isGlued_glueHom h W _ (hNW y y.property) (s y) (hsU y y.property)
    (hsV y y.property)).trans ?_
  have hsum' := congrArg (AddCommGrpCat.homAddEquiv · (F.obj.map (homOfLE (hNW y y.property)).op t))
    (hsum y y.property)
  have hres (i : ι) : (Pi.π (fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj) i).app (op W)
      ((Pi.lift fun i ↦ restrictHom F (U i)).app (op W) t) =
        F.obj.map (prod.snd : U i ⨯ W ⟶ W).op t := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Pi.lift_comp_π]
    -- `restrictHom` acts over `W` by restriction along `U i ∩ W ≤ W`
    rfl
  rw [map_sum, sum_apply] at hsum'
  refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) hsum'
  rw [glueTerm_of_le _ (le_prod (hsU y y.property i hi) (hNW y y.property))]
  exact congrArg ((η i).hom.app (op (N y)))
    ((congrArg _ (hres i)).trans (F.obj.map_map_apply _ _ (homOfLE (hNW y y.property)).op t))

/-- **Fine sheaves are acyclic for every open cover.** For a fine sheaf `F` of abelian groups on any
topological space and any open cover `U`, the augmented Čech complex
`0 ⟶ F(X) ⟶ Č⁰(U, F) ⟶ Č¹(U, F) ⟶ ⋯` is exact. -/
theorem quasiIso_cechAugmentation_of_isFine (F : X.Sheaf AddCommGrpCat.{u}) [F.IsFine]
    (U : ι → Opens X) (hU : ⨆ i, U i = ⊤) :
    QuasiIso (cechAugmentation U isTerminalTop F.presheaf) := by
  obtain ⟨η, hη⟩ := IsFine.exists_isPartitionOfUnity (F := F) U hU
  exact quasiIso_cechAugmentation_of_retract_pi U isTerminalTop _ hη.nonempty_retract_pi.some

end AddCommGrpCat

section ModuleCat

variable {R : Type u} [Ring R] {ι : Type u} (U : ι → Opens X) (hU : ⨆ i, U i = ⊤)

include hU in
/-- **Fine sheaves of modules are acyclic for every open cover.** Only the underlying sheaf of
abelian groups has to be fine, so the partitions of unity need not be linear. -/
theorem quasiIso_cechAugmentation_of_isFine_moduleCat (F : X.Sheaf (ModuleCat.{u} R))
    [IsFine ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F)] :
    QuasiIso (cechAugmentation U isTerminalTop F.presheaf) := by
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  exact (quasiIso_cechAugmentation_comp_iff U G isTerminalTop F.presheaf).1
    (quasiIso_cechAugmentation_of_isFine ((sheafCompose _ G).obj F) U hU)

end ModuleCat

end TopCat.Sheaf
