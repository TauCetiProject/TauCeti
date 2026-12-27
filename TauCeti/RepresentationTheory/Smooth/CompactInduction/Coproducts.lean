/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Colimits
public import TauCeti.RepresentationTheory.Smooth.Induction
import TauCeti.RepresentationTheory.Rep.Colimits
import TauCeti.RepresentationTheory.Smooth.Induction.Invariants

/-!
# Compact induction commutes with direct sums

This file shows that induction of smooth representations is compatible with direct sums, over a
commutative coefficient ring and for a group `G` with separately continuous multiplication.
`TauCeti.SmoothRep.preservesColimitsOfShape_discrete_cIndFunctor` says that compact induction from
any subgroup `H` preserves coproducts. If `G ⧸ H` is compact, compact induction is smooth
induction (`TauCeti.SmoothRep.cIndFunctorIsoIndFunctor`), so smooth induction preserves coproducts
too (`TauCeti.SmoothRep.preservesColimitsOfShape_discrete_indFunctor`).

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §§2.4–2.5.
* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  §1.9.
-/

public section

open CategoryTheory Limits Function

universe w u v v' w'

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] {H : Subgroup G} (σ : Representation A H V)

/-- A vector of the compact induction takes, up to the action of `H`, only finitely many values:
there is a finite set `s` of vectors such that every value of `f` is `σ h v` with `h : H` and
`v ∈ s`. -/
private theorem exists_finite_forall_apply_eq_of_mem_compactInduction {f : σ.coindV H.subtype}
    (hf : f ∈ σ.compactInduction) :
    ∃ s : Set V, s.Finite ∧ ∀ x : G, ∃ h : H, ∃ v ∈ s, f.val x = σ h v := by
  obtain ⟨hs, hc⟩ := mem_compactInduction_iff.1 hf
  let K := (σ.coind H.subtype).stabilizer f
  have hK : IsOpen (K : Set G) := mem_smoothVectors_iff.1 hs
  have hinv : f ∈ invariants ((σ.coind H.subtype).comp K.subtype) := fun k ↦ k.property
  refine ⟨insert 0 ((fun q ↦ f.val q.out) '' {q : DoubleCoset.Quotient (H : Set G) K |
      f.val q.out ≠ 0}), ((σ.finite_of_isCompact_coindSupport (c := Quotient.out) hK
    DoubleCoset.out_eq' hinv hc).image _).insert 0, fun x ↦ ?_⟩
  obtain ⟨h, hh, k, hk, e⟩ := DoubleCoset.mk_out_eq_mul H K x
  have key : f.val (DoubleCoset.mk H K x).out = σ ⟨h, hh⟩ (f.val x) := by
    have hcov := f.property ⟨h, hh⟩ (x * k)
    have hfix : f.val (x * k) = f.val x := by
      have hkf : (σ.coind H.subtype) k f = f := hk
      have := congr(($hkf).val x)
      rwa [coe_coind_apply] at this
    simpa only [e, mul_assoc, Subgroup.subtype_apply, hfix] using hcov
  have hx : f.val x = σ (⟨h, hh⟩ : H)⁻¹ (f.val (DoubleCoset.mk H K x).out) := by
    rw [key, inv_self_apply]
  refine ⟨_, _, ?_, hx⟩
  by_cases h0 : f.val (DoubleCoset.mk H K x).out = 0
  · exact .inl h0
  · exact .inr ⟨_, h0, rfl⟩

end Representation

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A]

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The leg of a cocone over a discrete diagram at `i`. Its target does not depend on `i`
syntactically, so finite sums of composites with it elaborate. -/
private abbrev leg {α : Type w} {K : Discrete α ⥤ SmoothRep.{v'} A G} (c : Cocone K) (i : α) :
    K.obj ⟨i⟩ ⟶ c.pt :=
  c.ι.app ⟨i⟩

/-- A cocone over a discrete diagram of smooth representations is a colimit if it has
projections such that every vector of its point is the finite sum of its components. -/
private noncomputable def isColimitOfFinsum {α : Type w} {K : Discrete α ⥤ SmoothRep.{v'} A G}
    (c : Cocone K) (pr : ∀ i, c.pt ⟶ K.obj ⟨i⟩)
    (self : ∀ i, (leg c i) ≫ pr i = 𝟙 _) (ne : ∀ i j, j ≠ i → (leg c j) ≫ pr i = 0)
    (fin : ∀ p : c.pt.obj, (support fun i ↦ ((leg c i)).hom.hom ((pr i).hom.hom p)).Finite)
    (total : ∀ p : c.pt.obj, ∑ᶠ i, ((leg c i)).hom.hom ((pr i).hom.hom p) = p) :
    IsColimit c := by
  have hsupp (s : Cocone K) (p : c.pt.obj) :
      (support fun i ↦ (leg s i).hom.hom ((pr i).hom.hom p)).Finite := by
    refine (fin p).subset fun i hi h ↦ hi ?_
    have hself : (pr i).hom.hom (((leg c i)).hom.hom ((pr i).hom.hom p)) =
        (pr i).hom.hom p :=
      congr(($(self i)).hom.hom ((pr i).hom.hom p))
    have h0 : (pr i).hom.hom p = 0 :=
      hself.symm.trans ((congrArg (pr i).hom.hom h).trans (map_zero _))
    exact (congrArg (leg s i).hom.hom h0).trans (map_zero _)
  let d (s : Cocone K) : c.pt ⟶ s.pt :=
    ObjectProperty.homMk <| Rep.ofHom
      { toFun := fun p ↦ ∑ᶠ i, (leg s i).hom.hom ((pr i).hom.hom p)
        map_add' := fun x y ↦ by
          rw [← finsum_add_distrib (hsupp s x) (hsupp s y)]
          simp only [map_add]
        map_smul' := fun a x ↦ by
          rw [RingHom.id_apply, smul_finsum' a (hsupp s x)]
          simp only [map_smul]
        isIntertwining' := fun g ↦ LinearMap.ext fun p ↦ by
          refine Eq.trans (finsum_congr fun i ↦ ?_) (map_finsum (s.pt.obj.ρ g) (hsupp s p)).symm
          rw [Rep.hom_comm_apply (pr i).hom]
          exact Rep.hom_comm_apply (leg s i).hom g _ }
  refine { desc := d, fac := fun s ⟨j⟩ ↦ ?_, uniq := fun s m hm ↦ ?_ }
  · refine ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun x ↦ ?_))
    change ∑ᶠ i, (leg s i).hom.hom ((pr i).hom.hom (((leg c j)).hom.hom x)) =
      (leg s j).hom.hom x
    rw [finsum_eq_single _ j fun i h ↦ ?_]
    · exact congrArg (leg s j).hom.hom congr(($(self j)).hom.hom x)
    · exact (congrArg (leg s i).hom.hom congr(($(ne i j h.symm)).hom.hom x)).trans (map_zero _)
  · refine ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun p ↦ ?_))
    change m.hom.hom p = ∑ᶠ i, (leg s i).hom.hom ((pr i).hom.hom p)
    conv_lhs => rw [← total p]
    refine (map_finsum m.hom.hom (fin p)).trans (finsum_congr fun i ↦ ?_)
    exact congr(($(hm ⟨i⟩)).hom.hom ((pr i).hom.hom p))

omit [SeparatelyContinuousMul G] in
/-- In a direct sum of smooth representations, every vector is the finite sum of its
components. -/
private theorem finite_support_and_finsum_eq {α : Type w}
    {K : Discrete α ⥤ SmoothRep.{v'} A G}
    [PreservesColimitsOfShape (Discrete α) (SmoothRep.ι.{v'} A G)]
    {c : Cocone K} (hc : IsColimit c) (pr : ∀ i, c.pt ⟶ K.obj ⟨i⟩)
    (self : ∀ i, (leg c i) ≫ pr i = 𝟙 _) (ne : ∀ i j, j ≠ i → (leg c j) ≫ pr i = 0)
    (p : c.pt.obj) :
    (support fun i ↦ ((leg c i)).hom.hom ((pr i).hom.hom p)).Finite ∧
      ∑ᶠ i, ((leg c i)).hom.hom ((pr i).hom.hom p) = p := by
  have htop := Rep.iSup_range_eq_top_of_isColimit
    (isColimitOfPreserves (SmoothRep.ι A G) hc)
  have hp : p ∈ ⨆ j : Discrete α, LinearMap.range (leg c j.as).hom.hom.toLinearMap :=
    (le_of_eq htop.symm) Submodule.mem_top
  induction hp using Submodule.iSup_induction' with
  | mem j x hx =>
    obtain ⟨j⟩ := j
    obtain ⟨y, rfl⟩ := hx
    change (support fun i ↦ (leg c i).hom.hom ((pr i).hom.hom ((leg c j).hom.hom y))).Finite ∧
      ∑ᶠ i, (leg c i).hom.hom ((pr i).hom.hom ((leg c j).hom.hom y)) = (leg c j).hom.hom y
    have hself : (pr j).hom.hom ((leg c j).hom.hom y) = y :=
      congr(($(self j)).hom.hom y)
    have hne (i : α) (h : i ≠ j) : (pr i).hom.hom ((leg c j).hom.hom y) = 0 :=
      congr(($(ne i j h.symm)).hom.hom y)
    refine ⟨(Set.finite_singleton j).subset fun i hi ↦ by_contra fun h ↦
      hi ((congrArg (leg c i).hom.hom (hne i h)).trans (map_zero _)), ?_⟩
    rw [finsum_eq_single _ j fun i h ↦
      (congrArg (leg c i).hom.hom (hne i h)).trans (map_zero _), hself]
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨(hx.1.union hy.1).subset ?_, ?_⟩
    · simp only [map_add]
      exact support_add _ _
    · simp only [map_add]
      rw [finsum_add_distrib hx.1 hy.1, hx.2, hy.2]

variable {H : Subgroup G}

/-- A function in compact induction has only finitely many nonzero components under projections
that decompose every vector into finitely many components. -/
private theorem exists_finset_forall_map_apply_eq_zero {α : Type w'}
    {K : Discrete α ⥤ SmoothRep.{max v w} A H} {c : Cocone K} (pr : ∀ i, c.pt ⟶ K.obj ⟨i⟩)
    (self : ∀ i, c.ι.app ⟨i⟩ ≫ pr i = 𝟙 _)
    (fin : ∀ p : c.pt.obj, (support fun i ↦ (leg c i).hom.hom ((pr i).hom.hom p)).Finite)
    (f : ((cIndFunctor A H).obj c.pt).obj) :
    ∃ s : Finset α, ∀ i ∉ s, ((cIndFunctor.{u, v, w} A H).map (pr i)).hom.hom f = 0 := by
  obtain ⟨t, ht, hval⟩ :=
    c.pt.obj.ρ.exists_finite_forall_apply_eq_of_mem_compactInduction f.property
  have hfinite := ht.biUnion fun v _ ↦ fin v
  refine ⟨hfinite.toFinset, fun i hi ↦ cIndFunctor_obj_ext fun g ↦ ?_⟩
  obtain ⟨h, v, hv, e⟩ := hval g
  have hv0 : (pr i).hom.hom v = 0 := by_contra fun h0 ↦
    hi (hfinite.mem_toFinset.2 (Set.mem_biUnion hv fun h1 ↦ h0 (by
      have hself : (pr i).hom.hom (((leg c i)).hom.hom ((pr i).hom.hom v)) = (pr i).hom.hom v :=
        congr(($(self i)).hom.hom ((pr i).hom.hom v))
      exact hself.symm.trans ((congrArg (pr i).hom.hom h1).trans (map_zero _)))))
  rw [cIndFunctor_map_hom_hom_apply_val_val, e, Rep.hom_comm_apply (pr i).hom, hv0, map_zero]
  rfl

/-- **Compact induction preserves direct sums**, for any subgroup `H`. -/
instance preservesColimitsOfShape_discrete_cIndFunctor (α : Type w) :
    PreservesColimitsOfShape (Discrete α) (cIndFunctor.{u, v, max v w} A H) where
  preservesColimit {K} := by
    classical
    refine ⟨fun {c} hc ↦ ⟨?_⟩⟩
    let pr (i : α) : c.pt ⟶ K.obj ⟨i⟩ := hc.desc (Cocone.mk _ (Discrete.natTrans fun j ↦
      if h : j.as = i then eqToHom (congrArg K.obj (Discrete.ext h)) else 0))
    have self (i : α) : (leg c i) ≫ pr i = 𝟙 _ := by
      simp [pr]
    have ne (i j : α) (h : j ≠ i) : (leg c j) ≫ pr i = 0 := by
      simp [pr, h]
    have decomp := finite_support_and_finsum_eq hc pr self ne
    have hfin := exists_finset_forall_map_apply_eq_zero pr self fun p ↦ (decomp p).1
    refine isColimitOfFinsum ((cIndFunctor A H).mapCocone c)
      (fun i ↦ (cIndFunctor A H).map (pr i))
      (fun i ↦ ((cIndFunctor A H).map_comp _ _).symm.trans <| by
        rw [self, CategoryTheory.Functor.map_id]; rfl)
      (fun i j h ↦ ((cIndFunctor A H).map_comp _ _).symm.trans <| by
        rw [ne i j h, CategoryTheory.Functor.map_zero])
      (fun f ↦ ?_) (fun f ↦ ?_)
    · obtain ⟨t, ht⟩ := hfin f
      exact t.finite_toSet.subset fun i hi ↦ by_contra fun h ↦
        hi ((congrArg _ (ht i h)).trans (map_zero _))
    · change ∑ᶠ i, ((cIndFunctor A H).map ((leg c i))).hom.hom
        (((cIndFunctor A H).map (pr i)).hom.hom f) = f
      obtain ⟨t, ht⟩ := hfin f
      rw [finsum_eq_sum_of_support_subset _ (s := t) fun i hi ↦
        by_contra fun h ↦ hi ((congrArg _ (ht i h)).trans (map_zero _))]
      refine cIndFunctor_obj_ext fun g ↦ ?_
      have hsupp : support (fun i ↦ ((leg c i)).hom.hom ((pr i).hom.hom (f.val.val g))) ⊆ t := by
        refine fun i hi ↦ by_contra fun h ↦ hi ?_
        have h0 := congr(($(ht i h)).val.val g)
        rw [cIndFunctor_map_hom_hom_apply_val_val] at h0
        exact (congrArg ((leg c i)).hom.hom h0).trans (map_zero _)
      rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
        ((finsum_eq_sum_of_support_subset _ hsupp).symm.trans (decomp _).2)
      exact (cIndFunctor_map_hom_hom_apply_val_val ((leg c i)) _ g).trans
        (congrArg ((leg c i)).hom.hom (cIndFunctor_map_hom_hom_apply_val_val (pr i) f g))

/-- **If `G ⧸ H` is compact, compact induction is smooth induction.** -/
noncomputable def cIndFunctorIsoIndFunctor [CompactSpace (G ⧸ H)] :
    cIndFunctor.{u, v, w} A H ≅ indFunctor.{u, v, w} A H :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (Rep.mkIso (Representation.Equiv.mk
    (LinearEquiv.ofEq _ _ (congrArg Subrepresentation.toSubmodule
      X.obj.ρ.compactInduction_eq_smoothVectors)) fun _ ↦ rfl))) fun f ↦
    ObjectProperty.hom_ext _ <| Rep.hom_ext <| DFunLike.ext _ _ fun x ↦
      Subtype.ext <| Subtype.ext <| funext fun g ↦
        (cIndFunctor_map_hom_hom_apply_val_val f x g).trans
          (indFunctor_map_hom_hom_apply_val_val f
            ⟨x.val, (Representation.mem_compactInduction_iff.1 x.property).1⟩ g).symm

-- As for `indFunctor`, these are not `@[simp]`: `simp` first normalizes the functor objects in
-- the types of their left-hand sides.

/-- The isomorphism from compact to smooth induction does not change the underlying function. -/
theorem cIndFunctorIsoIndFunctor_hom_app_apply [CompactSpace (G ⧸ H)]
    (X : SmoothRep.{max v w} A H) (f : ((cIndFunctor A H).obj X).obj) (g : G) :
    ((cIndFunctorIsoIndFunctor.hom.app X).hom.hom f).val.val g = f.val.val g := by
  unfold cIndFunctorIsoIndFunctor
  rfl

/-- The inverse of the isomorphism from compact to smooth induction does not change the underlying
function. -/
theorem cIndFunctorIsoIndFunctor_inv_app_apply [CompactSpace (G ⧸ H)]
    (X : SmoothRep.{max v w} A H) (f : ((indFunctor A H).obj X).obj) (g : G) :
    ((cIndFunctorIsoIndFunctor.inv.app X).hom.hom f).val.val g = f.val.val g := by
  unfold cIndFunctorIsoIndFunctor
  rfl

/-- **Smooth induction preserves direct sums** if `G ⧸ H` is compact. -/
instance preservesColimitsOfShape_discrete_indFunctor [CompactSpace (G ⧸ H)] (α : Type w) :
    PreservesColimitsOfShape (Discrete α) (indFunctor.{u, v, max v w} A H) :=
  preservesColimitsOfShape_of_natIso cIndFunctorIsoIndFunctor

end TauCeti.SmoothRep
