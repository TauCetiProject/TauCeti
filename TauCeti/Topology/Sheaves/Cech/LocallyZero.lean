/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.CategoryTheory.Limits.Lattice
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Refinement
public import TauCeti.Topology.Sheaves.Cech.Colimit
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Čech cohomology of locally zero presheaves

Let `P` be a presheaf of modules on a paracompact normal space `X` (for instance a paracompact
Hausdorff space, such as a compact Hausdorff space) such that `P(∅) = 0` and every section of `P`
is locally zero: a section over `W` restricts to zero on some neighborhood of each point of `W`.
This holds when the sheafification of `P` vanishes. Then the Čech cohomology of `P` vanishes in
every degree.

In fact every Čech cochain of every open cover, cocycle or not, is killed by a refinement
(`TauCeti.Topology.exists_cechComplexMap_f_eq_zero_of_locally_eq_zero`). Shrink the cover to a
locally finite open cover `V i ⊆ U i`, which paracompactness provides. Each point `x` lies in only
finitely many `V i`, so it has a neighborhood on which every component of the cochain, at a tuple
of indices whose members `V i` all contain `x`, restricts to zero. On a normal space there is a
point-neighborhood refinement by such neighborhoods `W x ⊆ V (r x)` for which `x ∈ V (r z)` whenever
`W x` meets `W z` (`TauCeti.Topology.PointOpenCover.exists_refinement_mem_of_mem_of_mem`). If
`W x₀ ∩ ⋯ ∩ W xₙ` is nonempty, then `x₀` lies in every `V (r xₖ)`, so the component at
`(r x₀, …, r xₙ)` vanishes on `W x₀`, which contains the intersection. If the intersection is
empty, the restricted component lies in `P(∅) = 0`.

The hypothesis `P(∅) = 0` cannot be dropped: on a two-point discrete space, the presheaf with
`P(∅) = ℤ` and all other values zero has zero sheafification but nonzero degree `1` Čech
cohomology. These vanishing results are the input for comparing the Čech cohomology of a presheaf
with that of its sheafification.

The same argument applies when the sections are only locally zero at the points of a set `Z`:
the refined cochain then vanishes on the members of the refinement at the points of `Z`
(`TauCeti.Topology.exists_cechComplexMap_f_map_eq_zero_of_locally_eq_zero_on`). This is the input
for shrinking the supports of Čech classes away from the points where the stalks vanish
(`TauCeti.Topology.Sheaves.Cech.Supports.Shrinking`).

In degree `0` no hypothesis on `X` or on `P(∅)` is needed, since a degree `0` cochain has one
component for each member of the cover, and each member of a point-neighborhood cover contains its
point: shrinking every member to a neighborhood of its point on which the component vanishes kills
the cochain. This is proved for presheaves of abelian groups, the coefficients of sheaf cohomology.

## Main results

* `TauCeti.Topology.exists_cechComplexMap_f_map_eq_zero_of_locally_eq_zero_on`: every Čech cochain
  of a presheaf locally zero at the points of a set `Z`, with `P(∅) = 0`, for any small open cover
  of a paracompact normal space, restricts to zero, after some point-neighborhood refinement, on
  the members of the refinement at the points of `Z`.
* `TauCeti.Topology.exists_cechComplexMap_f_eq_zero_of_locally_eq_zero`: every Čech cochain of a
  locally zero presheaf with `P(∅) = 0`, for any small open cover of a paracompact normal space, is
  killed by some point-neighborhood refinement.
* `TauCeti.Topology.isZero_cechCohomology_obj_of_locally_eq_zero`: such a presheaf has zero Čech
  cohomology in every degree.
* `TauCeti.Topology.isZero_cechCohomology_obj_of_isZero_sheafify`: a presheaf of modules with
  `P(∅) = 0` and zero sheafification has zero Čech cohomology in every degree.
* `TauCeti.Topology.exists_cechComplexMap_f_zero_eq_zero_of_locally_eq_zero` and
  `TauCeti.Topology.isZero_cechCohomology_zero_obj_of_locally_eq_zero`: on an arbitrary space, a
  locally zero presheaf of abelian groups has its degree `0` cochains killed by refinements, and
  zero degree `0` Čech cohomology.

## References

* The Stacks Project, Cohomology of Sheaves, the shrinking argument in the proof of
  Lemma 20.16.2 (tag 09V2).
* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958, Chapter II, §5.10,
  for the shrinking argument on paracompact spaces.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe u

namespace TauCeti.Topology

section Paracompact

variable {X : TopCat.{u}} [ParacompactSpace X] [NormalSpace X] {R : Type u} [Ring R]
  (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R)

/-- **Cochains of a presheaf locally zero at the points of a set die near that set after
refinement.** Let `P` be a presheaf of modules on a paracompact normal space with `P(∅) = 0`, and
`Z` a set of points such that every section of `P` restricts to zero on a neighborhood of each point
of `Z` in its domain. Then every degree `n` Čech cochain of `P` for a small open cover `U` has a
point-neighborhood refinement `V` along which each of its components, at a tuple `b` of points,
restricts to zero on the intersection of its domain with the member `V z` of every point `z ∈ Z`.

For `Z` the whole space the components vanish themselves
(`TauCeti.Topology.exists_cechComplexMap_f_eq_zero_of_locally_eq_zero`). -/
theorem exists_cechComplexMap_f_map_eq_zero_of_locally_eq_zero_on (h₀ : IsZero (P.obj (op ⊥)))
    (Z : Set X) (hP : ∀ (W : Opens X) (s : P.obj (op W)) (x : X), x ∈ W → x ∈ Z →
      ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧ P.map (homOfLE hVW).op s = 0)
    {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U) (n : ℕ)
    (c : ((cechComplexFunctor U).obj P).X n) :
    ∃ (V : PointOpenCover X) (φ : V.toFormalCoproduct ⟶ FormalCoproduct.mk _ U),
      ∀ (b : Fin (n + 1) → X) (z : X), z ∈ Z →
        P.map (homOfLE (inf_le_left : (∏ᶜ fun j ↦ V.opens (b j) : Opens X) ⊓ V.opens z ≤ _)).op
          (Pi.π (fun b : Fin (n + 1) → X ↦ P.obj (op (∏ᶜ fun j ↦ V.opens (b j)))) b
            ((TauCeti.CategoryTheory.cechComplexMap P φ).f n c)) = 0 := by
  classical
  -- shrink `U` to a locally finite open cover `V i ⊆ U i`
  obtain ⟨v, hvo, hvU, hvf, hvu⟩ := precise_refinement (fun i ↦ (U i : Set X))
    (fun i ↦ (U i).isOpen) hU.iSup_set_eq_univ
  let V (i : ι) : Opens X := ⟨v i, hvo i⟩
  have hVU (i : ι) : V i ≤ U i := hvu i
  -- at a point of `Z` in the intersection of members of `U`, the component of `c` at their tuple
  -- vanishes on a neighborhood `O a x` of the point
  choose O hOU hxO hO using fun (a : Fin (n + 1) → ι) (x : X)
    (hx : x ∈ (∏ᶜ fun j ↦ U (a j) : Opens X)) (hxZ : x ∈ Z) ↦
      hP _ (Pi.π (fun b : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (b j)))) a c) x hx hxZ
  -- at a point `x` of `Z`, the points lying in `O a x` for each of the finitely many tuples `a`
  -- of members of `V` containing `x` form a neighborhood of `x`
  have hN (x : X) : ∀ᶠ y in 𝓝 x, ∀ (hxZ : x ∈ Z) a hx, (∀ j, x ∈ V (a j)) → y ∈ O a x hx hxZ := by
    by_cases hxZ : x ∈ Z
    · have hfin : {a : Fin (n + 1) → ι | ∀ j, x ∈ V (a j)}.Finite :=
        (Set.Finite.pi (t := fun _ ↦ {i | x ∈ v i}) fun _ ↦ hvf.point_finite x).subset
          fun a ha j _ ↦ ha j
      filter_upwards [(hfin.eventually_all (p := fun a y ↦ ∀ hx, y ∈ O a x hx hxZ)).2 fun a _ ↦
        Filter.eventually_all.2 fun hx ↦ (O a x hx hxZ).isOpen.eventually_mem (hxO a x hx hxZ)]
        with y hy _ a hx ha using hy a ha hx
    · exact Filter.Eventually.of_forall fun _ h ↦ (hxZ h).elim
  obtain ⟨W, r, hWU, hWW⟩ := PointOpenCover.exists_refinement_mem_of_mem_of_mem V
    (.of_sets hvo hvU) hvf hN
  let φ : W.toFormalCoproduct ⟶ FormalCoproduct.mk _ U :=
    ⟨fun x ↦ r x, fun x ↦ homOfLE ((hWU x).1.trans (hVU _))⟩
  refine ⟨W, φ, fun b z hz ↦ ?_⟩
  -- the component at `b` is the component of `c` at `r ∘ b`, restricted. The rewriting is phrased
  -- through `congr_hom`: the projection at `b` is `Pi.π _ b` only up to unfolding the index type
  -- `(FormalCoproduct.cech _).I` to `Fin (n + 1) → X`, so `rw [cechComplexMap_f_π]` fails with an
  -- application type mismatch at `b`, while `congr_hom` accepts the lemma up to definitional
  -- unfolding
  refine (congrArg (P.map _).hom
    (ConcreteCategory.congr_hom (TauCeti.CategoryTheory.cechComplexMap_f_π P φ n b) c)).trans ?_
  refine (congrArg (P.map _).hom (ConcreteCategory.comp_apply _ _ c)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
  by_cases hT : ∃ y, y ∈ ((∏ᶜ fun j ↦ W.opens (b j) : Opens X) ⊓ W.opens z)
  · obtain ⟨y, hyb, hyz⟩ := hT
    have hyb (j : Fin (n + 1)) : y ∈ W.opens (b j) :=
      leOfHom (Pi.π (fun j ↦ W.opens (b j)) j) hyb
    -- the point `z` lies in every member `V (r (b j)) ⊆ U (r (b j))`
    have hzV (j : Fin (n + 1)) : z ∈ V (r (b j)) := hWW z y (b j) hyz (hyb j)
    have hzb : z ∈ (∏ᶜ fun j ↦ U (r (b j)) : Opens X) := by
      rw [CompleteLattice.finite_product_eq_finset_univ_inf, ← SetLike.mem_coe,
        Opens.coe_finset_inf]
      simpa using fun j ↦ hVU _ (hzV j)
    -- so the component vanishes on `W z`, which contains the intersection
    have hTO : (∏ᶜ fun j ↦ W.opens (b j) : Opens X) ⊓ W.opens z ≤ O (fun j ↦ r (b j)) z hzb hz :=
      inf_le_right.trans fun y hy ↦ (hWU z).2 hy hz _ hzb hzV
    have hcomp : P.map (Limits.Pi.map fun j ↦ φ.φ (b j)).op ≫
        P.map (homOfLE (inf_le_left : (∏ᶜ fun j ↦ W.opens (b j) : Opens X) ⊓ W.opens z ≤ _)).op =
          P.map (homOfLE (hOU _ z hzb hz)).op ≫ P.map (homOfLE hTO).op := by
      rw [← P.map_comp, ← P.map_comp]
      exact congrArg P.map (Subsingleton.elim _ _)
    refine (ConcreteCategory.congr_hom hcomp _).trans ((ConcreteCategory.comp_apply _ _ _).trans ?_)
    exact (congrArg (P.map (homOfLE hTO).op).hom (hO _ z hzb hz)).trans (map_zero _)
  · -- an empty intersection has no nonzero sections
    have : IsZero (P.obj (op ((∏ᶜ fun j ↦ W.opens (b j) : Opens X) ⊓ W.opens z))) := by
      rwa [show (∏ᶜ fun j ↦ W.opens (b j) : Opens X) ⊓ W.opens z = ⊥ from
        eq_bot_iff.2 fun y hy ↦ (hT ⟨y, hy⟩).elim]
    exact (ModuleCat.subsingleton_of_isZero this).elim _ _

/-- **Cochains of a locally zero presheaf die after refinement.** Let `P` be a presheaf of modules
on a paracompact normal space with `P(∅) = 0`, every section of which restricts to zero on a
neighborhood of each point of its domain. Then every degree `n` Čech cochain of `P` for a small
open cover `U` is sent to zero by the map induced by some point-neighborhood refinement of `U`. -/
theorem exists_cechComplexMap_f_eq_zero_of_locally_eq_zero (h₀ : IsZero (P.obj (op ⊥)))
    (hP : ∀ (W : Opens X) (s : P.obj (op W)) (x : X), x ∈ W →
      ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧ P.map (homOfLE hVW).op s = 0)
    {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U) (n : ℕ)
    (c : ((cechComplexFunctor U).obj P).X n) :
    ∃ (V : PointOpenCover X) (φ : V.toFormalCoproduct ⟶ FormalCoproduct.mk _ U),
      (TauCeti.CategoryTheory.cechComplexMap P φ).f n c = 0 := by
  obtain ⟨V, φ, hc⟩ := exists_cechComplexMap_f_map_eq_zero_of_locally_eq_zero_on P h₀ Set.univ
    (fun W s x hx _ ↦ hP W s x hx) U hU n c
  refine ⟨V, φ, ?_⟩
  -- it suffices to show that the component at every tuple `b` of points vanishes; as above, the
  -- projection at `⟨b⟩` is `Pi.π _ b` only up to unfolding the index type
  refine Concrete.isLimit_ext _ (productIsProduct
    fun b : Fin (n + 1) → X ↦ P.obj (op (∏ᶜ fun j ↦ V.opens (b j)))) _ _ fun ⟨b⟩ ↦ ?_
  refine Eq.trans ?_ (map_zero _).symm
  -- the intersection lies in the member at its first point, so restricting the component to its
  -- intersection with that member and back loses nothing
  have hle : (∏ᶜ fun j ↦ V.opens (b j) : Opens X) ≤ (∏ᶜ fun j ↦ V.opens (b j) : Opens X) ⊓
      V.opens (b 0) :=
    le_inf le_rfl (leOfHom (Pi.π (fun j ↦ V.opens (b j)) 0))
  have hid : homOfLE hle ≫ homOfLE inf_le_left = 𝟙 (∏ᶜ fun j ↦ V.opens (b j) : Opens X) :=
    Subsingleton.elim _ _
  have key (s : P.obj (op (∏ᶜ fun j ↦ V.opens (b j) : Opens X)))
      (hs : P.map (homOfLE (inf_le_left : (∏ᶜ fun j ↦ V.opens (b j) : Opens X) ⊓
        V.opens (b 0) ≤ _)).op s = 0) : s = 0 := by
    have := congrArg (P.map (homOfLE hle).op).hom hs
    rwa [map_zero, ← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp, hid, op_id, P.map_id,
      ConcreteCategory.id_apply] at this
  -- the component is the projection at `b` only up to unfolding, which `exact` accepts
  exact key _ (hc b (b 0) trivial)

/-- **Locally zero presheaves have no Čech cohomology.** On a paracompact normal space, a presheaf
of modules with `P(∅) = 0`, every section of which restricts to zero on a neighborhood of each point
of its domain, has zero Čech cohomology in every degree. -/
theorem isZero_cechCohomology_obj_of_locally_eq_zero (h₀ : IsZero (P.obj (op ⊥)))
    (hP : ∀ (W : Opens X) (s : P.obj (op W)) (x : X), x ∈ W →
      ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧ P.map (homOfLE hVW).op s = 0) (n : ℕ) :
    IsZero ((cechCohomology X (ModuleCat.{u} R) n).obj P) := by
  refine TauCeti.CategoryTheory.isZero_cechCohomology_obj_of_forall_exists_cechComplexMap_f_eq_zero
    _ _ n (forget₂ _ AddCommGrpCat) P fun U c ↦ ?_
  obtain ⟨V, φ, hc⟩ :=
    exists_cechComplexMap_f_eq_zero_of_locally_eq_zero P h₀ hP U.opens U.isOpenCover n c
  exact ⟨V, ⟨φ⟩, φ, hc⟩

/-- **Presheaves with zero sheafification have no Čech cohomology.** On a paracompact normal space,
for instance a compact or a paracompact Hausdorff space, a presheaf of modules `P` with
`P(∅) = 0` whose sheafification vanishes has zero Čech cohomology in every degree. The hypothesis
`P(∅) = 0` is needed: the Čech complex of a cover sees the values of `P` on empty intersections. -/
theorem isZero_cechCohomology_obj_of_isZero_sheafify
    [HasWeakSheafify (Opens.grothendieckTopology X) (ModuleCat.{u} R)]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective (ModuleCat.{u} R)]
    (h₀ : IsZero (P.obj (op ⊥))) (hP : IsZero (sheafify (Opens.grothendieckTopology X) P))
    (n : ℕ) : IsZero ((cechCohomology X (ModuleCat.{u} R) n).obj P) := by
  refine isZero_cechCohomology_obj_of_locally_eq_zero P h₀ (fun W s x hx ↦ ?_) n
  -- `s` and `0` have the same image in the zero sheafification, so they agree locally
  obtain ⟨V, f, hf, hxV⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (toSheafify (Opens.grothendieckTopology X) P) s 0
    ((ModuleCat.subsingleton_of_isZero (hP.obj _)).elim _ _) x hx
  exact ⟨V, leOfHom f, hxV, hf.trans (map_zero _)⟩

end Paracompact

/-! ### Degree zero on arbitrary spaces -/

section DegreeZero

variable {X : TopCat.{u}}

/-- **Degree `0` cochains of a locally zero presheaf die after refinement.** Let `P` be a presheaf
of abelian groups on any topological space, every section of which restricts to zero on a
neighborhood of each point of its domain. Then every degree `0` Čech cochain of `P` for a
point-neighborhood cover `U` is sent to zero by the map induced by some point-neighborhood
refinement of `U`. -/
theorem exists_cechComplexMap_f_zero_eq_zero_of_locally_eq_zero
    (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (hP : ∀ (W : Opens X) (s : P.obj (op W)) (x : X), x ∈ W →
      ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧ P.map (homOfLE hVW).op s = 0)
    (U : PointOpenCover X) (c : ((cechComplexFunctor U.opens).obj P).X 0) :
    ∃ (V : PointOpenCover X) (φ : V.toFormalCoproduct ⟶ U.toFormalCoproduct),
      (TauCeti.CategoryTheory.cechComplexMap P φ).f 0 c = 0 := by
  -- the component of `c` at the constant tuple at `x` vanishes on a neighborhood `O x` of `x`
  have hx (x : X) : x ∈ (∏ᶜ fun _ : Fin 1 ↦ U.opens x : Opens X) :=
    leOfHom (Pi.lift fun _ ↦ 𝟙 (U.opens x)) (U.mem_opens x)
  choose O hOU hxO hO using fun x : X ↦
    hP _ (Pi.π (fun b : Fin 1 → X ↦ P.obj (op (∏ᶜ fun j ↦ U.opens (b j)))) (fun _ ↦ x) c) x (hx x)
  let V : PointOpenCover X := ⟨O, hxO⟩
  let φ : V.toFormalCoproduct ⟶ U.toFormalCoproduct :=
    ⟨id, fun x ↦ homOfLE ((hOU x).trans (leOfHom (Pi.π (fun _ : Fin 1 ↦ U.opens x) 0)))⟩
  refine ⟨V, φ, ?_⟩
  -- componentwise, as in `exists_cechComplexMap_f_eq_zero_of_locally_eq_zero`
  refine Concrete.isLimit_ext _ (productIsProduct
    fun b : Fin 1 → X ↦ P.obj (op (∏ᶜ fun j ↦ V.opens (b j)))) _ _ fun ⟨b⟩ ↦ ?_
  refine (ConcreteCategory.congr_hom (TauCeti.CategoryTheory.cechComplexMap_f_π P φ 0 b) c).trans
    (Eq.trans ?_ (map_zero _).symm)
  -- a tuple of length one is constant
  obtain ⟨x, rfl⟩ : ∃ x, b = fun _ ↦ x := ⟨b 0, funext fun j ↦ by rw [Subsingleton.elim j 0]⟩
  have : (Limits.Pi.map fun j ↦ φ.φ ((fun _ ↦ x : Fin 1 → X) j)) =
      homOfLE (leOfHom (Pi.π (fun _ : Fin 1 ↦ V.opens x) 0)) ≫ homOfLE (hOU x) :=
    Subsingleton.elim _ _
  rw [this, op_comp, P.map_comp]
  exact (congrArg (P.map _).hom (hO x)).trans (map_zero _)

/-- **Locally zero presheaves have no degree `0` Čech cohomology.** On any topological space, a
presheaf of abelian groups every section of which restricts to zero on a neighborhood of each
point of its domain has zero degree `0` Čech cohomology. Unlike the results above, neither
paracompactness nor a condition on `P(∅)` is needed: degree `0` cochains only see the members of a
cover, each of which contains its point. -/
theorem isZero_cechCohomology_zero_obj_of_locally_eq_zero (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (hP : ∀ (W : Opens X) (s : P.obj (op W)) (x : X), x ∈ W →
      ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧ P.map (homOfLE hVW).op s = 0) :
    IsZero ((cechCohomology X AddCommGrpCat.{u} 0).obj P) := by
  refine TauCeti.CategoryTheory.isZero_cechCohomology_obj_of_forall_exists_cechComplexMap_f_eq_zero
    _ _ 0 (𝟭 _) P fun U c ↦ ?_
  obtain ⟨V, φ, hc⟩ := exists_cechComplexMap_f_zero_eq_zero_of_locally_eq_zero P hP U c
  exact ⟨V, ⟨φ⟩, φ, hc⟩

end DegreeZero

end TauCeti.Topology
