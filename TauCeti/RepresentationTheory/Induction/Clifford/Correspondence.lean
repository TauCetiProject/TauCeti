/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Clifford.LiesOver
public import TauCeti.RepresentationTheory.Induction.Mackey.Split
public import TauCeti.RepresentationTheory.Isotypic

/-!
# Induction from the inertia group

Let `N` be a normal subgroup of a group `G`, let `V` be an irreducible finite-dimensional
representation of `N` over a field, and let `T = inertia V` be its inertia group. An irreducible
representation `U` of `T` **lies over** `V` when there is a nonzero intertwiner `V ⟶ Res_N U`
(`FDRep.LiesOver`). For two such representations `A` and `B`, all Mackey intertwining spaces
outside `T` vanish. This holds over every field, without any finiteness assumption on `G` or `N`.

Two facts about restriction to `N` give the vanishing.

* The images of the intertwiners `V → Res_N U` span `U`
  (`FDRep.LiesOver.isotypicComponent_eq_top`). Their span is stable under `T`, because
  translating such an image by `t ∈ T` gives the image of an intertwiner out of `{}^t V ≅ V`; it
  is nonzero because `U` lies over `V`; and `U` is irreducible, so the span is everything.
* A nonzero Mackey intertwiner at `s` is nonzero on some copy of `V` in `Res_N A`, giving a
  nonzero map `V → {}^s(Res_N B)`. Since `Res_N B` is `V`-isotypic, its maps to `V` separate
  vectors (`Representation.exists_intertwiningMap_apply_ne_zero_of_isotypicComponent_eq_top`).
  Twisting a separating map by `s` gives a nonzero composite `V → {}^s V`, so Schur's lemma
  puts `s` in `T` (`Representation.IntertwiningMap.mem_inertia`).

For finite `G` over an algebraically closed field of characteristic zero, the Mackey criterion
`TauCeti.simple_indFDRep_iff` then gives irreducibility of `Ind_T^G U`.

## Main statements

* `FDRep.LiesOver.isotypicComponent_eq_top`: the `V`-isotypic component of `Res_N U` is all of
  `U` when `U` is irreducible and lies over `V`.
* `FDRep.subsingleton_hom_res_mackeyToH_of_not_mem_inertia`: an off-inertia Mackey
  intertwining space between two irreducibles lying over `V` is trivial.
* `FDRep.simple_indFDRep_of_inertia`: **induction from the inertia group preserves
  irreducibility** for representations lying over `V` in the finite, algebraically closed
  characteristic-zero case.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Theorem 6.11.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory, Vol. I*, §11.
-/

public section

open CategoryTheory
open scoped Pointwise
open Representation (IntertwiningMap)

universe u

namespace FDRep

open TauCeti

section Inertia

variable {k G : Type u} [Field k] [Group G] {N : Subgroup G} [N.Normal]

/-- **The images of intertwiners from `V` span a representation of the inertia group lying over
`V`.**  If `U` is an irreducible representation of the inertia group of `V` and some intertwiner
`V → Res_N U` is nonzero, then the images of all such intertwiners span `U`. -/
private theorem iSup_range_intertwiningMap_inertia_eq_top (V : FDRep k N)
    (U : FDRep k (inertia V))
    [Simple U] (f : IntertwiningMap V.ρ (U.ρ.comp (Subgroup.inclusion (le_inertia V))))
    (hf : f ≠ 0) :
    ⨆ g : IntertwiningMap V.ρ (U.ρ.comp (Subgroup.inclusion (le_inertia V))),
      LinearMap.range g.toLinearMap = ⊤ := by
  have hU := FDRep.isIrreducible_of_simple U
  set J := ⨆ g : IntertwiningMap V.ρ (U.ρ.comp (Subgroup.inclusion (le_inertia V))),
    LinearMap.range g.toLinearMap
  -- `J` is stable under the inertia group: translating the image of `g` by `t` gives the image of
  -- `ρ t ∘ g ∘ ε`, where `ε` is the automorphism of `V` witnessing `{}^t V ≅ V`.
  have hstable (t : inertia V) {x : U} (hx : x ∈ J) : U.ρ t x ∈ J := by
    obtain ⟨ε, hε⟩ := mem_inertia_iff_exists_linearEquiv.mp (inv_mem t.property)
    let g' (g : IntertwiningMap V.ρ (U.ρ.comp (Subgroup.inclusion (le_inertia V)))) :
        IntertwiningMap V.ρ (U.ρ.comp (Subgroup.inclusion (le_inertia V))) :=
      LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        (U.ρ t ∘ₗ g.toLinearMap ∘ₗ ε.toLinearMap) fun n v => by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              IntertwiningMap.coe_toLinearMap,
            hε, IntertwiningMap.isIntertwining, MonoidHom.coe_comp, Function.comp_apply]
          rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
          congr 2
          exact Subtype.ext (by simp [mul_assoc])
    refine Submodule.iSup_induction _ (motive := fun x => U.ρ t x ∈ J) hx ?_ ?_ ?_
    · rintro g _ ⟨v, rfl⟩
      have hv : U.ρ t (g.toLinearMap v) = g' g (ε.symm v) := by
        simp [g']
      rw [hv]
      exact Submodule.mem_iSup_of_mem (g' g) (LinearMap.mem_range_self _ _)
    · simp
    · intro x y hx hy
      rw [map_add]
      exact J.add_mem hx hy
  let S : Subrepresentation U.ρ := ⟨J, fun t _ hx => hstable t hx⟩
  rcases hU.eq_bot_or_eq_top S with h | h
  · refine absurd (IntertwiningMap.ext (LinearMap.ext fun v => ?_)) hf
    have hv : f v ∈ S.toSubmodule := Submodule.mem_iSup_of_mem f (LinearMap.mem_range_self _ v)
    rw [h] at hv
    exact hv
  · exact congrArg Subrepresentation.toSubmodule h

/-- If an irreducible representation `U` of `inertia V` lies over `V`, the images of all
intertwiners from `V` to the restriction of `U` to `N` span `U`. In particular, for simple `V`
the restriction is semisimple and isotypic of type `V` by
`Representation.isotypicComponent_eq_top_iff`. -/
theorem LiesOver.isotypicComponent_eq_top {V : FDRep k N} {U : FDRep k (inertia V)}
    [Simple U] (hU : U.LiesOver (Subgroup.inclusion (le_inertia V)) V) :
    Representation.isotypicComponent (U.ρ.comp (Subgroup.inclusion (le_inertia V))) V.ρ = ⊤ := by
  obtain ⟨f, hf⟩ := liesOver_iff.mp hU
  let ι := Subgroup.inclusion (le_inertia V)
  let R : FDRep k N := (Action.res (FGModuleCat k) ι).obj U
  -- `ι` is not a subgroup subtype, so `Subgroup.resFDRep_ρ` does not apply. Restriction
  -- keeps the carrier and acts at `n` by `U.ρ (ι n)`.
  have hres : R.ρ = U.ρ.comp ι := by
    ext n x
    rfl
  -- Transport nontriviality, without transporting the additive structure on the Hom space.
  have e := (forget₂HomLinearEquiv V R).symm.toEquiv.trans Rep.homEquiv
  rw [forget₂_ρ V, (forget₂_ρ R).trans hres] at e
  have : Nontrivial (IntertwiningMap V.ρ (U.ρ.comp ι)) :=
    e.nontrivial_congr.mp (nontrivial_of_ne f 0 hf)
  obtain ⟨g, hg⟩ := exists_ne (0 : IntertwiningMap V.ρ (U.ρ.comp ι))
  rw [Representation.isotypicComponent_def]
  exact V.iSup_range_intertwiningMap_inertia_eq_top U g hg

/-- A linear map out of an irreducible representation of `inertia V` lying over `V` is zero if it
vanishes on the image of every intertwiner from `V` to the restriction to `N`. -/
theorem linearMap_eq_zero_of_comp_intertwiningMap_eq_zero (V : FDRep k N)
    (U : FDRep k (inertia V)) [Simple U]
    (hU : U.LiesOver (Subgroup.inclusion (le_inertia V)) V)
    {W : Type*} [AddCommMonoid W] [Module k W] (l : U →ₗ[k] W)
    (hl : ∀ g : IntertwiningMap V.ρ
      (U.ρ.comp (Subgroup.inclusion (le_inertia V))), l ∘ₗ g.toLinearMap = 0) :
    l = 0 := by
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← hU.isotypicComponent_eq_top,
    Representation.isotypicComponent_le_iff]
  exact fun g ↦ LinearMap.range_le_ker_iff.mpr (hl g)

/-- On the normal subgroup `N`, a Mackey intertwiner at `s` intertwines the restriction of its
source to `N` with the conjugate by `s` of the restriction of its target: the Mackey subgroup
contains `N`, and on `N` the map `TauCeti.mackeyToH` is conjugation by `s⁻¹`. -/
theorem mackey_hom_apply_inclusion {V : FDRep k N} {A B : FDRep k (inertia V)} {s : G}
    (φ : Subgroup.resFDRep ((mackeySubgroup s (inertia V) (inertia V)).subgroupOf (inertia V)) A ⟶
      (Action.res (FGModuleCat k) (mackeyToH s (inertia V) (inertia V))).obj B)
    (n : N) (a : A) :
    φ.hom.hom.hom (A.ρ (Subgroup.inclusion (le_inertia V) n) a) =
      B.ρ (Subgroup.inclusion (le_inertia V) (MulAut.conjNormal s⁻¹ n)) (φ.hom.hom.hom a) := by
  have hn : ((Subgroup.inclusion (le_inertia V) n : inertia V) : G) ∈ mackeySubgroup s _ _ :=
    mem_mackeySubgroup_iff.mpr ⟨le_inertia V n.property, le_inertia V (by
      simpa using (inferInstance : N.Normal).conj_mem' _ n.property s)⟩
  have hy : mackeyToH s _ _ ⟨_, Subgroup.mem_subgroupOf.mpr hn⟩ =
      Subgroup.inclusion (le_inertia V) (MulAut.conjNormal s⁻¹ n) :=
    Subtype.ext (by simp)
  have h := congrArg (fun χ => χ.hom.hom a) (φ.comm ⟨_, Subgroup.mem_subgroupOf.mpr hn⟩)
  simp only [FGModuleCat.obj_carrier, ObjectProperty.FullSubcategory.comp_hom,
    ModuleCat.hom_comp, FDRep.hom_hom_action_ρ, LinearMap.coe_comp] at h
  have hres (y) : FDRep.ρ ((Action.res (FGModuleCat k) (mackeyToH s _ _)).obj B) y =
      B.ρ (mackeyToH s (inertia V) (inertia V) y) := by
    rw [← FDRep.hom_hom_action_ρ, ← FDRep.hom_hom_action_ρ, Action.res_obj_ρ]
    exact congrArg (fun f : End B.V => f.asHom.hom.hom)
      (MonoidHom.comp_apply (Action.ρ B) (mackeyToH s (inertia V) (inertia V)) y)
  rw [hres, hy] at h
  exact h

/-- **A nonzero intertwiner into a conjugate of a representation lying over `V`.**  If `B` is an
irreducible representation of the inertia group of `V` lying over `V`, and some intertwiner from
`V` to the conjugate by `s` of the restriction of `B` to `N` is nonzero, then `s ∈ inertia V`. -/
private theorem mem_inertia_of_intertwiningMap_conj_ne_zero
    {V : FDRep k N} [Simple V] {B : FDRep k (inertia V)} [Simple B]
    (hB : B.LiesOver (Subgroup.inclusion (le_inertia V)) V) {s : G}
    (h : IntertwiningMap V.ρ ((B.ρ.comp (Subgroup.inclusion (le_inertia V))).comp
      (MulAut.conjNormal s⁻¹).toMonoidHom)) (hh : h ≠ 0) : s ∈ inertia V := by
  have := FDRep.isIrreducible_of_simple V
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hh
  obtain ⟨p, hp⟩ :=
    Representation.exists_intertwiningMap_apply_ne_zero_of_isotypicComponent_eq_top
      hB.isotypicComponent_eq_top hv
  -- Precomposing both actions with `n ↦ s⁻¹ n s` turns `p` into a map to `{}^s V`.
  let c := (MulAut.conjNormal s⁻¹ : MulAut N).toMonoidHom
  let q := (p.res c).comp h
  have hq : q ≠ 0 := by
    intro hz
    apply hp
    calc
      p (h v) = (p.res c) (h v) := (congrFun (p.coe_res c) (h v)).symm
      _ = q v := (IntertwiningMap.comp_apply _ _ _ (p.res c) h v).symm
      _ = 0 := (DFunLike.congr_fun hz v).trans
        (congrFun (IntertwiningMap.coe_zero V.ρ (V.ρ.comp c)) v)
  exact q.mem_inertia (g := s) hq

/-- **Off-inertia Mackey terms vanish.** If `A` and `B` are irreducible representations of the
inertia group of `V`, both lying over `V`, then an intertwiner from the relevant restriction of
`A` to the Mackey conjugate of `B` is zero whenever the representative is outside `inertia V`. -/
theorem subsingleton_hom_res_mackeyToH_of_not_mem_inertia
    (V : FDRep k N) [Simple V]
    (A B : FDRep k (inertia V)) [Simple A] [Simple B]
    (hA : A.LiesOver (Subgroup.inclusion (le_inertia V)) V)
    (hB : B.LiesOver (Subgroup.inclusion (le_inertia V)) V)
    {s : G} (hs : s ∉ inertia V) :
    Subsingleton
      (Subgroup.resFDRep ((mackeySubgroup s (inertia V) (inertia V)).subgroupOf (inertia V)) A ⟶
        (Action.res (FGModuleCat k) (mackeyToH s (inertia V) (inertia V))).obj B) := by
  refine subsingleton_of_forall_eq 0 fun φ => ?_
  suffices φ.hom.hom.hom = 0 from Action.Hom.ext (FGModuleCat.hom_ext this)
  -- `Subgroup.resFDRep` and `Action.res` keep the carriers of `A` and `B`, so `φ` is a linear map
  -- `A → B`.
  let f : A →ₗ[k] B := φ.hom.hom.hom
  refine linearMap_eq_zero_of_comp_intertwiningMap_eq_zero V A hA f fun g => ?_
  by_contra hg
  -- On `N`, `f` intertwines `Res_N A` with the conjugate by `s` of `Res_N B`.
  have hf (n : N) (a : A) : f (A.ρ (Subgroup.inclusion (le_inertia V) n) a) =
      B.ρ (Subgroup.inclusion (le_inertia V) (MulAut.conjNormal s⁻¹ n)) (f a) :=
    mackey_hom_apply_inclusion φ n a
  let h : IntertwiningMap V.ρ ((B.ρ.comp (Subgroup.inclusion (le_inertia V))).comp
      (MulAut.conjNormal s⁻¹).toMonoidHom) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (f ∘ₗ g.toLinearMap) fun n v => by
      simp [IntertwiningMap.isIntertwining, hf]
  exact hs (mem_inertia_of_intertwiningMap_conj_ne_zero hB h fun hzero =>
    hg (LinearMap.ext fun v => DFunLike.congr_fun hzero v))

end Inertia

section Criterion

variable {k G : Type u} [Field k] [Group G] [Finite G] [IsAlgClosed k] [CharZero k]
  {N : Subgroup G} [N.Normal]

/-- **Induction from the inertia group preserves irreducibility.**  Let `V` be an irreducible
representation of a normal subgroup `N` of a finite group `G`, over an algebraically closed field
of characteristic zero, and let `U` be an irreducible representation of the inertia group of `V`
lying over `V`, that is, with a nonzero intertwiner from `V` to the restriction of `U` to `N`.
Then the representation of `G` induced from `U` is irreducible.
-/
theorem simple_indFDRep_of_inertia (V : FDRep k N) [Simple V] (U : FDRep k (inertia V))
    [Simple U] (hU : U.LiesOver (Subgroup.inclusion (le_inertia V)) V) :
    Simple (indFDRep U) := by
  refine (simple_indFDRep_iff U).mpr ⟨inferInstance, fun s hs => ?_⟩
  exact (mackeyDisjoint_iff_subsingleton U s).mpr
    (subsingleton_hom_res_mackeyToH_of_not_mem_inertia V U U hU hU hs)

end Criterion

end FDRep
