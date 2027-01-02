/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Res

/-!
# Frobenius reciprocity for compact induction from an open subgroup

Let `H` be an open subgroup of a topological group `G`, `σ` a smooth representation of `H` and
`π` a smooth representation of `G`, over a ring `A`. Compact induction `c-Ind_H^G` is left
adjoint to restriction: `G`-maps `c-Ind_H^G σ → π` correspond to `H`-maps `σ → π|_H`.

The unit of the adjunction is the identity-coset embedding `σ → (c-Ind_H^G σ)|_H`, sending `w`
to the function supported on `H` with value `σ h w` at `h ∈ H`. A `G`-map `F` out of
`c-Ind_H^G σ` corresponds to its composite with this embedding. Conversely an `H`-map
`f : σ → π|_H` extends to `c-Ind_H^G σ` by
`Representation.IntertwiningMap.compactInductionLift`, which sends a compactly supported
function `φ` to the sum of the translates `π g (f (φ g⁻¹))` over the finitely many cosets `gH` in
its support; the extension is unique because the translates of identity-coset vectors span
`c-Ind_H^G σ`. Openness of `H` is
used for both: it makes the identity-coset functions smooth and the support of a compactly
supported function finite modulo `H`. For a closed subgroup that is not open, compact induction
is in general not left adjoint to restriction.

## Main definitions

* `Representation.compactInductionUnit hH`: the identity-coset embedding `σ → (c-Ind_H^G σ)|_H`,
  as an intertwining map.
* `Representation.compactInductionEvalOne σ`: evaluation at `1`, the `H`-map
  `(c-Ind_H^G σ)|_H → σ`.
* `TauCeti.SmoothRep.cIndUnit hH X`: the same embedding, as a morphism of smooth
  representations of `H`.
* `TauCeti.SmoothRep.cIndResAdjunction hH`: **Frobenius reciprocity for compact induction**,
  the adjunction `c-Ind_H^G ⊣ Res_H^G` between `SmoothRep A H` and `SmoothRep A G` for an open
  subgroup `H`.
* `TauCeti.SmoothRep.cIndEvalOne X`: evaluation at `1`, as a morphism of smooth representations.
* `TauCeti.SmoothRep.retractCIndFunctorCompResFunctor hH`: the identity functor is a retract of
  `Res_H^G ∘ c-Ind_H^G`, by the identity-coset embedding and evaluation at `1`.
* `TauCeti.SmoothRep.cIndResIsoOfEqTop`: for `H = G`, compact induction of the restriction of `π` to
  `H` is `π`, by evaluation at `1`.

## Main results

* `TauCeti.SmoothRep.cIndResAdjunction_homEquiv_apply`: a `G`-map `F : c-Ind_H^G σ → π`
  corresponds to `F ∘ cIndUnit`.
* `TauCeti.SmoothRep.cIndResAdjunction_homEquiv_symm_apply_hom_hom`: an `H`-map `σ → π|_H`
  corresponds to its extension `Representation.IntertwiningMap.compactInductionLift`.
* `TauCeti.SmoothRep.cIndResAdjunction_unit_app`: the unit is the identity-coset embedding.
* `Representation.compactInductionUnit_compactInductionEvalOne`: a vector that vanishes off `H` is
  the identity-coset vector of its value at `1`.
* `Representation.compactInductionUnit_bijective_of_eq_top`: for `H = G` the identity-coset
  embedding is bijective, and so is evaluation at `1` by
  `Representation.compactInductionEvalOne_bijective_of_eq_top`.
* `Representation.span_range_compactInduction_compactInductionUnit_eq_top`: the `G`-translates of
  the identity-coset vectors of a spanning set of `σ` span `c-Ind_H^G σ`.
* `Representation.IntertwiningMap.exists_compactInduction_extend`: for open subgroups `K ≤ H`, an
  intertwiner `c-Ind_K^H σ → π|_H` extends to `c-Ind_K^G σ → π` along the intertwiner
  `c-Ind_K^H σ → (c-Ind_K^G σ)|_H` that preserves identity-coset vectors.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4, Theorem 2.4.1(e).
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5, Proposition.
-/

public section

open CategoryTheory Representation

namespace Representation

variable {A G V W : Type*} [Semiring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W] {H : Subgroup G}
  {σ : Representation A H V} {τ : Representation A H W} [IsSmooth τ]

/-- The **identity-coset embedding** of a smooth representation `τ` of an open subgroup `H` into
the restriction of its compact induction, `w ↦ compactInductionOfSmooth hH _`: the function
supported on `H` with value `τ h w` at `h ∈ H`. -/
noncomputable def compactInductionUnit (hH : IsOpen (H : Set G)) :
    IntertwiningMap τ (τ.compactInduction.toRepresentation.comp H.subtype) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    { toFun w := compactInductionOfSmooth hH (IsSmooth.isOpen_stabilizer w)
      map_add' w w' := by
        classical
        refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
        simp only [Submodule.coe_add, Pi.add_apply, compactInductionOfSmooth_apply]
        by_cases hx : x ∈ H <;> simp [hx]
      map_smul' c w :=
        (compactInductionOfSmooth_smul hH _ c (IsSmooth.isOpen_stabilizer (c • w))).symm }
    fun h w ↦ by
      classical
      refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, compactInduction_apply_apply]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, compactInductionOfSmooth_apply]
      by_cases hx : x ∈ H
      · have hxh : x * h ∈ H := H.mul_mem hx h.property
        rw [dite_eq_left hx, dite_eq_left hxh, ← mul_apply_eq_comp, ← map_mul]
        -- `⟨x * h, _⟩ = ⟨x, hx⟩ * h` holds by definition of multiplication in `H`.
        rfl
      · rw [dite_eq_right hx, dite_eq_right (mt (H.mul_mem_cancel_right h.property).1 hx)]

/-- The identity-coset embedding sends `w` to its identity-coset vector
`compactInductionOfSmooth hH hw`, for any proof `hw` that the stabilizer of `w` is open. -/
theorem compactInductionUnit_apply (hH : IsOpen (H : Set G)) (w : W)
    (hw : IsOpen (τ.stabilizer w : Set H)) :
    compactInductionUnit hH w = compactInductionOfSmooth hH hw :=
  (rfl)

/-- The identity-coset embedding sends `w` to the function with value `τ x w` at `x ∈ H` and `0`
off `H`. -/
@[simp]
theorem compactInductionUnit_apply_val_val (hH : IsOpen (H : Set G)) (w : W) (x : G)
    [Decidable (x ∈ H)] :
    (compactInductionUnit (τ := τ) hH w).val.val x = if hx : x ∈ H then τ ⟨x, hx⟩ w else 0 :=
  compactInductionOfSmooth_apply hH _ x

/-- The identity-coset embedding is natural: compact induction of an intertwining map `φ` sends
the identity-coset vector of `v` to that of `φ v`. -/
theorem compactInductionMap_compactInductionUnit [IsSmooth σ] (hH : IsOpen (H : Set G))
    (φ : σ.IntertwiningMap τ) (v : V) :
    compactInductionMap φ (compactInductionUnit hH v) = compactInductionUnit hH (φ v) :=
  compactInductionMap_compactInductionOfSmooth hH φ _ _

/-- **Evaluation at `1`**, the `H`-map `c-Ind_H^G τ → τ`, for an arbitrary subgroup `H`. -/
noncomputable def compactInductionEvalOne (τ : Representation A H W) :
    IntertwiningMap (τ.compactInduction.toRepresentation.comp H.subtype) τ :=
  (τ.coindEvalOne H.subtype).comp (τ.compactInduction.subtype.res H.subtype)

omit [IsSmooth τ] in
/-- Evaluation at `1` sends `f` to `f 1`. -/
@[simp]
theorem compactInductionEvalOne_apply (f : τ.compactInduction.toSubmodule) :
    τ.compactInductionEvalOne f = f.val.val 1 := by
  rw [compactInductionEvalOne, IntertwiningMap.comp_apply, coindEvalOne_apply,
    IntertwiningMap.coe_res, Subrepresentation.coe_subtype]

/-- Evaluation at `1` is a retraction of the identity-coset embedding of an open subgroup. -/
theorem compactInductionEvalOne_compactInductionUnit (hH : IsOpen (H : Set G)) (w : W) :
    τ.compactInductionEvalOne (compactInductionUnit hH w) = w := by
  classical
  rw [compactInductionEvalOne_apply, compactInductionUnit_apply_val_val, dite_eq_left H.one_mem]
  exact congrArg (fun f ↦ f w) (map_one τ)

/-- A vector of `c-Ind_H^G τ` that vanishes off `H` is the identity-coset vector of its value
at `1`. -/
theorem compactInductionUnit_compactInductionEvalOne (hH : IsOpen (H : Set G))
    {f : τ.compactInduction.toSubmodule} (hf : ∀ g ∉ H, f.val.val g = 0) :
    compactInductionUnit hH (τ.compactInductionEvalOne f) = f := by
  classical
  refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  rw [compactInductionUnit_apply_val_val, compactInductionEvalOne_apply]
  split_ifs with hg
  · simpa using (mem_coindV.1 f.val.property ⟨g, hg⟩ 1).symm
  · exact (hf g hg).symm

/-- **Compact induction from the whole group.** For `H = G` and `τ` smooth, the identity-coset
embedding is bijective, so `c-Ind_G^G τ` is `τ`. -/
theorem compactInductionUnit_bijective_of_eq_top (hH : IsOpen (H : Set G)) (h : H = ⊤) :
    Function.Bijective (compactInductionUnit (τ := τ) hH) :=
  Function.bijective_iff_has_inverse.2 ⟨τ.compactInductionEvalOne,
    compactInductionEvalOne_compactInductionUnit hH, fun _ ↦
      compactInductionUnit_compactInductionEvalOne hH fun g hg ↦
        (hg (h ▸ Subgroup.mem_top g)).elim⟩

/-- For `H = G`, evaluation at `1` is bijective on compact induction. -/
theorem compactInductionEvalOne_bijective_of_eq_top (h : H = ⊤) :
    Function.Bijective τ.compactInductionEvalOne := by
  have hH : IsOpen (H : Set G) := by rw [h]; exact isOpen_univ
  refine (Function.Bijective.of_comp_iff τ.compactInductionEvalOne
    (compactInductionUnit_bijective_of_eq_top (τ := τ) hH h)).1 ?_
  rw [show τ.compactInductionEvalOne ∘ compactInductionUnit hH = id from
    funext (compactInductionEvalOne_compactInductionUnit hH)]
  exact Function.bijective_id

/-- The extension of an `H`-map `f : τ → ρ|_H` to compact induction restricts to `f` along the
identity-coset embedding. -/
@[simp]
theorem IntertwiningMap.compactInductionLift_apply_compactInductionUnit {U : Type*}
    [AddCommMonoid U] [Module A U] {ρ : Representation A G U}
    (f : IntertwiningMap τ (ρ.comp H.subtype)) (hH : IsOpen (H : Set G)) (w : W) :
    f.compactInductionLift hH (compactInductionUnit hH w) = f w :=
  f.compactInductionLift_apply_compactInductionOfSmooth hH (IsSmooth.isOpen_stabilizer w)

/-- The `G`-translates of the identity-coset vectors of a spanning set `s` of `W` span
`c-Ind_H^G τ` over `A`. -/
theorem span_range_compactInduction_compactInductionUnit_eq_top (hH : IsOpen (H : Set G))
    {s : Set W} (hs : Submodule.span A s = ⊤) :
    Submodule.span A (Set.range fun p : G × s ↦
      τ.compactInduction.toRepresentation p.1 (compactInductionUnit hH (p.2 : W))) = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  rw [compactInduction_eq_sum_translate_compactInductionOfSmooth hH v]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  rw [← compactInductionUnit_apply]
  have hw := Submodule.apply_mem_span_image_of_mem_span
    (τ.compactInduction.toRepresentation q.out ∘ₗ (compactInductionUnit (τ := τ) hH).toLinearMap)
    (hs ▸ Submodule.mem_top (x := v.val.val q.out⁻¹))
  refine Submodule.span_mono ?_ hw
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨(q.out, ⟨w, hw⟩), rfl⟩

section Extend

variable {K : Subgroup H} {τ : Representation A K W}

/-- **Extending an intertwiner from an open subgroup.** Let `K ≤ H` be open subgroups of `G` and
`τ` a smooth representation of `K`, seen as a subgroup of `H`. An intertwiner
`p : c-Ind_K^H τ → ρ|_H` extends to `P : c-Ind_K^G τ → ρ` along the intertwiner
`j : c-Ind_K^H τ → (c-Ind_K^G τ)|_H` that sends the identity-coset vector of each `w` to the
identity-coset vector of `w`. -/
theorem IntertwiningMap.exists_compactInduction_extend [IsSmooth τ] {U : Type*} [AddCommMonoid U]
    [Module A U] {ρ : Representation A G U}
    (p : IntertwiningMap τ.compactInduction.toRepresentation (ρ.comp H.subtype))
    (hH : IsOpen (H : Set G)) (hK : IsOpen (K : Set H)) :
    ∃ (P : IntertwiningMap (compactInduction (τ.comp
          (K.equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom)).toRepresentation
        ρ)
      (j : IntertwiningMap τ.compactInduction.toRepresentation
        ((compactInduction (τ.comp
          (K.equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom)).toRepresentation
            |>.comp H.subtype)),
      (∀ x, P (j x) = p x) ∧ ∀ (w : W) (hK' : IsOpen (K.map H.subtype : Set G)),
        j (compactInductionUnit hK w) = compactInductionUnit hK' w := by
  let e := K.equivMapOfInjective H.subtype H.subtype_injective
  have he (k : K) : (e k : G) = (k : H) := K.coe_equivMapOfInjective_apply H.subtype _ k
  have he' (k : K.map H.subtype) : ((e.symm k : H) : G) = k := by rw [← he, e.apply_symm_apply]
  let σ : Representation A (K.map H.subtype) W := τ.comp e.symm.toMonoidHom
  have hK' : IsOpen (K.map H.subtype : Set G) := by
    rw [Subgroup.coe_map]
    exact hH.isOpenMap_subtypeVal _ hK
  let ι := compactInductionUnit (τ := τ) hK
  let ι' := compactInductionUnit (τ := σ) hK'
  let φ : IntertwiningMap σ (ρ.comp (K.map H.subtype).subtype) :=
    (p.toLinearMap ∘ₗ ι.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _ fun k w ↦ by
      -- The composite is equivariant over `K`; `e` identifies `K` with its image in `G`.
      have h := IntertwiningMap.isIntertwining _ _ ((p.res K.subtype).comp ι) (e.symm k) w
      rwa [IntertwiningMap.comp_apply, IntertwiningMap.comp_apply, IntertwiningMap.coe_res,
        MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply, Subgroup.subtype_apply,
        he'] at h
  let ψ : IntertwiningMap τ
      ((σ.compactInduction.toRepresentation.comp H.subtype).comp K.subtype) :=
    ι'.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun k w ↦ by
      have h := IntertwiningMap.isIntertwining _ _ ι' (e k) w
      have hk : σ (e k) = τ k := congrArg τ (e.symm_apply_apply k)
      rwa [hk, MonoidHom.comp_apply, Subgroup.subtype_apply, he] at h
  have hφ (w : W) : φ w = p (ι w) :=
    (LinearMap.toIntertwiningMap _ _ _ _ w).trans <| by
      rw [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
        IntertwiningMap.toLinearMap_apply]
  have hψ (w : W) : ψ w = ι' w :=
    (LinearMap.toIntertwiningMap _ _ _ _ w).trans (IntertwiningMap.toLinearMap_apply _ _ ι' w)
  let P := φ.compactInductionLift hK'
  let j := ψ.compactInductionLift hK
  have hPj : (P.res H.subtype).comp j = p :=
    IntertwiningMap.compactInduction_ext hK fun w hw ↦ by
      rw [← compactInductionUnit_apply hK w hw, IntertwiningMap.comp_apply,
        IntertwiningMap.compactInductionLift_apply_compactInductionUnit, IntertwiningMap.coe_res,
        hψ, φ.compactInductionLift_apply_compactInductionUnit hK' w, hφ]
  refine ⟨P, j, fun x ↦ ?_, fun w _ ↦ by
    rw [ψ.compactInductionLift_apply_compactInductionUnit hK w, hψ]⟩
  rw [← hPj, IntertwiningMap.comp_apply, IntertwiningMap.coe_res]

end Extend

end Representation

namespace TauCeti.SmoothRep

universe u v w

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {H : Subgroup G}

/-- The **identity-coset embedding** `σ → (c-Ind_H^G σ)|_H` for an open subgroup `H`
(`Representation.compactInductionUnit`). It is the unit of Frobenius reciprocity for compact
induction (`cIndResAdjunction_unit_app`). -/
noncomputable def cIndUnit (hH : IsOpen (H : Set G)) (X : SmoothRep.{max v w} A H) :
    X ⟶ (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj
      ((cIndFunctor A H).obj X) :=
  ObjectProperty.homMk (Rep.ofHom (compactInductionUnit hH))

/-- The identity-coset embedding `cIndUnit` acts on vectors as
`Representation.compactInductionUnit`. -/
theorem cIndUnit_hom_hom_apply (hH : IsOpen (H : Set G)) (X : SmoothRep.{max v w} A H)
    (w : X.obj) : (cIndUnit hH X).hom.hom w = compactInductionUnit hH w :=
  (rfl)

/-- The identity-coset embedding sends `w` to the function with value `σ x w` at `x ∈ H` and `0`
off `H`. -/
theorem cIndUnit_hom_hom_apply_val_val (hH : IsOpen (H : Set G)) (X : SmoothRep.{max v w} A H)
    (w : X.obj) (x : G) [Decidable (x ∈ H)] :
    ((cIndUnit hH X).hom.hom w).val.val x = if hx : x ∈ H then X.obj.ρ ⟨x, hx⟩ w else 0 :=
  compactInductionUnit_apply_val_val hH w x

/-- The identity-coset embedding is natural in the representation of `H`. -/
@[reassoc]
theorem cIndUnit_naturality (hH : IsOpen (H : Set G)) {X X' : SmoothRep.{max v w} A H}
    (f : X ⟶ X') :
    f ≫ cIndUnit hH X' = cIndUnit hH X ≫
      (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).map
        ((cIndFunctor A H).map f) :=
  ObjectProperty.hom_ext _ (Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun w ↦
    (compactInductionMap_compactInductionUnit hH f.hom.hom w).symm)))

/-- The composite of the identity-coset embedding with the restriction of a `G`-map `F` out of
`c-Ind_H^G σ` sends `w` to `F` of its identity-coset vector. -/
private theorem cIndUnit_comp_resFunctor_map_hom_hom_apply (hH : IsOpen (H : Set G))
    {X : SmoothRep.{max v w} A H} {Y : SmoothRep.{max v w} A G}
    (F : (cIndFunctor A H).obj X ⟶ Y) (w : X.obj) :
    (cIndUnit hH X ≫ (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).map F).hom.hom
      w = F.hom.hom (compactInductionUnit hH w) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply,
    resFunctor_map_hom, cIndUnit_hom_hom_apply]
  exact Rep.resMap_hom_apply _ F.hom _

/-- The bijection `Hom_G(c-Ind_H^G σ, π) ≃ Hom_H(σ, π|_H)` underlying `cIndResAdjunction`. -/
private noncomputable def cIndResHomEquiv (hH : IsOpen (H : Set G)) (X : SmoothRep.{max v w} A H)
    (Y : SmoothRep.{max v w} A G) :
    ((cIndFunctor A H).obj X ⟶ Y) ≃
      (X ⟶ (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj Y) where
  toFun F := cIndUnit hH X ≫ (resFunctor A _).map F
  invFun f := ObjectProperty.homMk (Rep.ofHom
    ((f.hom.hom : IntertwiningMap X.obj.ρ (Y.obj.ρ.comp H.subtype)).compactInductionLift hH))
  left_inv F := by
    refine ObjectProperty.hom_ext _ (Rep.hom_ext ?_)
    exact (IntertwiningMap.compactInductionLift_unique _ hH fun w hw ↦
      (congrArg F.hom.hom (compactInductionUnit_apply hH w hw)).symm.trans
        (cIndUnit_comp_resFunctor_map_hom_hom_apply hH F w).symm).symm
  right_inv f := by
    refine ObjectProperty.hom_ext _ (Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)))
    refine (cIndUnit_comp_resFunctor_map_hom_hom_apply hH _ w).trans ?_
    rw [ObjectProperty.homMk_hom]
    exact (DFunLike.congr_fun (Rep.hom_ofHom _) _).trans
      (IntertwiningMap.compactInductionLift_apply_compactInductionUnit
        (f.hom.hom : IntertwiningMap X.obj.ρ (Y.obj.ρ.comp H.subtype)) hH w)

/-- `cIndResHomEquiv` composes a `G`-map with the identity-coset embedding. -/
private theorem cIndResHomEquiv_apply (hH : IsOpen (H : Set G)) {X : SmoothRep.{max v w} A H}
    {Y : SmoothRep.{max v w} A G} (F : (cIndFunctor A H).obj X ⟶ Y) :
    cIndResHomEquiv hH X Y F = cIndUnit hH X ≫ (resFunctor A _).map F :=
  rfl

/-- The inverse of `cIndResHomEquiv` is the extension `compactInductionLift`. -/
private theorem cIndResHomEquiv_symm_apply (hH : IsOpen (H : Set G))
    {X : SmoothRep.{max v w} A H} {Y : SmoothRep.{max v w} A G}
    (f : X ⟶ (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj Y) :
    (cIndResHomEquiv hH X Y).symm f = ObjectProperty.homMk (Rep.ofHom
      ((f.hom.hom : IntertwiningMap X.obj.ρ (Y.obj.ρ.comp H.subtype)).compactInductionLift hH)) :=
  rfl

/-- **Frobenius reciprocity for compact induction.** For an open subgroup `H` of `G`, compact
induction `c-Ind_H^G : SmoothRep A H ⥤ SmoothRep A G` is left adjoint to restriction: `G`-maps
`c-Ind_H^G σ → π` correspond naturally to `H`-maps `σ → π|_H`. -/
noncomputable def cIndResAdjunction (hH : IsOpen (H : Set G)) :
    cIndFunctor.{u, v, w} A H ⊣ resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := cIndResHomEquiv hH
      homEquiv_naturality_left_symm {X' X Y} f g := by
        rw [Equiv.symm_apply_eq, cIndResHomEquiv_apply, CategoryTheory.Functor.map_comp,
          ← cIndUnit_naturality_assoc, ← cIndResHomEquiv_apply, Equiv.apply_symm_apply]
      homEquiv_naturality_right F g := by
        rw [cIndResHomEquiv_apply, cIndResHomEquiv_apply, CategoryTheory.Functor.map_comp,
          Category.assoc] }

/-- Under Frobenius reciprocity for compact induction, a `G`-map `F : c-Ind_H^G σ → π`
corresponds to its composite with the identity-coset embedding. -/
@[simp]
theorem cIndResAdjunction_homEquiv_apply (hH : IsOpen (H : Set G)) {X : SmoothRep.{max v w} A H}
    {Y : SmoothRep.{max v w} A G} (F : (cIndFunctor A H).obj X ⟶ Y) :
    (cIndResAdjunction hH).homEquiv X Y F = cIndUnit hH X ≫ (resFunctor A _).map F := by
  rw [cIndResAdjunction, Adjunction.mkOfHomEquiv_homEquiv, cIndResHomEquiv_apply]

/-- Under Frobenius reciprocity for compact induction, an `H`-map `f : σ → π|_H` corresponds to
its extension `compactInductionLift` to `c-Ind_H^G σ`. -/
@[simp]
theorem cIndResAdjunction_homEquiv_symm_apply_hom_hom (hH : IsOpen (H : Set G))
    {X : SmoothRep.{max v w} A H} {Y : SmoothRep.{max v w} A G}
    (f : X ⟶ (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj Y) :
    (((cIndResAdjunction hH).homEquiv X Y).symm f).hom.hom =
      (f.hom.hom : IntertwiningMap X.obj.ρ (Y.obj.ρ.comp H.subtype)).compactInductionLift hH := by
  rw [cIndResAdjunction, Adjunction.mkOfHomEquiv_homEquiv, cIndResHomEquiv_symm_apply,
    ObjectProperty.homMk_hom]
  exact Rep.hom_ofHom _

/-- The unit of Frobenius reciprocity for compact induction is the identity-coset embedding. -/
@[simp]
theorem cIndResAdjunction_unit_app (hH : IsOpen (H : Set G)) (X : SmoothRep.{max v w} A H) :
    (cIndResAdjunction hH).unit.app X = cIndUnit hH X := by
  rw [← Adjunction.homEquiv_id, cIndResAdjunction_homEquiv_apply, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- **Evaluation at `1`**, the `H`-map `c-Ind_H^G σ → σ`, for an arbitrary subgroup `H`. For open
`H` it is a retraction of the identity-coset embedding (`cIndUnit_comp_cIndEvalOne`). -/
noncomputable def cIndEvalOne (X : SmoothRep.{max v w} A H) :
    (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj ((cIndFunctor A H).obj X) ⟶
      X :=
  ObjectProperty.homMk (Rep.ofHom X.obj.ρ.compactInductionEvalOne)

/-- Evaluation at `1` sends `f` to `f 1`. -/
theorem cIndEvalOne_hom_hom_apply (X : SmoothRep.{max v w} A H)
    (f : ((cIndFunctor A H).obj X).obj) : (cIndEvalOne X).hom.hom f = f.val.val 1 :=
  -- By definition, `cIndEvalOne X` is `compactInductionEvalOne` on vectors.
  compactInductionEvalOne_apply (τ := X.obj.ρ) f

/-- Evaluation at `1` sends the translate of `f` by `g` to `f g`. -/
theorem cIndEvalOne_hom_hom_apply_apply (X : SmoothRep.{max v w} A H) (g : G)
    (f : ((cIndFunctor A H).obj X).obj) :
    (cIndEvalOne X).hom.hom (((cIndFunctor A H).obj X).obj.ρ g f) = f.val.val g :=
  (cIndEvalOne_hom_hom_apply X _).trans <|
    (cIndFunctor_obj_ρ_apply_val_val X g f 1).trans (by rw [one_mul])

/-- Evaluation at `1` commutes with the action of `H`. -/
theorem cIndEvalOne_hom_hom_apply_coe_apply (X : SmoothRep.{max v w} A H) (h : H)
    (f : ((cIndFunctor A H).obj X).obj) :
    (cIndEvalOne X).hom.hom (((cIndFunctor A H).obj X).obj.ρ (h : G) f) =
      X.obj.ρ h ((cIndEvalOne X).hom.hom f) :=
  -- the action of `H` on the restriction is not rewritten, because its module is that of
  -- `c-Ind_H^G X` only after unfolding `resFunctor`
  (congrArg (fun a ↦ (cIndEvalOne X).hom.hom (a f)) (resFunctor_obj_obj_ρ_apply
    (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) ((cIndFunctor A H).obj X) h)).symm.trans <|
      IntertwiningMap.isIntertwining _ _ (cIndEvalOne X).hom.hom h f

/-- Evaluation at `1` is natural in the representation of `H`. -/
@[reassoc]
theorem cIndEvalOne_naturality {X X' : SmoothRep.{max v w} A H} (f : X ⟶ X') :
    (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).map ((cIndFunctor A H).map f) ≫
      cIndEvalOne X' = cIndEvalOne X ≫ f := by
  refine ObjectProperty.hom_ext _ (Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)))
  exact (cIndEvalOne_hom_hom_apply X' _).trans
    ((cIndFunctor_map_hom_hom_apply_val_val f x 1).trans
      (congrArg f.hom.hom (cIndEvalOne_hom_hom_apply X x).symm))

/-- The identity-coset embedding followed by evaluation at `1` is the identity. -/
@[reassoc (attr := simp)]
theorem cIndUnit_comp_cIndEvalOne (hH : IsOpen (H : Set G)) (X : SmoothRep.{max v w} A H) :
    cIndUnit hH X ≫ cIndEvalOne X = 𝟙 X := by
  refine ObjectProperty.hom_ext _ (Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)))
  -- By definition, `cIndUnit` and `cIndEvalOne` are the maps of representations on vectors.
  exact compactInductionEvalOne_compactInductionUnit (τ := X.obj.ρ) hH w

/-- For an open subgroup `H`, the identity functor of the smooth representations of `H` is a retract
of compact induction followed by restriction. The two maps are the identity-coset embedding and
evaluation at `1`. -/
noncomputable def retractCIndFunctorCompResFunctor (hH : IsOpen (H : Set G)) :
    Retract (𝟭 (SmoothRep.{max v w} A H))
      (cIndFunctor.{u, v, w} A H ⋙
        resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)) where
  i := { app := cIndUnit hH, naturality _ _ f := cIndUnit_naturality hH f }
  r := { app := cIndEvalOne, naturality _ _ f := cIndEvalOne_naturality f }

/-- The section of `retractCIndFunctorCompResFunctor` is the identity-coset embedding. -/
@[simp]
theorem retractCIndFunctorCompResFunctor_i_app (hH : IsOpen (H : Set G))
    (X : SmoothRep.{max v w} A H) :
    (retractCIndFunctorCompResFunctor hH).i.app X = cIndUnit hH X :=
  (rfl)

/-- The retraction of `retractCIndFunctorCompResFunctor` is evaluation at `1`. -/
@[simp]
theorem retractCIndFunctorCompResFunctor_r_app (hH : IsOpen (H : Set G))
    (X : SmoothRep.{max v w} A H) :
    (retractCIndFunctorCompResFunctor hH).r.app X = cIndEvalOne X :=
  (rfl)

section EqTop

variable (hH : H = ⊤) (W : SmoothRep.{max v w} A G)

/-- **Compact induction from the whole group**: if `H = G`, then compact induction of the
restriction to `H` of a smooth representation `W` of `G` gives back `W`, by evaluation at `1`. -/
noncomputable def cIndResIsoOfEqTop :
    (cIndFunctor.{u, v, w} A H).obj
      ((resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj W) ≅ W :=
  let X := (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj W
  have : X.obj.ρ.IsSmooth := X.property
  -- By definition, `cIndEvalOne` is `compactInductionEvalOne` on vectors.
  have hb : Function.Bijective (cIndEvalOne.{u, v, w} X).hom.hom.toLinearMap :=
    compactInductionEvalOne_bijective_of_eq_top (τ := X.obj.ρ) hH
  mkIso (LinearEquiv.ofBijective _ hb) fun g ↦ LinearMap.ext fun f ↦
    (cIndEvalOne_hom_hom_apply_coe_apply.{u, v, w} X (⟨g, hH ▸ Subgroup.mem_top g⟩ : H) f).trans
      (LinearMap.congr_fun (resFunctor_obj_obj_ρ_apply _ W (⟨g, hH ▸ Subgroup.mem_top g⟩ : H)) _)

/-- The isomorphism from compact induction from the whole group is evaluation at `1`. -/
@[simp]
theorem cIndResIsoOfEqTop_hom_hom_hom_apply
    (f : ((cIndFunctor.{u, v, w} A H).obj
      ((resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj W)).obj) :
    (cIndResIsoOfEqTop.{u, v, w} hH W).hom.hom.hom f = f.val.val 1 :=
  (mkIso_hom_hom_hom_apply _ _ _).trans (cIndEvalOne_hom_hom_apply.{u, v, w} _ f)

/-- The inverse of the isomorphism from compact induction from the whole group sends `v` to the
function `g ↦ W(g) v`. -/
@[simp]
theorem cIndResIsoOfEqTop_inv_hom_hom_apply_val_val (v : W.obj) (g : G) :
    ((cIndResIsoOfEqTop.{u, v, w} hH W).inv.hom.hom v).val.val g = W.obj.ρ g v := by
  have h (x) : (cIndResIsoOfEqTop.{u, v, w} hH W).hom.hom.hom
      ((cIndResIsoOfEqTop.{u, v, w} hH W).inv.hom.hom x) = x :=
    congrArg (fun k : W ⟶ W ↦ k.hom.hom x) (cIndResIsoOfEqTop.{u, v, w} hH W).inv_hom_id
  have hg := Rep.hom_comm_apply (cIndResIsoOfEqTop.{u, v, w} hH W).inv.hom g v
  rw [← h (W.obj.ρ g v), cIndResIsoOfEqTop_hom_hom_hom_apply, hg, cIndFunctor_obj_ρ_apply_val_val,
    one_mul]

end EqTop

end TauCeti.SmoothRep
