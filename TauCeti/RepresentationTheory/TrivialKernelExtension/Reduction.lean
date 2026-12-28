/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Completed.Level
public import TauCeti.RepresentationTheory.UniversalRelativeExtension

/-!
# Reductions of extensions with trivial action on the kernel

Let `Γ` be a group, `H` a subgroup, `M` an `R`-linear representation of `Γ`, and `J` an ideal of
`R`. Let `E` be an extension `π : V ⟶ M` with trivial action on the kernel `T` and a section `s`
over `H`. This file studies the reductions of `E` modulo `J`: the extensions

`0 → T ⧸ J T → V ⧸ J V → M ⧸ J M → 0`

regarded as extensions over a quotient `G` of `Γ` through which the action on `V ⧸ J V` factors.
For `Γ` profinite, `R = ℤ_p` and `J = (pⁿ)` these are extensions of representations of finite
groups on finite modules, if `V` is finitely generated and `Γ` acts continuously.

In applications the reduction is often not given as a quotient, but as an extension `E'` over `G`
together with a map `V → V'`. So being a reduction is formulated as a property of the maps
`f : Γ → G`, `u : M → M'` and `v : V → V'` (`TauCeti.SectionedExtension.IsReduction`): `f` and `v`
are surjective, `f` maps `H` onto the subgroup of `E'`, the kernel of `v` is `J V`, and `v` is
compatible with the projections and the sections. Because of the section, the kernels then also
form a reduction, that is, `T → T'` is surjective with kernel `J T`; no flatness of `M` is needed.

The kernel of `E` receives the classifying map `H₁(Γ, H; M) → T` of its cocycle. The classifying
map of a reduction is the reduction of that of `E`, and an extension is universal if and only if
its classifying map is bijective. So the reductions of a universal extension are universal.

## Main definitions

* `TauCeti.SectionedExtension.IsReduction`: the property of being a reduction modulo `J` over a
  quotient group.
* `TauCeti.SectionedExtension.IsReduction.kerEquiv`: the isomorphism `T ⧸ J T ≃ T'`.
* `TauCeti.SectionedExtension.reduction J E`: the reduction modulo `J`, over the same group.
* `TauCeti.SectionedExtension.level J N E h`: the reduction modulo `J` over `Γ ⧸ N`, for a normal
  subgroup `N` which acts trivially on `V ⧸ J V`.

## Main results

* `TauCeti.SectionedExtension.IsReduction.kerMap_surjective`,
  `TauCeti.SectionedExtension.IsReduction.ker_kerMap`: exactness of the reduction.
* `TauCeti.SectionedExtension.IsReduction.kerMap_comp_cocycleLift`: compatibility of the
  classifying maps.
* `TauCeti.SectionedExtension.IsReduction.cocycleLift_bijective`: the reductions of a universal
  extension are universal.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §7.4.
-/

public noncomputable section

universe u v v' w

open CategoryTheory

namespace TauCeti

open TrivialKernelExtension

namespace SectionedExtension

variable {R : Type u} {Γ : Type v} {G : Type v'} [CommRing R] [Group Γ] [Group G]
  {H : Subgroup Γ} {M : Rep.{w} R Γ} {H' : Subgroup G} {M' : Rep.{w} R G}

/-- **Reductions of an extension modulo an ideal `J`, over a quotient group.** Let `E` be an
extension `π : V ⟶ M` over `Γ` with section `s`, and `E'` an extension `π' : V' ⟶ M'` over `G` with
section `s'`. Then `E'` is the reduction of `E` along `f : Γ → G`, `u : M → M'` and `v : V → V'` if
`f` is surjective and maps `H` onto `H'`, `v` is surjective with kernel `J V`, and `v` commutes with
the projections and the sections. It follows that `M'` is `M ⧸ J M` (`coeff_surjective`,
`ker_coeff`) and that the kernel of `π'` is `T ⧸ J T`, where `T` is the kernel of `π`
(`kerEquiv`). -/
structure IsReduction (J : Ideal R) (E : SectionedExtension R H M) (E' : SectionedExtension R H' M')
    (f : Γ →* G) (u : M ⟶ Rep.res f M') (v : E.left ⟶ Rep.res f E'.left) : Prop where
  /-- The map of groups is surjective. -/
  group_surjective : Function.Surjective f
  /-- The subgroup of `E'` is the image of that of `E`. -/
  map_eq : H.map f = H'
  /-- The map of middle terms commutes with the projections. -/
  hom_apply (x : E.left.V) : E'.hom.hom (v.hom x) = u.hom (E.hom.hom x)
  /-- The map of middle terms commutes with the sections. -/
  apply_s (m : M.V) : v.hom (E.s m) = E'.s (u.hom m)
  /-- The map of middle terms is surjective. -/
  surjective : Function.Surjective v.hom
  /-- The kernel of the map of middle terms is `J V`. -/
  ker_eq : v.hom.toLinearMap.ker = J • ⊤

namespace IsReduction

variable {J : Ideal R} {E : SectionedExtension R H M} {E' : SectionedExtension R H' M'}
  {f : Γ →* G} {u : M ⟶ Rep.res f M'} {v : E.left ⟶ Rep.res f E'.left}

include E E' v in
lemma le_comap (h : IsReduction J E E' f u v) : H ≤ H'.comap f :=
  Subgroup.map_le_iff_le_comap.1 h.map_eq.le

lemma apply_eq_zero_iff (h : IsReduction J E E' f u v) {x : E.left.V} :
    v.hom x = 0 ↔ x ∈ (J • ⊤ : Submodule R E.left.V) := by
  rw [← h.ker_eq, LinearMap.mem_ker, Representation.IntertwiningMap.toLinearMap_apply]

/-- The map of coefficients of a reduction is surjective. -/
lemma coeff_surjective (h : IsReduction J E E' f u v) : Function.Surjective u.hom := fun m ↦ by
  obtain ⟨x, hx⟩ := h.surjective (E'.s m)
  exact ⟨E.hom.hom x, by rw [← h.hom_apply, hx, hom_s_apply]⟩

/-- The kernel of the map of coefficients of a reduction is `J M`. -/
lemma ker_coeff (h : IsReduction J E E' f u v) : u.hom.toLinearMap.ker = J • ⊤ := by
  ext m
  rw [LinearMap.mem_ker, Representation.IntertwiningMap.toLinearMap_apply]
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hs : E.s m ∈ (J • ⊤ : Submodule R E.left.V) := by
      rw [← h.apply_eq_zero_iff, h.apply_s, hm, map_zero]
    simpa using Submodule.smul_top_le_comap_smul_top J E.hom.hom.toLinearMap hs
  · have hs := h.apply_eq_zero_iff.2 (Submodule.smul_top_le_comap_smul_top J E.s hm)
    rw [← E.hom_s_apply m, ← h.hom_apply, hs, map_zero]

/-- The map `T → T'` of kernels of a reduction. It is surjective (`kerMap_surjective`), and its
kernel is `J T` (`ker_kerMap`). -/
def kerMap (h : IsReduction J E E' f u v) :
    ker E.toTrivialKernelExtension →ₗ[R] ker E'.toTrivialKernelExtension :=
  v.hom.toLinearMap.restrict fun x hx ↦ by
    rw [mem_ker] at hx ⊢
    rw [Representation.IntertwiningMap.toLinearMap_apply, h.hom_apply, hx, map_zero]

@[simp]
lemma coe_kerMap_apply (h : IsReduction J E E' f u v) (t : ker E.toTrivialKernelExtension) :
    (h.kerMap t : E'.left.V) = v.hom t := (rfl)

/-- The map of kernels commutes with the projections of the middle terms onto the kernels. -/
@[simp]
lemma kerMap_toKer (h : IsReduction J E E' f u v) (x : E.left.V) :
    h.kerMap (E.toKer x) = E'.toKer (v.hom x) := by
  ext
  simp [h.apply_s, h.hom_apply]

/-- The map of kernels of a reduction carries one cocycle to the other. -/
@[simp]
lemma kerMap_cocycle (h : IsReduction J E E' f u v) (g : Γ) (m : M.V) :
    h.kerMap (E.cocycle g m) = E'.cocycle (f g) (u.hom m) := by
  have hv : v.hom (E.left.ρ g (E.s m)) = E'.left.ρ (f g) (v.hom (E.s m)) :=
    Rep.hom_comm_apply v g _
  have hu : u.hom (M.ρ g m) = M'.ρ (f g) (u.hom m) := Rep.hom_comm_apply u g m
  ext
  rw [coe_kerMap_apply, coe_cocycle_apply, coe_cocycle_apply, map_sub, hv, h.apply_s, h.apply_s, hu]

/-- **Exactness of the reduction, on the right**: the map of kernels is surjective. -/
lemma kerMap_surjective (h : IsReduction J E E' f u v) : Function.Surjective h.kerMap := fun t ↦ by
  obtain ⟨x, hx⟩ := h.surjective t
  exact ⟨E.toKer x, by rw [kerMap_toKer, hx, toKer_coe_ker]⟩

/-- **Exactness of the reduction, on the left**: the kernel of the map `T → T'` is `J T`, so
`T ⧸ J T → V ⧸ J V` is injective. -/
lemma ker_kerMap (h : IsReduction J E E' f u v) : h.kerMap.ker = J • ⊤ := by
  ext t
  rw [LinearMap.mem_ker, ← Subtype.coe_inj, coe_kerMap_apply, Submodule.coe_zero,
    h.apply_eq_zero_iff]
  exact ⟨fun ht ↦ by simpa using Submodule.smul_top_le_comap_smul_top J E.toKer ht,
    fun ht ↦ Submodule.smul_top_le_comap_smul_top J (Submodule.subtype _) ht⟩

/-- The kernel of a reduction modulo `J` is `T ⧸ J T`. -/
def kerEquiv (h : IsReduction J E E' f u v) :
    (ker E.toTrivialKernelExtension ⧸ (J • ⊤ : Submodule R (ker E.toTrivialKernelExtension))) ≃ₗ[R]
      ker E'.toTrivialKernelExtension :=
  Submodule.quotEquivOfEq _ _ h.ker_kerMap.symm ≪≫ₗ
    h.kerMap.quotKerEquivOfSurjective h.kerMap_surjective

@[simp]
lemma kerEquiv_mk (h : IsReduction J E E' f u v) (t : ker E.toTrivialKernelExtension) :
    h.kerEquiv (Submodule.Quotient.mk t) = h.kerMap t := (rfl)

/-- The classifying map of a reduction of `E` is the reduction of the classifying map of `E`. -/
@[simp]
lemma kerMap_comp_cocycleLift (h : IsReduction J E E' f u v) :
    h.kerMap ∘ₗ E.cocycleLift = E'.cocycleLift ∘ₗ RelativeBarH1.map f h.le_comap u :=
  RelativeBarH1.hom_ext fun g ↦ LinearMap.ext fun m ↦ by simp

/-- The map of kernels of a reduction carries the classifying map of `E` to that of `E'`, on
elements. -/
@[simp]
lemma kerMap_cocycleLift (h : IsReduction J E E' f u v) (y : RelativeBarH1 H M) :
    h.kerMap (E.cocycleLift y) = E'.cocycleLift (RelativeBarH1.map f h.le_comap u y) :=
  LinearMap.congr_fun h.kerMap_comp_cocycleLift y

/-- **Universality of a reduction in terms of the original extension.** The classifying map of a
reduction of `E` modulo `J`, over the quotient `G` of `Γ` by `N = ker f`, is bijective if and only
if the image of the classifying map `H₁(Γ, H; M) → T` of `E` generates `T` modulo `J T` and the
preimage of `J T` is the kernel of the projection onto the level at `J` and `N`. -/
theorem cocycleLift_bijective_iff (h : IsReduction J E E' f u v) :
    Function.Bijective E'.cocycleLift ↔ E.cocycleLift.range ⊔ J • ⊤ = ⊤ ∧
      ∀ y, E.cocycleLift y ∈ (J • ⊤ : Submodule R (ker E.toTrivialKernelExtension)) →
        RelativeBarH1.toLevel J f.ker H M y = 0 := by
  have hmap := RelativeBarH1.map_surjective h.le_comap h.group_surjective h.coeff_surjective
  refine and_comm.trans (and_congr ?_ ?_)
  · rw [← h.ker_kerMap, ← LinearMap.map_eq_top_iff (LinearMap.range_eq_top.2 h.kerMap_surjective),
      ← LinearMap.range_comp, h.kerMap_comp_cocycleLift,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hmap),
      LinearMap.range_eq_top]
  · rw [injective_iff_map_eq_zero, hmap.forall]
    refine forall_congr' fun y ↦ ?_
    rw [← h.kerMap_cocycleLift, ← LinearMap.mem_ker, h.ker_kerMap, ← LinearMap.mem_ker,
      ← LinearMap.mem_ker, RelativeBarH1.ker_map_eq_ker_toLevel h.le_comap h.map_eq.ge
        h.group_surjective h.coeff_surjective h.ker_coeff]

/-- **The reductions of a universal extension are universal**: if the classifying map
`H₁(Γ, H; M) → T` of `E` is bijective, then so is that of every reduction of `E`. -/
theorem cocycleLift_bijective (h : IsReduction J E E' f u v)
    (hE : Function.Bijective E.cocycleLift) : Function.Bijective E'.cocycleLift := by
  refine h.cocycleLift_bijective_iff.2 ⟨by rw [LinearMap.range_eq_top.2 hE.2, top_sup_eq], ?_⟩
  intro y hy
  rw [← Submodule.mem_comap, Submodule.comap_smul'' hE.1 (LinearMap.range_eq_top.2 hE.2).ge,
    Submodule.comap_top] at hy
  exact RelativeBarH1.smul_top_le_ker_toLevel J _ H M hy

end IsReduction

/-! ### The reduction over the same group -/

section Reduction

variable (J : Ideal R) (E : SectionedExtension R H M)

/-- Modulo `J V`, an element of `Γ` fixes the vectors of `V` which map to `J M`. -/
private lemma ρ_sub_mem_of_hom_mem (g : Γ) {x : E.left.V}
    (hx : E.hom.hom x ∈ (J • ⊤ : Submodule R M.V)) :
    E.left.ρ g x - x ∈ (J • ⊤ : Submodule R E.left.V) := by
  have hs := Submodule.smul_top_le_comap_smul_top J E.s hx
  have ht := ρ_apply_of_mem_ker _ g (E.toKer x).property
  rw [coe_toKer_apply, map_sub, sub_eq_sub_iff_sub_eq_sub] at ht
  rw [ht]
  exact sub_mem (Submodule.smul_top_le_comap_smul_top J (E.left.ρ g) hs) hs

/-- **The reduction of an extension modulo an ideal `J`**, over the same group: the extension
`V ⧸ J V ⟶ M ⧸ J M` with the section induced by that of `E`. -/
-- Exposed because `isReduction_reduction` regards the reduction map of `V` as a map to the middle
-- term.
@[expose] def reduction : SectionedExtension R H (Rep.of (M.ρ.quotientSMulTop J)) :=
  ofSection (Rep.of (E.left.ρ.quotientSMulTop J)) (Rep.ofHom (E.hom.hom.quotientSMulTop J))
    (fun g x hx ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Rep.hom_ofHom, E.hom.hom.quotientSMulTop_apply_mk, Submodule.Quotient.mk_eq_zero] at hx
      rw [Rep.of_ρ, E.left.ρ.quotientSMulTop_apply_mk, Submodule.Quotient.eq]
      exact ρ_sub_mem_of_hom_mem J E g hx)
    (Submodule.mapQ _ _ E.s (Submodule.smul_top_le_comap_smul_top J E.s))
    (fun g hg m ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rw [Rep.of_ρ, Rep.of_ρ, M.ρ.quotientSMulTop_apply_mk, Submodule.mapQ_apply,
        Submodule.mapQ_apply, E.left.ρ.quotientSMulTop_apply_mk, E.s_ρ_apply g hg])
    fun m ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rw [Rep.hom_ofHom, Submodule.mapQ_apply, E.hom.hom.quotientSMulTop_apply_mk, E.hom_s_apply]

@[simp]
lemma reduction_left : (E.reduction J).left = Rep.of (E.left.ρ.quotientSMulTop J) := (rfl)

@[simp]
lemma reduction_hom : (E.reduction J).hom = Rep.ofHom (E.hom.hom.quotientSMulTop J) := (rfl)

@[simp]
lemma reduction_s : (E.reduction J).s =
    Submodule.mapQ _ _ E.s (Submodule.smul_top_le_comap_smul_top J E.s) := (rfl)

/-- The extension `V ⧸ J V ⟶ M ⧸ J M` is the reduction of `E` modulo `J`, over the same group. -/
lemma isReduction_reduction :
    IsReduction J E (E.reduction J) (.id Γ) (Rep.ofHom (M.ρ.quotientSMulTopMkQ J))
      (Rep.ofHom (E.left.ρ.quotientSMulTopMkQ J)) where
  group_surjective := Function.surjective_id
  map_eq := H.map_id
  -- The target of the reduction map of `V`, written `Rep.res (.id Γ) (E.reduction J).left`, is
  -- `Rep.of (E.left.ρ.quotientSMulTop J)` by unfolding `reduction`, which is exposed for this
  -- purpose. So `rw` cannot apply `Rep.hom_ofHom` to this map, and the last steps use `exact`.
  hom_apply x := by
    rw [reduction_hom]
    exact DFunLike.congr_fun (E.hom.hom.quotientSMulTop_comp_quotientSMulTopMkQ J) x
  apply_s m := by
    rw [reduction_s, Rep.hom_ofHom, Representation.quotientSMulTopMkQ_apply]
    exact (E.left.ρ.quotientSMulTopMkQ_apply J (E.s m)).trans (Submodule.mapQ_apply _ _ E.s m).symm
  surjective := E.left.ρ.quotientSMulTopMkQ_surjective J
  ker_eq := (congrArg LinearMap.ker (E.left.ρ.toLinearMap_quotientSMulTopMkQ J)).trans
    (Submodule.ker_mkQ _)

end Reduction

/-! ### The reduction over a quotient group -/

section Level

variable (J : Ideal R) (N : Subgroup Γ) (E : SectionedExtension R H M)
  (hN : ∀ n ∈ N, ∀ x, E.left.ρ n x - x ∈ (J • ⊤ : Submodule R E.left.V))

variable [N.Normal]

/-- The section `(M ⧸ J M)_N → (V ⧸ J V)_N` induced by that of `E`, if the normal subgroup `N` acts
trivially on `V ⧸ J V`. It is the section of the extension `level J N E hN`. -/
def levelSection : (levelCoefficients J N M).V →ₗ[R] (levelCoefficients J N E.left).V :=
  levelCoefficients.lift ((toLevelCoefficients J N E.left).hom.toLinearMap ∘ₗ E.s)
    (fun n hn ↦ LinearMap.ext fun m ↦ by
      have h := levelCoefficients.toLevelCoefficients_eq_zero J N <|
        sub_mem (hN n hn (E.s m)) (Submodule.smul_top_le_comap_smul_top J (Submodule.subtype _)
          (E.cocycle_mem_smul_top J (hN n hn) m))
      rw [Submodule.subtype_apply, coe_cocycle_apply, sub_sub_sub_cancel_left, map_sub,
        sub_eq_zero] at h
      exact h)
    fun m hm ↦ levelCoefficients.toLevelCoefficients_eq_zero J N <|
      Submodule.smul_top_le_comap_smul_top J E.s hm

@[simp]
lemma levelSection_toLevelCoefficients (m : M.V) :
    E.levelSection J N hN (no_index ((toLevelCoefficients J N M).hom m)) =
      (toLevelCoefficients J N E.left).hom (E.s m) :=
  levelCoefficients.lift_toLevelCoefficients _ _ _ m

/-- **The reduction of an extension modulo an ideal `J` over a quotient group `Γ ⧸ N`**, for a
normal subgroup `N` which acts trivially on `V ⧸ J V`: the extension `V ⧸ J V ⟶ M ⧸ J M` with the
section induced by that of `E`. The modules are written as the coinvariants `(V ⧸ J V)_N` and
`(M ⧸ J M)_N`, on which `Γ ⧸ N` acts by definition. -/
-- Exposed because `isReduction_level` regards `toLevelCoefficients` as a map to the middle term.
@[expose] def level :
    SectionedExtension R (H.map (QuotientGroup.mk' N)) (levelCoefficients J N M) :=
  ofSection (levelCoefficients J N E.left) (levelCoefficients.map J N E.hom)
    (fun q x hx ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨x, rfl⟩ := levelCoefficients.exists_toLevelCoefficients_eq J N x
      have hM (n : Γ) (hn : n ∈ N) (m : M.V) : M.ρ n m - m ∈ (J • ⊤ : Submodule R M.V) := by
        simpa [Rep.hom_comm_apply] using
          Submodule.smul_top_le_comap_smul_top J E.hom.hom.toLinearMap (hN n hn (E.s m))
      rw [levelCoefficients.map_toLevelCoefficients] at hx
      have hx' : E.hom.hom x ∈ (J • ⊤ : Submodule R M.V) := by
        rwa [← levelCoefficients.ker_toLevelCoefficients hM, LinearMap.mem_ker,
          Representation.IntertwiningMap.toLinearMap_apply]
      rw [levelCoefficients.ρ_toLevelCoefficients, ← sub_eq_zero, ← map_sub]
      exact levelCoefficients.toLevelCoefficients_eq_zero J N (ρ_sub_mem_of_hom_mem J E g hx'))
    (E.levelSection J N hN)
    (by
      rintro _ ⟨g, hg, rfl⟩ m
      obtain ⟨m, rfl⟩ := levelCoefficients.exists_toLevelCoefficients_eq J N m
      rw [QuotientGroup.mk'_apply, levelCoefficients.ρ_toLevelCoefficients,
        levelSection_toLevelCoefficients, levelSection_toLevelCoefficients,
        levelCoefficients.ρ_toLevelCoefficients, E.s_ρ_apply g hg])
    fun m ↦ by
      obtain ⟨m, rfl⟩ := levelCoefficients.exists_toLevelCoefficients_eq J N m
      rw [levelSection_toLevelCoefficients, levelCoefficients.map_toLevelCoefficients,
        E.hom_s_apply]

@[simp]
lemma level_left : (E.level J N hN).left = levelCoefficients J N E.left := (rfl)

@[simp]
lemma level_hom : (E.level J N hN).hom = levelCoefficients.map J N E.hom := (rfl)

@[simp]
lemma level_s : (E.level J N hN).s = E.levelSection J N hN := (rfl)

/-- The extension `level J N E hN` is the reduction of `E` modulo `J` over `Γ ⧸ N`. -/
lemma isReduction_level :
    IsReduction J E (E.level J N hN) (QuotientGroup.mk' N) (toLevelCoefficients J N M)
      (toLevelCoefficients J N E.left) where
  group_surjective := QuotientGroup.mk'_surjective N
  map_eq := rfl
  -- The target of `toLevelCoefficients J N E.left` is written with `(E.level J N hN).left`, which
  -- is `levelCoefficients J N E.left` by unfolding `level`, exposed for this purpose. So `rw`
  -- cannot apply the lemmas on the values of `toLevelCoefficients`, and the last steps use `exact`.
  hom_apply x := by
    rw [level_hom]
    exact levelCoefficients.map_toLevelCoefficients E.hom x
  apply_s m := by
    rw [level_s]
    exact (levelSection_toLevelCoefficients J N E hN m).symm
  surjective := levelCoefficients.exists_toLevelCoefficients_eq J N
  ker_eq := levelCoefficients.ker_toLevelCoefficients hN

end Level

end SectionedExtension

end TauCeti
