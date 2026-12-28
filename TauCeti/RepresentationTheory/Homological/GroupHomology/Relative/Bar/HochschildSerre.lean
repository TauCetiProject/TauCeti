/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.Restriction
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Conjugation
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.H1

import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Quotient

/-!
# The Hochschild–Serre edge isomorphism for relative `H₁`

The module `TauCeti.RelativeBarH1 H M` is the relative group homology `H₁(G, H; M)` of a subgroup
`H` of a group `G`, by `TauCeti.relativeBarH1Iso`. This file computes it from a normal subgroup.

Let `H` and `N` be subgroups of a group `G`, with `N` normal, and let `M` be a representation of
`G`. The subgroup `H` acts on the pair `(N, N ∩ H)` by conjugation and on `M`, hence on the relative
homology `H₁(N, N ∩ H; M)`, by `h • ([n] ⊗ m) = [h n h⁻¹] ⊗ h • m`. The subgroup `N ∩ H` acts
trivially, and corestriction to `H₁(G, H; M)` is invariant.

If `HN = G`, then `H / (N ∩ H) = G / N =: Q` acts on `H₁(N, N ∩ H; M)`, and corestriction induces an
isomorphism

`H₁(N, N ∩ H; M)_Q ≅ H₁(G, H; M)`.

This is an edge map of the relative Hochschild–Serre spectral sequence
`H_a(Q; H_b(N, N ∩ H; M)) ⇒ H_(a+b)(G, H; M)`, whose row `b = 0` vanishes because
`M_(N ∩ H) → M_N` is onto. The proof here uses no spectral sequence: in the bar presentation
`TauCeti.RelativeBarH1` one has `[h n] ⊗ m = [n] ⊗ m` for `h ∈ H`, and `[h n] ⊗ m ↦ [n] ⊗ m` is a
well-defined cocycle with values in the coinvariants.

As with `TauCeti.RelativeBarH1.cores_mk`, the rule `conjNormalRepresentation_mk` for the action on
`[n] ⊗ m ∈ H₁(N, N ∩ H; M)` is not a `simp` lemma and is used with `rw`.

The isomorphism is natural in `(G, H, N, M)`. It follows that a map of such data which is an
isomorphism on `H₁(N, N ∩ H; M)` and onto on the quotients `Q` is an isomorphism on `H₁(G, H; M)`.

## Main definitions

* `TauCeti.RelativeBarH1.conjNormalRepresentation H N M`: the action of `H` on `H₁(N, N ∩ H; M)`.
* `TauCeti.RelativeBarH1.quotientConjNormalRepresentation`: the action of `G ⧸ N`, if `HN = G`.
* `TauCeti.RelativeBarH1.coresCoinvariants H N M`: corestriction on the coinvariants of `H`.
* `TauCeti.RelativeBarH1.coresCoinvariantsEquiv`,
  `TauCeti.RelativeBarH1.coresQuotientCoinvariantsEquiv`: the edge isomorphism, for the coinvariants
  of `H` and of `G ⧸ N`.

## Main results

* `TauCeti.RelativeBarH1.coresCoinvariantsEquiv_symm_mk_mul`: the inverse of the edge isomorphism
  sends `[h n] ⊗ m` to the class of `[n] ⊗ m`.
* `TauCeti.RelativeBarH1.map_coresCoinvariants`: the edge map is natural.
* `TauCeti.RelativeBarH1.map_bijective_of_mapSubgroupOf_bijective`: comparison of `H₁(G, H; M)` for
  two pairs through their normal subgroups.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §§7.1 and 7.5.
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapter VII, §6.
-/

public section

noncomputable section

open CategoryTheory Representation TauCeti.groupHomology

universe u v w

namespace TauCeti

namespace RelativeBarH1

variable {k : Type u} {G : Type v} [CommRing k] [Group G]
  (H N : Subgroup G) (M : Rep.{w} k G) [N.Normal]

/-! ### The conjugation action -/

/-- The map `[n] ⊗ m ↦ [h n h⁻¹] ⊗ h • m` by which `h ∈ H` acts on `H₁(N, N ∩ H; M)`. -/
private def conjNormalMap (h : H) :
    RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M) →ₗ[k]
      RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M) :=
  map (MulAut.conjNormal (h : G)).toMonoidHom
    (fun n hn ↦ by
      simpa [Subgroup.mem_subgroupOf] using
        H.mul_mem (H.mul_mem h.property hn) (H.inv_mem h.property))
    (conjNormalCoeff N M h)

variable {H N M} in
private lemma conjNormalMap_mk (h : H) (n : N) (m : M.V) :
    conjNormalMap H N M h (mk (H.subgroupOf N) (Rep.res N.subtype M) n m) =
      mk (H.subgroupOf N) (Rep.res N.subtype M) (MulAut.conjNormal (h : G) n) (M.ρ h m) := by
  rw [conjNormalMap, map_mk, conjNormalCoeff_hom_apply, MulEquiv.coe_toMonoidHom]

/-- For a normal subgroup `N` and a subgroup `H` of `G`, the action of `H` on `H₁(N, N ∩ H; M)`
given by `h • ([n] ⊗ m) = [h n h⁻¹] ⊗ h • m`. -/
def conjNormalRepresentation :
    Representation k H (RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M)) where
  toFun := conjNormalMap H N M
  map_one' := hom_ext fun n ↦ LinearMap.ext fun m ↦ (conjNormalMap_mk 1 n m).trans (by simp)
  map_mul' h h' := hom_ext fun n ↦ LinearMap.ext fun m ↦
    (conjNormalMap_mk (h * h') n m).trans <| by
      rw [LinearMap.comp_apply, mul_apply_eq_comp, conjNormalMap_mk, conjNormalMap_mk]
      simp

variable {H N M} in
lemma conjNormalRepresentation_mk (h : H) (n : N) (m : M.V) :
    conjNormalRepresentation H N M h (mk (H.subgroupOf N) (Rep.res N.subtype M) n m) =
      mk (H.subgroupOf N) (Rep.res N.subtype M) (MulAut.conjNormal (h : G) n) (M.ρ h m) :=
  conjNormalMap_mk h n m

/-- The subgroup `N ∩ H` acts trivially on `H₁(N, N ∩ H; M)`. -/
instance : IsTrivial ((conjNormalRepresentation H N M).comp (N.subgroupOf H).subtype) where
  out h := hom_ext fun n ↦ LinearMap.ext fun m ↦ by
    let h' : N := ⟨(h : H), h.property⟩
    have hconj : MulAut.conjNormal ((h : H) : G) n = h' * n * h'⁻¹ := Subtype.ext (by simp [h'])
    have hh' : h' ∈ H.subgroupOf N := (h : H).property
    refine (conjNormalRepresentation_mk (h : H) n m).trans ?_
    rw [hconj]
    -- `h'` acts on `Rep.res N.subtype M` as `h` acts on `M`, by definition (`Rep.coe_res_obj_ρ'`).
    exact mk_conj_apply_of_mem (M := Rep.res N.subtype M) hh' n m

/-- Corestriction to `H₁(G, H; M)` is invariant under the action of `H`. -/
@[simp]
lemma cores_comp_conjNormalRepresentation (h : H) :
    cores H N M ∘ₗ conjNormalRepresentation H N M h = cores H N M :=
  hom_ext fun n ↦ LinearMap.ext fun m ↦ by
    simp only [LinearMap.comp_apply]
    rw [conjNormalRepresentation_mk, cores_mk, cores_mk, MulAut.conjNormal_apply]
    exact mk_conj_apply_of_mem h.property _ m

/-- Corestriction `H₁(N, N ∩ H; M)_H → H₁(G, H; M)` on the coinvariants of the conjugation
action. -/
def coresCoinvariants :
    Coinvariants (conjNormalRepresentation H N M) →ₗ[k] RelativeBarH1 H M :=
  Coinvariants.lift _ (cores H N M) (cores_comp_conjNormalRepresentation H N M)

variable {H N M} in
@[simp]
lemma coresCoinvariants_mk (x : RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M)) :
    coresCoinvariants H N M (Coinvariants.mk _ x) = cores H N M x :=
  Coinvariants.lift_mk _ _ _ x

/-! ### The edge isomorphism -/

section Edge

variable {H N}

/-- The value at `g` of the cocycle on `G`, with values in the coinvariants of
`H₁(N, N ∩ H; M)`, which sends `(h n, m)` to the class of `[n] ⊗ m`. -/
private def edgeCocycle (hHN : H ⊔ N = ⊤) (g : G) :
    M.V →ₗ[k] Coinvariants (conjNormalRepresentation H N M) :=
  have hg := Subgroup.mem_sup_of_normal_right.1 (hHN.ge (Subgroup.mem_top g))
  Coinvariants.mk _ ∘ₗ mk (H.subgroupOf N) (Rep.res N.subtype M)
    ⟨hg.choose_spec.2.choose, hg.choose_spec.2.choose_spec.1⟩

private lemma edgeCocycle_mul_coe (hHN : H ⊔ N = ⊤) {h : G} (hh : h ∈ H) (n : N) (m : M.V) :
    edgeCocycle M hHN (h * n) m = Coinvariants.mk _ (mk _ _ n m) := by
  have hg := Subgroup.mem_sup_of_normal_right.1 (hHN.ge (Subgroup.mem_top (h * n)))
  have hh' := hg.choose_spec.1
  have heq := hg.choose_spec.2.choose_spec.2
  rw [edgeCocycle, LinearMap.comp_apply]
  set h' := hg.choose
  set n' : N := ⟨hg.choose_spec.2.choose, hg.choose_spec.2.choose_spec.1⟩
  have hn : n' = (n' * n⁻¹) * n := (inv_mul_cancel_right _ _).symm
  have hmem : n' * n⁻¹ ∈ H.subgroupOf N := by
    have : (n' : G) * (n : G)⁻¹ = h'⁻¹ * h := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← heq, inv_mul_cancel_left]
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, this]
    exact H.mul_mem (H.inv_mem hh') hh
  rw [hn, mk_mul_apply_of_mem_left hmem]

private lemma edgeCocycle_mul (hHN : H ⊔ N = ⊤) (g g' : G) (m : M.V) :
    edgeCocycle M hHN (g * g') m = edgeCocycle M hHN g (M.ρ g' m) + edgeCocycle M hHN g' m := by
  obtain ⟨h, hh, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hHN.ge (Subgroup.mem_top g))
  obtain ⟨h', hh', n', hn', rfl⟩ :=
    Subgroup.mem_sup_of_normal_right.1 (hHN.ge (Subgroup.mem_top g'))
  lift n to N using hn
  lift n' to N using hn'
  -- `(h n) (h' n') = (h h') ((h'⁻¹ n h') n')`, and `h'⁻¹` acts trivially on the coinvariants.
  have hmul : h * n * (h' * n') = h * h' * ((MulAut.conjNormal h'⁻¹ n * n' : N) : G) := by
    simp [mul_assoc]
  have hconj := Coinvariants.mk_self_apply (conjNormalRepresentation H N M) ⟨h'⁻¹, H.inv_mem hh'⟩
    (mk _ _ n (M.ρ (h' * n') m))
  rw [hmul, edgeCocycle_mul_coe M hHN (H.mul_mem hh hh'), edgeCocycle_mul_coe M hHN hh,
    edgeCocycle_mul_coe M hHN hh', mk_mul_apply, map_add, ← hconj, conjNormalRepresentation_mk]
  simp

/-- **The Hochschild–Serre edge isomorphism for relative `H₁`**: if `N` is normal in `G` and
`HN = G`, corestriction induces an isomorphism from the coinvariants of `H₁(N, N ∩ H; M)` under the
conjugation action of `H` to `H₁(G, H; M)`. -/
def coresCoinvariantsEquiv (hHN : H ⊔ N = ⊤) :
    Coinvariants (conjNormalRepresentation H N M) ≃ₗ[k] RelativeBarH1 H M :=
  .ofLinearMap (coresCoinvariants H N M)
    (lift (edgeCocycle M hHN) (edgeCocycle_mul M hHN) fun h hh ↦ LinearMap.ext fun m ↦ by
      simpa using edgeCocycle_mul_coe M hHN hh 1 m)
    (hom_ext fun g ↦ LinearMap.ext fun m ↦ by
      obtain ⟨h, hh, n, hn, rfl⟩ :=
        Subgroup.mem_sup_of_normal_right.1 (hHN.ge (Subgroup.mem_top g))
      lift n to N using hn
      rw [LinearMap.comp_apply, LinearMap.comp_apply, lift_mk, edgeCocycle_mul_coe M hHN hh,
        coresCoinvariants_mk, cores_mk, LinearMap.id_comp, mk_mul_apply_of_mem_left hh])
    (Coinvariants.hom_ext <| hom_ext fun n ↦ LinearMap.ext fun m ↦ by
      simp only [LinearMap.comp_apply, coresCoinvariants_mk]
      rw [cores_mk, lift_mk]
      simpa using edgeCocycle_mul_coe M hHN H.one_mem n m)

@[simp]
lemma coresCoinvariantsEquiv_apply (hHN : H ⊔ N = ⊤)
    (x : Coinvariants (conjNormalRepresentation H N M)) :
    coresCoinvariantsEquiv M hHN x = coresCoinvariants H N M x := (rfl)

/-- The inverse of the edge isomorphism sends `[h n] ⊗ m`, for `h ∈ H` and `n ∈ N`, to the class of
`[n] ⊗ m`. -/
lemma coresCoinvariantsEquiv_symm_mk_mul (hHN : H ⊔ N = ⊤) {h : G} (hh : h ∈ H) (n : N)
    (m : M.V) :
    (coresCoinvariantsEquiv M hHN).symm (mk H M (h * n) m) =
      Coinvariants.mk _ (mk (H.subgroupOf N) (Rep.res N.subtype M) n m) := by
  rw [LinearEquiv.symm_apply_eq, coresCoinvariantsEquiv_apply, coresCoinvariants_mk, cores_mk,
    mk_mul_apply_of_mem_left hh]

@[simp]
lemma coresCoinvariantsEquiv_symm_mk_coe (hHN : H ⊔ N = ⊤) (n : N) (m : M.V) :
    (coresCoinvariantsEquiv M hHN).symm (mk H M n m) =
      Coinvariants.mk _ (mk (H.subgroupOf N) (Rep.res N.subtype M) n m) := by
  simpa using coresCoinvariantsEquiv_symm_mk_mul M hHN H.one_mem n m

/-- The kernel `N ∩ H` of `H → G ⧸ N` acts trivially on `H₁(N, N ∩ H; M)`. -/
private instance : IsTrivial ((conjNormalRepresentation H N M).comp
    ((QuotientGroup.mk' N).comp H.subtype).ker.subtype) where
  out h := IsTrivial.out (ρ := (conjNormalRepresentation H N M).comp (N.subgroupOf H).subtype)
    ⟨h, Subgroup.mem_subgroupOf.2 ((QuotientGroup.eq_one_iff _).1 (MonoidHom.mem_ker.1 h.property))⟩

/-- If `HN = G`, the group `G ⧸ N` acts on `H₁(N, N ∩ H; M)`: the class of `h ∈ H` acts by
`[n] ⊗ m ↦ [h n h⁻¹] ⊗ h • m`. -/
def quotientConjNormalRepresentation (hHN : H ⊔ N = ⊤) :
    Representation k (G ⧸ N) (RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M)) :=
  (conjNormalRepresentation H N M).ofSurjective ((QuotientGroup.mk' N).comp H.subtype)
    (QuotientGroup.mk'_comp_subtype_surjective_of_sup_eq_top hHN)

@[simp]
lemma quotientConjNormalRepresentation_coe (hHN : H ⊔ N = ⊤) (h : H) :
    quotientConjNormalRepresentation M hHN ((h : G) : G ⧸ N) =
      conjNormalRepresentation H N M h := by
  rw [quotientConjNormalRepresentation]
  -- The class of `h` is the value at `h` of `H → G → G ⧸ N`, by definition.
  exact ofSurjective_apply _ ((QuotientGroup.mk' N).comp H.subtype) _ h

/-- The coinvariants of `H₁(N, N ∩ H; M)` under `H` are those under `G ⧸ N`. -/
def coinvariantsQuotientEquiv (hHN : H ⊔ N = ⊤) :
    Coinvariants (conjNormalRepresentation H N M) ≃ₗ[k]
      Coinvariants (quotientConjNormalRepresentation M hHN) :=
  .ofBijective
    (Coinvariants.compMap _ ((QuotientGroup.mk' N).comp H.subtype) <| MonoidHom.ext fun h ↦
      (quotientConjNormalRepresentation_coe M hHN h).symm)
    (Coinvariants.compMap_bijective _ _ _ fun q ↦ by
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_comp_subtype_surjective_of_sup_eq_top hHN q
      exact ⟨h, (quotientConjNormalRepresentation_coe M hHN h).symm⟩)

@[simp]
lemma coinvariantsQuotientEquiv_mk (hHN : H ⊔ N = ⊤)
    (x : RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M)) :
    coinvariantsQuotientEquiv M hHN (Coinvariants.mk _ x) = Coinvariants.mk _ x :=
  Coinvariants.compMap_mk ..

@[simp]
lemma coinvariantsQuotientEquiv_symm_mk (hHN : H ⊔ N = ⊤)
    (x : RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M)) :
    (coinvariantsQuotientEquiv M hHN).symm (Coinvariants.mk _ x) = Coinvariants.mk _ x := by
  rw [LinearEquiv.symm_apply_eq, coinvariantsQuotientEquiv_mk]

/-- **The Hochschild–Serre edge isomorphism** `H₁(N, N ∩ H; M)_(G/N) ≅ H₁(G, H; M)`, for `N` normal
in `G` and `HN = G`. -/
def coresQuotientCoinvariantsEquiv (hHN : H ⊔ N = ⊤) :
    Coinvariants (quotientConjNormalRepresentation M hHN) ≃ₗ[k] RelativeBarH1 H M :=
  (coinvariantsQuotientEquiv M hHN).symm ≪≫ₗ coresCoinvariantsEquiv M hHN

@[simp]
lemma coresQuotientCoinvariantsEquiv_mk (hHN : H ⊔ N = ⊤)
    (x : RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M)) :
    coresQuotientCoinvariantsEquiv M hHN (Coinvariants.mk _ x) = cores H N M x := by
  rw [coresQuotientCoinvariantsEquiv, LinearEquiv.trans_apply, coinvariantsQuotientEquiv_symm_mk,
    coresCoinvariantsEquiv_apply, coresCoinvariants_mk]

@[simp]
lemma coresQuotientCoinvariantsEquiv_symm_mk_coe (hHN : H ⊔ N = ⊤) (n : N) (m : M.V) :
    (coresQuotientCoinvariantsEquiv M hHN).symm (mk H M n m) =
      Coinvariants.mk _ (mk (H.subgroupOf N) (Rep.res N.subtype M) n m) := by
  rw [LinearEquiv.symm_apply_eq, coresQuotientCoinvariantsEquiv_mk, cores_mk]

end Edge

/-! ### Naturality -/

section Naturality

variable {H N M} {G' : Type*} [Group G'] {H' N' : Subgroup G'} [N'.Normal] {M' : Rep.{w} k G'}
  (f : G →* G') (hH : H ≤ H'.comap f) (hN : N ≤ N'.comap f) (u : M ⟶ Rep.res f M')

/-- The maps `mapSubgroupOf` commute with the conjugation actions. -/
lemma mapSubgroupOf_conjNormalRepresentation (h : H)
    (x : RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M)) :
    mapSubgroupOf f hH hN u (conjNormalRepresentation H N M h x) =
      conjNormalRepresentation H' N' M' ⟨f h, hH h.property⟩ (mapSubgroupOf f hH hN u x) := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | mk n m =>
    have hconj : (⟨f (MulAut.conjNormal (h : G) n),
        Subgroup.mem_comap.1 (hN (Subtype.property _))⟩ : N') =
        MulAut.conjNormal (f h) ⟨f n, Subgroup.mem_comap.1 (hN n.property)⟩ := Subtype.ext (by simp)
    rw [conjNormalRepresentation_mk, mapSubgroupOf_mk, mapSubgroupOf_mk,
      conjNormalRepresentation_mk, hconj, Rep.hom_comm_apply, Rep.coe_res_obj_ρ']

/-- `mapSubgroupOf` as an intertwining map, for the action of `H` through `f` on its target. -/
private def mapSubgroupOfIntertwining :
    IntertwiningMap (conjNormalRepresentation H N M) ((conjNormalRepresentation H' N' M').comp
      ((f.comp H.subtype).codRestrict H' fun h ↦ hH h.property)) where
  __ := mapSubgroupOf f hH hN u
  isIntertwining' h := LinearMap.ext (mapSubgroupOf_conjNormalRepresentation f hH hN u h)

private lemma coe_mapSubgroupOfIntertwining :
    ⇑(mapSubgroupOfIntertwining f hH hN u) = mapSubgroupOf f hH hN u :=
  rfl

/-- The map `H₁(N, N ∩ H; M)_H → H₁(N', N' ∩ H'; M')_(H')` on the coinvariants of the conjugation
actions induced by `f` and `u`. -/
def mapCoinvariants :
    Coinvariants (conjNormalRepresentation H N M) →ₗ[k]
      Coinvariants (conjNormalRepresentation H' N' M') :=
  Coinvariants.compMap _ ((f.comp H.subtype).codRestrict H' fun h ↦ hH h.property) rfl ∘ₗ
    Coinvariants.map _ _ (mapSubgroupOfIntertwining f hH hN u)

@[simp]
lemma mapCoinvariants_mk (x : RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M)) :
    mapCoinvariants f hH hN u (Coinvariants.mk _ x) =
      Coinvariants.mk _ (mapSubgroupOf f hH hN u x) := by
  rw [mapCoinvariants, LinearMap.comp_apply, Coinvariants.map_mk, Coinvariants.compMap_mk,
    coe_mapSubgroupOfIntertwining]

@[simp]
lemma mapCoinvariants_id :
    mapCoinvariants (.id G) H.comap_id.ge N.comap_id.ge (𝟙 M) =
      (LinearMap.id : Coinvariants (conjNormalRepresentation H N M) →ₗ[k] _) :=
  Coinvariants.hom_ext <| LinearMap.ext fun x ↦ by simp

/-- The maps induced on the coinvariants of the conjugation actions compose. -/
lemma mapCoinvariants_comp_mapCoinvariants {G'' : Type*} [Group G''] {H'' N'' : Subgroup G''}
    [N''.Normal] {M'' : Rep.{w} k G''} (f' : G' →* G'') (hH' : H' ≤ H''.comap f')
    (hN' : N' ≤ N''.comap f') (u' : M' ⟶ Rep.res f' M'') :
    mapCoinvariants f' hH' hN' u' ∘ₗ mapCoinvariants f hH hN u =
      mapCoinvariants (H' := H'') (N' := N'') (f'.comp f)
        (by rw [← Subgroup.comap_comap]; exact hH.trans (Subgroup.comap_mono hH'))
        (by rw [← Subgroup.comap_comap]; exact hN.trans (Subgroup.comap_mono hN'))
        (u ≫ (Rep.resFunctor f).map u') :=
  Coinvariants.hom_ext <| LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply]
    rw [mapCoinvariants_mk, mapCoinvariants_mk, mapCoinvariants_mk,
      ← mapSubgroupOf_comp_mapSubgroupOf f hH hN u f' hH' hN' u', LinearMap.comp_apply]

/-- **Naturality of the edge map** `H₁(N, N ∩ H; M)_H → H₁(G, H; M)`. -/
theorem map_coresCoinvariants (x : Coinvariants (conjNormalRepresentation H N M)) :
    map f hH u (coresCoinvariants H N M x) =
      coresCoinvariants H' N' M' (mapCoinvariants f hH hN u x) := by
  induction x using Coinvariants.induction_on with | _ x => simp [map_cores f hH hN u]

/-- **Comparison of relative `H₁` through normal subgroups.** Let `HN = G` with `N` normal, and let
`f : G →* G'` and `u : M ⟶ Res_f M'` satisfy `f(H) ≤ H'`, `f(N) ≤ N'` and `f(H)N' = G'`. If the
induced map `H₁(N, N ∩ H; M) → H₁(N', N' ∩ H'; M')` is bijective, so is
`H₁(G, H; M) → H₁(G', H'; M')`. -/
theorem map_bijective_of_mapSubgroupOf_bijective (hHN : H ⊔ N = ⊤) (hHN' : H.map f ⊔ N' = ⊤)
    (hbij : Function.Bijective (mapSubgroupOf f hH hN u)) : Function.Bijective (map f hH u) := by
  have hsup : H' ⊔ N' = ⊤ :=
    top_le_iff.1 (hHN' ▸ sup_le_sup_right (Subgroup.map_le_iff_le_comap.2 hH) N')
  have hco : Function.Bijective (mapCoinvariants f hH hN u) := by
    rw [mapCoinvariants, LinearMap.coe_comp]
    refine (Coinvariants.compMap_bijective _ _ _ fun h' ↦ ?_).comp
      (IntertwiningMap.coinvariantsMap_bijective _ (coe_mapSubgroupOfIntertwining f hH hN u ▸ hbij))
    -- The class of `h'` modulo `N'` is that of `f h` for some `h ∈ H`.
    obtain ⟨_, ⟨h, hh, rfl⟩, n', hn', heq⟩ :=
      Subgroup.mem_sup_of_normal_right.1 (hHN'.ge (Subgroup.mem_top (h' : G')))
    refine ⟨⟨h, hh⟩, apply_eq_of_coe_eq (conjNormalRepresentation H' N' M') (N'.subgroupOf H')
      ⟨f h, hH hh⟩ h' ?_⟩
    simp [QuotientGroup.eq, Subgroup.mem_subgroupOf, ← heq, hn']
  have hcomp : map f hH u ∘ coresCoinvariantsEquiv M hHN =
      coresCoinvariantsEquiv M' hsup ∘ mapCoinvariants f hH hN u :=
    funext fun x ↦ by simp [map_coresCoinvariants f hH hN u]
  exact (Function.Bijective.of_comp_iff _ (coresCoinvariantsEquiv M hHN).bijective).1
    (hcomp ▸ (coresCoinvariantsEquiv M' hsup).bijective.comp hco)

end Naturality

end RelativeBarH1

end TauCeti
