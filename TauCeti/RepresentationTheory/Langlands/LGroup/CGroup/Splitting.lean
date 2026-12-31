/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.RootsOfUnity
public import TauCeti.RepresentationTheory.Langlands.LGroup.CGroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Splitting
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Topology
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Splittings of the C-group

Let `G` be an affine group with an action of a group `W`, and let `μ₂ → G` be a central homomorphism
that is fixed by `W`. The C-group is `((G × 𝔾ₘ) / μ₂)(K) ⋊ W`, and its homomorphism `d` to `Kˣ`
sends the class `[(g, z)]` to `z²`. In general the values of `d` on the classes `[(g, z)]` are
squares only. This file shows that `d` has a section, and so is surjective for every `K`, if
`μ₂ → G` is the restriction of a cocharacter `f : 𝔾ₘ → G`. The section sends `z²` to `[(f z, z)]`,
which depends only on `z²`. It is constructed as a homomorphism of affine groups, so it is also
defined at the units of `K` that are not squares.

If `f` is central and fixed by `W`, then the values of the section are central in the C-group. So
the C-group is the product of the L-group, which is the kernel of `d`, and `Kˣ`. This is how a
twisting element identifies the two groups in the work of Buzzard and Gee.

## Main definitions

* `TauCeti.Langlands.CGroup.ofCocharacter`: the section of `d` given by a cocharacter.
* `TauCeti.Langlands.CGroup.prodMulEquiv`: the isomorphism from the product of the L-group and `Kˣ`
  to the C-group, for a central cocharacter that is fixed by `W`.

## Main results

* `TauCeti.Langlands.CGroup.ofCocharacter_sq`: the section sends `z²` to `[(f z, z)]`.
* `TauCeti.Langlands.CGroup.d_ofCocharacter`: it is a section of `d`.
* `TauCeti.Langlands.CGroup.d_surjective` and
  `TauCeti.Langlands.CGroup.prod_d_rightHom_surjective`: the C-group maps onto `Kˣ` and onto
  `Kˣ × W`.
* `TauCeti.Langlands.CGroup.prodMulEquiv_symm_mk`: the isomorphism from the C-group to the product
  sends `[(g, z)]` to `(g (f z)⁻¹, z²)`.
* `TauCeti.Langlands.CGroup.continuous_prodMulEquiv` and
  `TauCeti.Langlands.CGroup.continuous_prodMulEquiv_symm`: the isomorphism is a homeomorphism.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §§5.2–5.3.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup
open TauCeti.RootsOfUnityGroup TauCeti.PointTopology

namespace TauCeti.Langlands.CGroup

universe u v w

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Module.Flat k H]
  {W : Type v} [Group W] {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (σ : W →* Aut H)
  (hσ : ∀ w, ε.comp (σ w).asIso.hom.hom = ε)
  {f : H →ₐc[k] LaurentPolynomial k} (hf : f.restrictRootsOfUnity 2 = ε)

private theorem powMonoidHom_two_injective :
    Function.Injective (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ) :=
  pow_left_injective two_ne_zero

/-- The coordinate map of the homomorphism `𝔾ₘ → (G × 𝔾ₘ) / μ₂`, `z² ↦ [(f z, z)]`. -/
private def splittingCoordinate :
    centralPushout hε (toMultiplicativeZMod_surjective 2) →ₐc[k]
      MonoidAlgebra k (Multiplicative ℤ) :=
  CentralPushout.splitting hε (toMultiplicativeZMod_surjective 2)
    powMonoidHom_two_injective
    (ker_toMultiplicativeZMod_eq_range 2).le
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp f) <| by
      -- Every element of `ℤ/2` is its own inverse.
      have h : (toMultiplicativeZMod 2)⁻¹ = toMultiplicativeZMod 2 :=
        MonoidHom.ext_mint (by
          simp only [inv_apply, toMultiplicativeZMod_ofAdd, Int.cast_one]
          decide)
      rw [h, ← BialgHom.restrictRootsOfUnity_def, hf]

private theorem splittingCoordinate_comp_map (g : H →ₐc[k] H) (hg : ε.comp g = ε)
    (hfg : f.comp g = f) : (splittingCoordinate hε hf).comp (CentralPushout.map hε hε _ g hg) =
      splittingCoordinate hε hf := by
  simp only [splittingCoordinate, CentralPushout.splitting_comp_map, BialgHom.comp_assoc, hfg]

private theorem isCentralPoint_splittingCoordinate
    (hf₁ : HopfAlgebra.IsCentralPoint (toConv f.toAlgHom)) :
    HopfAlgebra.IsCentralPoint (toConv (splittingCoordinate hε hf).toAlgHom) :=
  CentralPushout.isCentralPoint_splitting hε _ _ _ _ _ <| by
    convert hf₁.mapValue (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.toAlgHom
    rw [AlgHom.mapValue_apply]
    exact AlgHom.ext fun h ↦ by simp

variable (K : Type w) [CommRing K] [Algebra k K]

/-- **The homomorphism `Kˣ → ^CG` given by a cocharacter `f` of `G` that extends `μ₂ → G`.** It
sends `z²` to `[(f z, z)]`, and it splits the homomorphism `d`. -/
def ofCocharacter : Kˣ →* CGroup hε σ hσ K :=
  inl.comp <| (BialgHom.mapDomain (splittingCoordinate hε hf)).comp <|
    (DiagonalizableGroup.pointsMulEquiv (R := k)).symm.toMonoidHom.comp
      (zpowersMulHom Kˣ).toMonoidHom

private theorem ofCocharacter_apply (u : Kˣ) : ofCocharacter hε σ hσ hf K u =
    inl (BialgHom.mapDomain (splittingCoordinate hε hf)
      ((DiagonalizableGroup.pointsMulEquiv (R := k)).symm (zpowersMulHom Kˣ u))) :=
  (rfl)

/-- The homomorphism given by `f` sends `z²` to `[(f z, z)]`. -/
@[simp]
theorem ofCocharacter_sq (z : Kˣ) :
    ofCocharacter hε σ hσ hf K (z ^ 2) = mk hε σ hσ K (Cocharacter.pointsHom K f z, z) := by
  have h : zpowersMulHom Kˣ (z ^ 2) = (zpowersMulHom Kˣ z).comp (powMonoidHom 2) :=
    MonoidHom.ext_mint (by simp)
  have hz : zpowersMulHom Kˣ z = zpowersHom Kˣ z := MonoidHom.ext_mint (by simp)
  rw [ofCocharacter_apply, mk_apply, h, splittingCoordinate,
    CentralPushout.mapDomain_splitting_comp, hz,
    BialgHom.mapDomain_toMultiplicativeBialgEquiv_comp_pointsMulEquiv_symm]

/-- The values of the homomorphism given by `f` have trivial image in `W`. -/
@[simp]
theorem ofCocharacter_right (u : Kˣ) : (ofCocharacter hε σ hσ hf K u).right = 1 := by
  rw [ofCocharacter_apply, right_inl]

/-- **The homomorphism given by `f` splits `d`.** -/
@[simp]
theorem d_ofCocharacter (u : Kˣ) : d hε σ hσ K (ofCocharacter hε σ hσ hf K u) = u := by
  rw [d_apply, ofCocharacter_apply, left_inl, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    splittingCoordinate, CentralPushout.splitting_comp_toDiagonalizable]
  simp

/-- The homomorphism given by `f` is continuous. -/
theorem continuous_ofCocharacter [TopologicalSpace K] [IsTopologicalSemiring K]
    [TopologicalSpace W] : Continuous (ofCocharacter hε σ hσ hf K) := by
  refine (SemidirectProduct.continuous_inl.comp <| (BialgHom.continuous_mapDomain _).comp <|
    continuous_iff_pointsMulEquiv.mpr fun n ↦ ?_).congr
      fun u ↦ (ofCocharacter_apply hε σ hσ hf K u).symm
  exact (continuous_zpow n.toAdd).congr fun u ↦ by simp

variable {K} in
/-- The homomorphism given by `f` is compatible with a change of coefficients. -/
@[simp]
theorem mapValue_ofCocharacter {K' : Type*} [CommRing K'] [Algebra k K'] (φ : K →ₐ[k] K') (u : Kˣ) :
    LGroup.mapValue _ φ (ofCocharacter hε σ hσ hf K u) =
      ofCocharacter hε σ hσ hf K' (Units.map (φ : K →* K') u) := by
  have h : (Units.map (φ : K →* K')).comp (zpowersMulHom Kˣ u) =
      zpowersMulHom K'ˣ (Units.map (φ : K →* K') u) := MonoidHom.ext_mint (by simp)
  rw [ofCocharacter_apply, ofCocharacter_apply, LGroup.mapValue_inl,
    ← BialgHom.mapDomain_mapValue_apply, ← h]
  congr 2
  exact DiagonalizableGroup.pointsMulEquiv.injective <| by
    rw [DiagonalizableGroup.pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    -- The two sides are spelled with `Units.map` of `φ` as a ring and as a monoid homomorphism.
    rfl

/-- If `W` fixes the cocharacter `f`, then the homomorphism given by `f` commutes with `W`. -/
theorem commute_inr_ofCocharacter {w : W} (hw : f.comp (σ w).asIso.hom.hom = f) (u : Kˣ) :
    Commute (inr w) (ofCocharacter hε σ hσ hf K u) := by
  rw [ofCocharacter_apply, ← Commute.inv_left_iff, ← map_inv]
  refine commute_inr_inl ?_
  rw [CommHopfAlgCat.pointsAction_apply, map_inv, inv_inv,
    CentralPushout.mapAut_apply_asIso_hom_hom, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    splittingCoordinate_comp_map _ _ _ _ hw]

include hf in
/-- **The homomorphism from the C-group to `Kˣ × W` is surjective** for every ring `K`, if the
homomorphism `μ₂ → G` extends to a cocharacter. -/
theorem prod_d_rightHom_surjective :
    Function.Surjective ((d hε σ hσ K).prod rightHom) := fun ⟨u, w⟩ ↦
  ⟨ofCocharacter hε σ hσ hf K u * inr w, by simp⟩

include hf in
/-- **The homomorphism `d` is surjective** for every ring `K`, if the homomorphism `μ₂ → G` extends
to a cocharacter. -/
theorem d_surjective : Function.Surjective (d hε σ hσ K) := fun u ↦
  ⟨ofCocharacter hε σ hσ hf K u, d_ofCocharacter ..⟩

/-! ### The product decomposition for a central cocharacter -/

section Central

variable (hf₁ : HopfAlgebra.IsCentralPoint (toConv f.toAlgHom))
  (hf₂ : ∀ w, f.comp (σ w).asIso.hom.hom = f)
include hf₁ hf₂

/-- If `f` is central and fixed by `W`, the homomorphism given by `f` commutes with the
C-group. -/
theorem commute_ofCocharacter (x : CGroup hε σ hσ K) (u : Kˣ) :
    Commute x (ofCocharacter hε σ hσ hf K u) := by
  rw [← inl_left_mul_inr_right x]
  refine .mul_left ?_ (commute_inr_ofCocharacter hε σ hσ hf K (hf₂ _) u)
  rw [ofCocharacter_apply]
  refine .map ?_ inl
  -- The point given by `u` is a specialization of the coordinate map, which is a central point.
  convert ((isCentralPoint_splittingCoordinate hε hf hf₁).commute_mapValue
    ((DiagonalizableGroup.pointsMulEquiv (R := k)).symm (zpowersMulHom Kˣ u)).ofConv x.left).symm
  rw [BialgHom.mapDomain_apply, AlgHom.mapValue_apply]

/-- **The C-group is the product of the L-group and `Kˣ`** if the homomorphism `μ₂ → G` extends to a
central cocharacter `f` that is fixed by `W`. The isomorphism sends `(x, z²)` to `x [(f z, z)]`. -/
def prodMulEquiv : LGroup σ K × Kˣ ≃* CGroup hε σ hσ K :=
  .ofBijective ((ofLGroup hε σ hσ K).noncommCoprod (ofCocharacter hε σ hσ hf K)
    fun _ _ ↦ commute_ofCocharacter hε σ hσ hf K hf₁ hf₂ _ _) <| by
      refine ⟨(injective_iff_map_eq_one _).mpr fun ⟨x, u⟩ h ↦ ?_, fun x ↦ ?_⟩
      · rw [MonoidHom.noncommCoprod_apply] at h
        obtain rfl : u = 1 := by simpa using congrArg (d hε σ hσ K) h
        rw [map_one, mul_one, map_eq_one_iff _ (ofLGroup_injective hε σ hσ K)] at h
        exact Prod.ext h rfl
      · obtain ⟨y, hy⟩ : x * (ofCocharacter hε σ hσ hf K (d hε σ hσ K x))⁻¹ ∈
            (ofLGroup hε σ hσ K).range := by
          rw [range_ofLGroup, MonoidHom.mem_ker, map_mul, map_inv, d_ofCocharacter, mul_inv_cancel]
        exact ⟨(y, d hε σ hσ K x), by
          rw [MonoidHom.noncommCoprod_apply, hy, inv_mul_cancel_right]⟩

@[simp]
theorem prodMulEquiv_apply (x : LGroup σ K × Kˣ) :
    prodMulEquiv hε σ hσ hf K hf₁ hf₂ x =
      ofLGroup hε σ hσ K x.1 * ofCocharacter hε σ hσ hf K x.2 :=
  (rfl)

/-- The second component of the inverse isomorphism is `d`. -/
@[simp]
theorem prodMulEquiv_symm_snd (x : CGroup hε σ hσ K) :
    ((prodMulEquiv hε σ hσ hf K hf₁ hf₂).symm x).2 = d hε σ hσ K x := by
  obtain ⟨y, rfl⟩ := (prodMulEquiv hε σ hσ hf K hf₁ hf₂).surjective x
  rw [MulEquiv.symm_apply_apply, prodMulEquiv_apply]
  simp

/-- The isomorphism is compatible with the projections to `W`. -/
@[simp]
theorem prodMulEquiv_symm_fst_right (x : CGroup hε σ hσ K) :
    ((prodMulEquiv hε σ hσ hf K hf₁ hf₂).symm x).1.right = x.right := by
  obtain ⟨y, rfl⟩ := (prodMulEquiv hε σ hσ hf K hf₁ hf₂).surjective x
  rw [MulEquiv.symm_apply_apply, prodMulEquiv_apply]
  simp

/-- The inverse isomorphism sends `[(g, z)]` to `(g (f z)⁻¹, z²)`. -/
@[simp]
theorem prodMulEquiv_symm_mk (x : WithConv (H →ₐ[k] K) × Kˣ) :
    (prodMulEquiv hε σ hσ hf K hf₁ hf₂).symm (mk hε σ hσ K x) =
      (inl (x.1 * (Cocharacter.pointsHom K f x.2)⁻¹), x.2 ^ 2) := by
  rw [MulEquiv.symm_apply_eq, prodMulEquiv_apply, ofLGroup_inl, ofCocharacter_sq, ← map_mul]
  simp

section Topology

variable [TopologicalSpace K] [IsTopologicalSemiring K] [TopologicalSpace W]

omit [TopologicalSpace K] [IsTopologicalSemiring K] [TopologicalSpace W] in
private theorem prodMulEquiv_left (x : LGroup σ K × Kˣ) :
    (prodMulEquiv hε σ hσ hf K hf₁ hf₂ x).left =
      (ofCocharacter hε σ hσ hf K x.2).left *
        BialgHom.mapDomain (CentralPushout.inl hε (toMultiplicativeZMod_surjective 2))
          x.1.left := by
  rw [prodMulEquiv_apply, (commute_ofCocharacter hε σ hσ hf K hf₁ hf₂ _ _).eq, mul_left,
    ofCocharacter_right, map_one, MulAut.one_apply, ofLGroup_left]

/-- The isomorphism from the product of the L-group and `Kˣ` to the C-group is continuous. -/
theorem continuous_prodMulEquiv : Continuous (prodMulEquiv hε σ hσ hf K hf₁ hf₂) := by
  refine SemidirectProduct.continuous_iff.mpr ⟨?_, ?_⟩
  · simp only [prodMulEquiv_left]
    exact (continuous_left.comp ((continuous_ofCocharacter hε σ hσ hf K).comp continuous_snd)).mul
      ((BialgHom.continuous_mapDomain _).comp (continuous_left.comp continuous_fst))
  · exact (SemidirectProduct.continuous_right.comp continuous_fst).congr fun x ↦ by
      rw [prodMulEquiv_apply, mul_right, ofLGroup_right, ofCocharacter_right, mul_one,
        Function.comp_apply]

omit [IsTopologicalSemiring K] in
/-- The isomorphism from the C-group to the product of the L-group and `Kˣ` is continuous. No
continuity of the operations of `K` is needed, since the isomorphism is given by a homomorphism of
affine groups. -/
theorem continuous_prodMulEquiv_symm :
    Continuous (prodMulEquiv hε σ hσ hf K hf₁ hf₂).symm := by
  refine .prodMk (SemidirectProduct.continuous_iff.mpr ⟨?_, ?_⟩) ?_
  · -- The group `G(K)` has the subspace topology of the points of `E = (G × 𝔾ₘ) / μ₂`.
    refine (BialgHom.isEmbedding_mapDomain_of_surjective _ (CentralPushout.inl_surjective hε
      (toMultiplicativeZMod_surjective 2))).continuous_iff.mpr ?_
    -- The coordinate map `s` of the endomorphism of `E` given by `d` and the section, and the
    -- coordinate map `η` of the morphism `x ↦ (s x)⁻¹ x` of `E`.
    let s := (CentralPushout.toDiagonalizable hε (toMultiplicativeZMod_surjective 2)
      (toMultiplicativeZMod_comp_powMonoidHom 2)).comp (splittingCoordinate hε hf)
    let η := (toConv s.toAlgHom)⁻¹ * toConv (AlgHom.id k _)
    have hη : Continuous fun x : CGroup hε σ hσ K ↦ AlgHom.mapValue x.left.ofConv η :=
      continuous_withConv_iff.mpr fun q ↦
        ((continuous_eval_ofConv (η.ofConv q)).comp continuous_left).congr fun x ↦ by
          simp [AlgHom.mapValue_apply]
    refine hη.congr fun x ↦ ?_
    have h := prodMulEquiv_left hε σ hσ hf K hf₁ hf₂ ((prodMulEquiv hε σ hσ hf K hf₁ hf₂).symm x)
    rw [MulEquiv.apply_symm_apply, prodMulEquiv_symm_snd, ofCocharacter_apply, left_inl,
      ← pointsMulEquiv_mapDomain_toDiagonalizable_left, MulEquiv.symm_apply_apply,
      ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp] at h
    have hs : AlgHom.mapValue x.left.ofConv (toConv s.toAlgHom) = BialgHom.mapDomain s x.left := by
      rw [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
    have hid : AlgHom.mapValue x.left.ofConv (toConv (AlgHom.id k _)) = x.left := by
      rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
    rw [Function.comp_apply, map_mul, map_inv, hs, hid, inv_mul_eq_iff_eq_mul]
    exact h
  · exact SemidirectProduct.continuous_right.congr fun x ↦
      (prodMulEquiv_symm_fst_right hε σ hσ hf K hf₁ hf₂ x).symm
  · exact (continuous_d hε σ hσ K).congr fun x ↦
      (prodMulEquiv_symm_snd hε σ hσ hf K hf₁ hf₂ x).symm

end Topology

end Central

end TauCeti.Langlands.CGroup
