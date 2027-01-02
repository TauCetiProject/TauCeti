/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Quotient.LeftAction
public import TauCeti.RepresentationTheory.HarishChandra.Basic
public import TauCeti.RepresentationTheory.OfMulAction.Biset.Tensor
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.RepresentationTheory.Invariants

/-!
# Harish-Chandra restriction as tensoring with a permutation bimodule

Let `P` be a subgroup of a group `G` and `π : P →* L` a surjective homomorphism with finite
kernel `U`, for instance a parabolic subgroup `P = L ⋉ U` of a finite reductive group with its
projection onto a Levi factor. The group `L` acts on the left of the right cosets `U \ G` through
lifts along `π`, `π p • U g = U p g`, so that `U \ G` is an `(L, G)`-biset and `k[U \ G]` a
`(k[L], k[G])`-bimodule. Harish-Chandra restriction `*R^G_{L⊂P}` is the functor
`N ↦ Hom_{k[G]}(k[G ⧸ U], N)`, that is, the space `N^U` of `U`-invariants with its action of `L`,
which is the definition of `Rep.harishChandraRes`. When the order of `U` is invertible in `k`, it is
also given by tensoring with the bimodule `k[U \ G]`. This file constructs, under that hypothesis,
the isomorphism

`k[U \ G] ⊗_{k[G]} N ≃ N^U = *R^G_{L⊂P}(N)`, `[U g] ⊗ n ↦ e_U (g • n)`, with inverse `v ↦ [U] ⊗ v`,

naturally in the representation `N` of `G`, where `e_U = (#U)⁻¹ ∑ u ∈ U, u` is the averaging
projection `Rep.kerAverage` onto `N^U`. The tensor product is the module `N_U` of `U`-coinvariants,
so the hypothesis on the order of `U` is what allows it to be compared with the invariants: for
`U = G` of order `p` over `k = 𝔽_p` and `N = k[G]`, the map `N_U → N^U` given by the sum over `U` is
an isomorphism, but for `N = k` it is zero.

As for induction (`TauCeti.bisetTensorFunctorIsoHarishChandraInd`), the action of `L` on `U \ G` is
an instance argument, pinned down by the hypothesis that `π p` moves the base coset `U` to `U p`.
The canonical realisation is the left action of `P ⧸ N` on `N \ G` for a normal subgroup `N` of `P`
(`Subgroup.mk_smul_quotientRightRel_mk`), for which the hypotheses hold by construction.

The isomorphisms ask that `U` be finite and that its order be a unit in `k`, as propositions. Only
the formulas in terms of `Rep.kerAverage` ask for the `Fintype` and `Invertible` instances from
which that projection is built.

## Main definitions

* `Rep.bisetTensorEquivKerInvariants`: the equivalence of representations of `L` between
  `k[U \ G] ⊗_{k[G]} N` and `N^U`.
* `TauCeti.bisetTensorFunctorIsoHarishChandraRes`: the natural isomorphism between the functor
  `k[U \ G] ⊗_{k[G]} -` and `Rep.harishChandraRes k P π hπ`.
* `TauCeti.bisetTensorFunctorIsoHarishChandraResMk`: the same for the quotient map `P → P ⧸ N` by
  a normal subgroup `N` of `P`.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations* (2015),
  Definition 9.2, Remark 9.3 and Proposition 9.4.
* S. Bouc, *Biset functors for finite groups*, Lecture Notes in Math. **1990**, Springer, 2010,
  Chapter 1 (restriction and deflation as tensoring with bisets).
-/

public noncomputable section

open CategoryTheory MonoidAlgebra MulOpposite QuotientGroup Representation
open scoped TensorProduct

universe w u v v'

namespace Rep

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {P : Subgroup G} {L : Type v'}
  [Group L] {π : P →* L} (hπ : Function.Surjective π) {U : Subgroup G}
  (N : Rep.{w} k G)

section Average

variable [Fintype π.ker] [Invertible (Fintype.card π.ker : k)]

/-- For `U` contained in `ker π`, the averages of `a • n` and `b • n` over `ker π` agree when
`U a = U b`. -/
private theorem kerAverage_hom_ρ_apply_eq (hU : U ≤ π.ker.map P.subtype) {a b : G}
    (hab : b * a⁻¹ ∈ U) (n : N) :
    (kerAverage π hπ (res P.subtype N)).hom (N.ρ a n) =
      (kerAverage π hπ (res P.subtype N)).hom (N.ρ b n) := by
  obtain ⟨u, hu, hu'⟩ := Subgroup.mem_map.mp (hU hab)
  have hb : N.ρ b n = (res P.subtype N).ρ u (N.ρ a n) := by
    rw [Subgroup.subtype_apply] at hu'
    simp [hu', ← mul_apply_eq_comp, ← map_mul]
  rw [hb, hom_comm_apply, coe_res_obj_ρ', π.mem_ker.1 hu, map_one, one_apply_eq_self]

/-- The linear map `n ↦ e_{ker π} (g • n)` from `N` to `N^{ker π}` attached to a right coset
`U g`, for `U` contained in `ker π`. -/
private def cosetAverage (hU : U ≤ π.ker.map P.subtype) (x : Quotient (rightRel U)) :
    N →ₗ[k] kerInvariants π hπ (res P.subtype N) :=
  Quotient.liftOn' x (fun g ↦ (kerAverage π hπ (res P.subtype N)).hom.toLinearMap ∘ₗ N.ρ g)
    fun _ _ hab ↦ LinearMap.ext <|
      kerAverage_hom_ρ_apply_eq hπ N hU (rightRel_apply.mp hab)

private theorem cosetAverage_mk (hU : U ≤ π.ker.map P.subtype) (g : G) (n : N) :
    cosetAverage hπ N hU (Quotient.mk'' g) n =
      (kerAverage π hπ (res P.subtype N)).hom (N.ρ g n) :=
  (rfl)

/-- The map `k[U \ G] ⊗_{k[G]} N → N^{ker π}`, `[U g] ⊗ n ↦ e_{ker π} (g • n)`. -/
private def bisetTensorToKerInvariants (hU : U ≤ π.ker.map P.subtype) :
    (N.ρ.bisetTprod (Quotient (rightRel U))).Coinvariants →ₗ[k]
      kerInvariants π hπ (res P.subtype N) :=
  Coinvariants.lift _
    (TensorProduct.lift (Finsupp.linearCombination k (cosetAverage hπ N hU) ∘ₗ
      (coeffLinearEquiv k).toLinearMap)) fun g ↦ by
    ext x n
    induction x using Quotient.inductionOn with
    | h a =>
      have h : (op g)⁻¹ • (Quotient.mk'' a : Quotient (rightRel U)) = Quotient.mk'' (a * g⁻¹) := by
        rw [← MulOpposite.op_inv, Subgroup.op_smul_quotientRightRel_mk]
      have key : cosetAverage hπ N hU (Quotient.mk'' (a * g⁻¹)) (N.ρ g n) =
          cosetAverage hπ N hU (Quotient.mk'' a) n := by
        rw [cosetAverage_mk, cosetAverage_mk, ← mul_apply_eq_comp, ← map_mul,
          inv_mul_cancel_right]
      rw [← Quotient.mk''_eq_mk]
      simpa [ofMulAction_single, h] using key

private theorem bisetTensorToKerInvariants_mk (hU : U ≤ π.ker.map P.subtype) (g : G) (r : k)
    (n : N) :
    bisetTensorToKerInvariants hπ N hU
        (Coinvariants.mk _ (single (Quotient.mk'' g : Quotient (rightRel U)) r ⊗ₜ n)) =
      (kerAverage π hπ (res P.subtype N)).hom (N.ρ g (r • n)) := by
  rw [map_smul, map_smul, ← cosetAverage_mk hπ N hU]
  simp [bisetTensorToKerInvariants]

variable [MulAction L (Quotient (rightRel U))] [SMulCommClass L Gᵐᵒᵖ (Quotient (rightRel U))]

omit [SMulCommClass L Gᵐᵒᵖ (Quotient (rightRel U))] in
/-- If `π p` moves the base coset `U` to `U p` for every `p` in `P`, then in `k[U \ G] ⊗_{k[G]} N`
the vector `[U] ⊗ n` is unchanged when `n` is averaged over `ker π`. -/
private theorem mk_single_one_tmul_kerAverage
    (h : ∀ p : P, π p • (Quotient.mk'' 1 : Quotient (rightRel U)) = Quotient.mk'' (p : G)) (n : N) :
    Coinvariants.mk (N.ρ.bisetTprod (Quotient (rightRel U)))
        (single (Quotient.mk'' 1) 1 ⊗ₜ
          ((kerAverage π hπ (res P.subtype N)).hom n : res P.subtype N)) =
      Coinvariants.mk _ (single (Quotient.mk'' 1) (1 : k) ⊗ₜ n) := by
  have hu (u : π.ker) : Coinvariants.mk (N.ρ.bisetTprod (Quotient (rightRel U)))
        (single (Quotient.mk'' 1) 1 ⊗ₜ N.ρ (u : P) n) =
      Coinvariants.mk _ (single (Quotient.mk'' 1) (1 : k) ⊗ₜ n) := by
    rw [← coinvariants_mk_single_op_smul_tmul, Subgroup.op_smul_quotientRightRel_mk, one_mul, ← h,
      π.mem_ker.mp u.property, one_smul]
  rw [coe_kerAverage_hom_apply, Representation.averageMap_apply]
  simp only [TensorProduct.tmul_smul, TensorProduct.tmul_sum, map_smul, map_sum,
    MonoidHom.comp_apply, Subgroup.subtype_apply, hu, Fintype.invOf_card_smul_sum_const]

/-- The map `k[U \ G] ⊗_{k[G]} N → N^{ker π}` is equivariant for `L` on the generators
`[U g] ⊗ n`. -/
private theorem bisetTensorToKerInvariants_bisetTensor_mk (hU : U ≤ π.ker.map P.subtype)
    (h : ∀ p : P, π p • (Quotient.mk'' 1 : Quotient (rightRel U)) = Quotient.mk'' (p : G))
    (p : P) (g : G) (r : k) (n : N) :
    bisetTensorToKerInvariants hπ N hU (N.ρ.bisetTensor L (Quotient (rightRel U)) (π p)
        (Coinvariants.mk _ (single (Quotient.mk'' g) r ⊗ₜ n))) =
      (kerInvariants π hπ (res P.subtype N)).ρ (π p) (bisetTensorToKerInvariants hπ N hU
        (Coinvariants.mk _ (single (Quotient.mk'' g) r ⊗ₜ n))) := by
  rw [bisetTensor_mk_tmul, ofMulAction_single,
    TauCeti.smul_quotientRightRel_mk_of_smul_mk_one (h p), bisetTensorToKerInvariants_mk,
    bisetTensorToKerInvariants_mk, map_mul, mul_apply_eq_comp, ← Subgroup.subtype_apply,
    ← coe_res_obj_ρ', hom_comm_apply, coe_res_obj_ρ']

/-- The equivalence `Rep.bisetTensorEquivKerInvariants` below, built from the instances that the
averaging projection `Rep.kerAverage` asks for. -/
private def bisetTensorEquivKerInvariantsAux (hU : U ≤ π.ker.map P.subtype)
    (h : ∀ p : P, π p • (Quotient.mk'' 1 : Quotient (rightRel U)) = Quotient.mk'' (p : G)) :
    (N.ρ.bisetTensor L (Quotient (rightRel U))).Equiv (kerInvariants π hπ (res P.subtype N)).ρ :=
  .mk (.ofLinearMap (bisetTensorToKerInvariants hπ N hU)
      (Coinvariants.mk _ ∘ₗ TensorProduct.mk k k[Quotient (rightRel U)] N
        (single (Quotient.mk'' 1) 1) ∘ₗ Submodule.subtype _)
      (LinearMap.ext fun v ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          Submodule.subtype_apply, TensorProduct.mk_apply, bisetTensorToKerInvariants_mk, one_smul,
          map_one, one_apply_eq_self, LinearMap.id_apply, kerAverage_hom_apply_coe])
      (by
        ext x n
        induction x using Quotient.inductionOn with
        | h g =>
          simp only [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply,
            TensorProduct.curry_apply, LinearMap.restrictScalars_self, lsingle_apply,
            LinearMap.id_apply, TensorProduct.mk_apply, Submodule.subtype_apply,
            ← Quotient.mk''_eq_mk]
          rw [bisetTensorToKerInvariants_mk, mk_single_one_tmul_kerAverage hπ N h,
            ← coinvariants_mk_single_op_smul_tmul, Subgroup.op_smul_quotientRightRel_mk, one_mul,
            one_smul])) fun l ↦ by
    obtain ⟨p, rfl⟩ := hπ l
    ext x n
    induction x using Quotient.inductionOn with
    | h g =>
      simp only [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply,
        TensorProduct.curry_apply, LinearMap.restrictScalars_self, lsingle_apply,
        LinearEquiv.toLinearMap_ofLinearMap, ← Quotient.mk''_eq_mk]
      rw [bisetTensorToKerInvariants_bisetTensor_mk hπ N hU h]

end Average

variable [MulAction L (Quotient (rightRel U))] [SMulCommClass L Gᵐᵒᵖ (Quotient (rightRel U))]

/-- **Tensoring with the permutation bimodule of `U \ G` is taking `U`-invariants.** Let
`π : P →* L` be a surjective homomorphism from a subgroup `P` of `G`, with finite kernel of order
a unit in `k`, and let `L` act on the left of the right cosets `U \ G`, commuting with `G`, in
such a way that `π p` moves the base coset `U` to `U p`, where `U` lies in the kernel of `π` (it is
then equal to it). For a representation `N` of `G`, the representation of `L` on
`k[U \ G] ⊗_{k[G]} N` is equivalent to the `ker π`-invariants of `N`, by
`[U g] ⊗ n ↦ e (g • n)` with inverse `v ↦ [U] ⊗ v`, for the averaging projection `e` over
`ker π`. -/
def bisetTensorEquivKerInvariants [Finite π.ker] (hk : IsUnit (Nat.card π.ker : k))
    (hU : U ≤ π.ker.map P.subtype)
    (h : ∀ p : P, π p • (Quotient.mk'' 1 : Quotient (rightRel U)) = Quotient.mk'' (p : G)) :
    (N.ρ.bisetTensor L (Quotient (rightRel U))).Equiv (kerInvariants π hπ (res P.subtype N)).ρ :=
  letI : Fintype π.ker := Fintype.ofFinite _
  letI : Invertible (Fintype.card π.ker : k) :=
    (Nat.card_eq_fintype_card (α := π.ker) ▸ hk).invertible
  bisetTensorEquivKerInvariantsAux hπ N hU h

variable {N} (hk : IsUnit (Nat.card π.ker : k)) (hU : U ≤ π.ker.map P.subtype)
  (h : ∀ p : P, π p • (Quotient.mk'' 1 : Quotient (rightRel U)) = Quotient.mk'' (p : G))

/-- `Rep.bisetTensorEquivKerInvariants` sends the generator `[U g] ⊗ n` to the average of `g • n`
over `ker π`. -/
@[simp]
theorem bisetTensorEquivKerInvariants_mk_single_tmul [Fintype π.ker]
    [Invertible (Fintype.card π.ker : k)] (g : G) (r : k) (n : N) :
    N.bisetTensorEquivKerInvariants hπ hk hU h
        (Coinvariants.mk _ (single (Quotient.mk'' g : Quotient (rightRel U)) r ⊗ₜ n)) =
      (kerAverage π hπ (res P.subtype N)).hom (N.ρ g (r • n)) := by
  -- The instances chosen in the definition agree with the given ones.
  have key : N.bisetTensorEquivKerInvariants hπ hk hU h =
      bisetTensorEquivKerInvariantsAux hπ N hU h := by
    unfold bisetTensorEquivKerInvariants
    congr! with e
    exact Subsingleton.helim (by rw [e]) _ _
  rw [key, bisetTensorEquivKerInvariantsAux, Representation.Equiv.mk_apply,
    LinearEquiv.coe_ofLinearMap, bisetTensorToKerInvariants_mk]

variable [Finite π.ker]

/-- The inverse of `Rep.bisetTensorEquivKerInvariants` sends a `ker π`-invariant vector `v` to
`[U] ⊗ v`. -/
@[simp]
theorem bisetTensorEquivKerInvariants_symm_apply (v : kerInvariants π hπ (res P.subtype N)) :
    (N.bisetTensorEquivKerInvariants hπ hk hU h).symm v =
      Coinvariants.mk (N.ρ.bisetTprod (Quotient (rightRel U)))
        (single (Quotient.mk'' 1) 1 ⊗ₜ (v : N)) :=
  (rfl)

/-- The equivalence `Rep.bisetTensorEquivKerInvariants` is natural in the representation of `G`:
it carries the map `a ⊗ n ↦ a ⊗ f n` induced by a morphism `f` to the restriction of `f` to the
`ker π`-invariants. -/
theorem coe_bisetTensorEquivKerInvariants_bisetTensor_apply {N' : Rep.{w} k G} (f : N ⟶ N')
    (z : (N.ρ.bisetTprod (Quotient (rightRel U))).Coinvariants) :
    (N'.bisetTensorEquivKerInvariants hπ hk hU h (f.hom.bisetTensor L (Quotient (rightRel U)) z) :
        N') = f.hom (N.bisetTensorEquivKerInvariants hπ hk hU h z : N) := by
  -- It is enough to compare the two maps on the vectors `[U] ⊗ v` with `v` invariant, and `f`
  -- sends `[U] ⊗ v` to `[U] ⊗ f v`.
  obtain ⟨v, rfl⟩ : ∃ v, (N.bisetTensorEquivKerInvariants hπ hk hU h).symm v = z :=
    ⟨_, Representation.Equiv.symm_apply_apply _ z⟩
  obtain ⟨w, hw⟩ : ∃ w : kerInvariants π hπ (res P.subtype N'), (w : N') = f.hom (v : N) :=
    ⟨((kerInvariantsFunctor k π hπ).map ((resFunctor P.subtype).map f)).hom v,
      coe_kerInvariantsFunctor_map_hom_apply π hπ _ v⟩
  have hv : f.hom.bisetTensor L (Quotient (rightRel U))
      ((N.bisetTensorEquivKerInvariants hπ hk hU h).symm v) =
        (N'.bisetTensorEquivKerInvariants hπ hk hU h).symm w := by
    rw [bisetTensorEquivKerInvariants_symm_apply, bisetTensorEquivKerInvariants_symm_apply, hw,
      IntertwiningMap.bisetTensor_mk_tmul]
  rw [hv, Representation.Equiv.apply_symm_apply, Representation.Equiv.apply_symm_apply, hw]

end Rep

namespace TauCeti

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (P : Subgroup G) {L : Type v'}
  [Group L] (π : P →* L) (hπ : Function.Surjective π)

section

variable {U : Subgroup G} [MulAction L (Quotient (rightRel U))]
  [SMulCommClass L Gᵐᵒᵖ (Quotient (rightRel U))] [Finite π.ker]

/-- **Harish-Chandra restriction is tensoring with the permutation bimodule `k[U \ G]`.** Let
`π : P →* L` be a surjective homomorphism from a subgroup `P` of `G`, with finite kernel of order
a unit in `k`, and let `L` act on the left of the right cosets `U \ G`, commuting with `G`, in
such a way that `π p` moves the base coset `U` to `U p`, where `U` lies in the kernel of `π`. Then
the functor `k[U \ G] ⊗_{k[G]} -` is naturally isomorphic to Harish-Chandra restriction
`N ↦ N^{ker π}`. -/
def bisetTensorFunctorIsoHarishChandraRes (hk : IsUnit (Nat.card π.ker : k))
    (hU : U ≤ π.ker.map P.subtype)
    (h : ∀ p : P, π p • (Quotient.mk'' 1 : Quotient (rightRel U)) = Quotient.mk'' (p : G)) :
    bisetTensorFunctor.{max w u v} k L (L := G) (Quotient (rightRel U)) ≅
      Rep.harishChandraRes.{w} k P π hπ :=
  NatIso.ofComponents (fun N ↦ Rep.mkIso (N.bisetTensorEquivKerInvariants hπ hk hU h)) fun f ↦ by
    ext z
    -- Evaluated at `z`, the two sides of the naturality square unfold to the two sides of the
    -- elementwise statement: composition in `Rep` is composition of intertwining maps
    -- (`Rep.hom_comp`), the components are `Rep.mkIso` of the equivalences, and the two functors
    -- act on `f` by `Rep.Hom.bisetTensorFunctor_map` and `Rep.coe_harishChandraRes_map_hom_apply`.
    exact Subtype.ext (Rep.coe_bisetTensorEquivKerInvariants_bisetTensor_apply hπ hk hU h f z)

variable {k P π} (hk : IsUnit (Nat.card π.ker : k)) (hU : U ≤ π.ker.map P.subtype)
  (h : ∀ p : P, π p • (Quotient.mk'' 1 : Quotient (rightRel U)) = Quotient.mk'' (p : G))

/-- The components of `TauCeti.bisetTensorFunctorIsoHarishChandraRes` are the equivalences
`Rep.bisetTensorEquivKerInvariants`. -/
@[simp]
theorem bisetTensorFunctorIsoHarishChandraRes_hom_app (N : Rep.{max w u v} k G) :
    (bisetTensorFunctorIsoHarishChandraRes.{w} k P π hπ hk hU h).hom.app N =
      (Rep.mkIso (N.bisetTensorEquivKerInvariants hπ hk hU h)).hom :=
  (rfl)

/-- The components of the inverse of `TauCeti.bisetTensorFunctorIsoHarishChandraRes` are the
inverses of the equivalences `Rep.bisetTensorEquivKerInvariants`. -/
@[simp]
theorem bisetTensorFunctorIsoHarishChandraRes_inv_app (N : Rep.{max w u v} k G) :
    (bisetTensorFunctorIsoHarishChandraRes.{w} k P π hπ hk hU h).inv.app N =
      (Rep.mkIso (N.bisetTensorEquivKerInvariants hπ hk hU h)).inv :=
  (rfl)

end

/-- For a normal subgroup `N` of a subgroup `P` of `G`, finite of order a unit in `k`,
Harish-Chandra restriction along the quotient map `P → P ⧸ N` is tensoring with the permutation
bimodule of `N \ G`, on which `P ⧸ N` acts on the left by `[p] • N g = N p g`. -/
abbrev bisetTensorFunctorIsoHarishChandraResMk (N : Subgroup P) [N.Normal]
    [Finite N] (hN : IsUnit (Nat.card N : k)) :
    bisetTensorFunctor.{max w u v} k (P ⧸ N) (Quotient (rightRel (N.map P.subtype))) ≅
      Rep.harishChandraRes.{w} k P (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) :=
  haveI : Finite (QuotientGroup.mk' N).ker := by rwa [QuotientGroup.ker_mk']
  bisetTensorFunctorIsoHarishChandraRes k P (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    (by rwa [QuotientGroup.ker_mk']) (Subgroup.map_mono (QuotientGroup.ker_mk' N).ge)
    fun p ↦ by simp

end TauCeti
