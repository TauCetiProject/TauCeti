/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Biset
public import TauCeti.RepresentationTheory.HarishChandra.PermutationBimodule
public import TauCeti.RepresentationTheory.HarishChandra.RestrictionBimodule
public import TauCeti.RepresentationTheory.OfMulAction.Biset.Comp

/-!
# Restriction after induction is tensoring with the bimodule of double cosets

Let `P` and `Q` be subgroups of a group `G` with surjective homomorphisms `πP : P →* L` and
`πQ : Q →* M` of kernels `U` and `V`, for instance two parabolic subgroups `P = L ⋉ U` and
`Q = M ⋉ V` of a finite reductive group. Harish-Chandra induction from `M` to `G` is tensoring with
the permutation bimodule `k[G ⧸ V]`, and Harish-Chandra restriction from `G` to `L` is tensoring
with `k[U \ G]` when `U` is finite of order invertible in `k`. So the composite is tensoring with
the permutation bimodule of the composite biset `(U \ G) ×_G (G ⧸ V)`, which is the set
`U \ G / V` of double cosets with `L` acting on the left and `M` on the right:

`*R^G_{L⊂P} (R^G_{M⊂Q} N) ≃ k[U \ G / V] ⊗_{k[M]} N`,

where `[U g V] ⊗ n` corresponds to `e_U ⟦g⁻¹ ⊗ n⟧` for the averaging projection `e_U` onto the
`U`-invariants. The isomorphism is natural in `N`, the group `G` may be infinite, and nothing is
assumed on the kernel `V`.

This is the first step in the proof of the Mackey formula for Harish-Chandra induction and
restriction: a decomposition of the `(L, M)`-biset `U \ G / V`, such as its partition into the
double cosets `P x Q` and the description of each piece as a balanced product
(`Subgroup.leviPieceEquiv`), gives a decomposition of the composite functor.

## Main definitions

* `TauCeti.bisetTensorFunctorIsoHarishChandraIndRes`: the natural isomorphism between
  `k[(U \ G) ×_G (G ⧸ V)] ⊗_{k[M]} -` and Harish-Chandra induction from `M` followed by
  Harish-Chandra restriction to `L`.
* `TauCeti.doubleCosetTensorFunctorIsoHarishChandraIndRes`: the same with `k[U \ G / V]`, for the
  quotient maps of `P` and `Q` by normal subgroups `U` and `V`.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations* (2015),
  Theorem 9.6 and Lemmas 9.9–9.11.
* S. Bouc, *Biset functors for finite groups*, Lecture Notes in Math. **1990**, Springer, 2010,
  Chapter 2.
-/

public noncomputable section

open CategoryTheory MonoidAlgebra MulOpposite QuotientGroup Representation
open scoped TensorProduct

universe w u v v' v''

namespace TauCeti

variable (k : Type u) [CommRing k] {G : Type v} [Group G] {L : Type v'} [Group L]
  {M : Type v''} [Group M]
  (P : Subgroup G) (πP : P →* L) (hπP : Function.Surjective πP)
  (Q : Subgroup G) (πQ : Q →* M) (hπQ : Function.Surjective πQ)

section

variable {U V : Subgroup G}
  [MulAction L (Quotient (rightRel U))] [SMulCommClass L Gᵐᵒᵖ (Quotient (rightRel U))]
  [MulAction Mᵐᵒᵖ (G ⧸ V)] [SMulCommClass G Mᵐᵒᵖ (G ⧸ V)]

/-- **Harish-Chandra restriction after Harish-Chandra induction is tensoring with the permutation
bimodule of the composite biset `(U \ G) ×_G (G ⧸ V)`.** Here `πP : P →* L` and `πQ : Q →* M` are
surjective homomorphisms from subgroups of `G`, the kernel of `πP` is finite of order a unit in
`k`, and `U` and `V` are subgroups of `G` lying in the kernels of `πP` and `πQ`. The group `L` acts
on the left of `U \ G`, commuting with `G`, in such a way that `πP p` moves the base coset `U` to
`U p`, and `M` acts on the right of `G ⧸ V`, commuting with `G`, in such a way that `πQ q` moves the
base coset `V` to `q V`; so `U` and `V` are equal to the two kernels. These are the hypotheses of
`TauCeti.bisetTensorFunctorIsoHarishChandraRes` and
`TauCeti.bisetTensorFunctorIsoHarishChandraInd`. The composite biset is `U \ G / V`
(`DoubleCoset.bisetProductEquiv`). -/
def bisetTensorFunctorIsoHarishChandraIndRes [Finite πP.ker]
    (hk : IsUnit (Nat.card πP.ker : k)) (hU : U ≤ πP.ker.map P.subtype)
    (hL : ∀ p : P, πP p • (Quotient.mk'' 1 : Quotient (rightRel U)) = Quotient.mk'' (p : G))
    (hV : V ≤ πQ.ker.map Q.subtype)
    (hM : ∀ q : Q, op (πQ q) • ((1 : G) : G ⧸ V) = ((q : G) : G ⧸ V)) :
    bisetTensorFunctor.{max w u v} k L (L := M)
        (BisetProduct G (Quotient (rightRel U)) (G ⧸ V)) ≅
      Rep.harishChandraInd.{w} k Q πQ ⋙ Rep.harishChandraRes.{w} k P πP hπP :=
  (bisetTensorFunctorCompIso k L (Quotient (rightRel U)) (G ⧸ V)).symm ≪≫
    Functor.isoWhiskerRight (bisetTensorFunctorIsoHarishChandraInd.{w} k Q πQ hπQ hV hM) _ ≪≫
    Functor.isoWhiskerLeft _ (bisetTensorFunctorIsoHarishChandraRes.{w} k P πP hπP hk hU hL)

variable {k P πP Q πQ}

/-- Under `TauCeti.bisetTensorFunctorIsoHarishChandraIndRes`, the vector `[(U g, g' V)] ⊗ n`
corresponds to the average over `ker πP` of the vector `⟦(g * g')⁻¹ ⊗ n⟧` of the induced
representation. -/
@[simp↓]
theorem bisetTensorFunctorIsoHarishChandraIndRes_hom_app_hom_apply_mk
    [Fintype πP.ker] [Invertible (Fintype.card πP.ker : k)] (hk : IsUnit (Nat.card πP.ker : k))
    (hU : U ≤ πP.ker.map P.subtype)
    (hL : ∀ p : P, πP p • (Quotient.mk'' 1 : Quotient (rightRel U)) = Quotient.mk'' (p : G))
    (hV : V ≤ πQ.ker.map Q.subtype)
    (hM : ∀ q : Q, op (πQ q) • ((1 : G) : G ⧸ V) = ((q : G) : G ⧸ V))
    (N : Rep.{max w u v} k M) (g g' : G) (r : k) (n : N) :
    ((bisetTensorFunctorIsoHarishChandraIndRes.{w}
        k P πP hπP Q πQ hπQ hk hU hL hV hM).hom.app N).hom
        (Coinvariants.mk _ (single (BisetProduct.mk G (Quotient.mk'' g) (g' : G ⧸ V)) r ⊗ₜ n)) =
      (Rep.kerAverage πP hπP (Rep.res P.subtype (Rep.ind Q.subtype (Rep.res πQ N)))).hom
        (IndV.mk Q.subtype (N.ρ.comp πQ) (g * g')⁻¹ (r • n)) := by
  -- The three factors of the isomorphism send `[(U g, g' V)] ⊗ n` to `[U g] ⊗ ([g' V] ⊗ n)`, then
  -- to `[U g] ⊗ ⟦g'⁻¹ ⊗ n⟧`, and then to the average of `g • ⟦g'⁻¹ ⊗ n⟧`.
  -- In each of `h₁`, `h₂` and `h₃` the component is `Rep.mkIso` of an equivalence, typed between
  -- values of functors such as `(bisetTensorFunctor k L _).obj N`. Mathlib evaluates `Rep.mkIso`
  -- between objects of the form `Rep.of _`, so `rw` does not find the pattern. The evaluation lemma
  -- is applied with `refine`, which unfolds the values of the functors as in
  -- `Rep.bisetTensorFunctor_obj`, `Rep.harishChandraInd_obj` and `Rep.harishChandraRes_obj`.
  have h₁ : ((bisetTensorFunctorCompIso (H := G) k L (Quotient (rightRel U)) (G ⧸ V)).inv.app N).hom
      (Coinvariants.mk _ (single (BisetProduct.mk G (Quotient.mk'' g) (g' : G ⧸ V)) r ⊗ₜ n)) =
      Coinvariants.mk ((N.ρ.bisetTensor G (G ⧸ V)).bisetTprod (Quotient (rightRel U)))
        (single (Quotient.mk'' g) r ⊗ₜ
          Coinvariants.mk (N.ρ.bisetTprod (G ⧸ V)) (single (g' : G ⧸ V) 1 ⊗ₜ n)) := by
    rw [Rep.bisetTensorFunctorCompIso_inv_app]
    refine (Rep.mkIso_inv_hom_apply _ _).trans ?_
    rw [bisetTensorCompEquiv_symm_mk]
  have h₂ : ((bisetTensorFunctorIsoHarishChandraInd.{w} k Q πQ hπQ hV hM).hom.app N).hom
      (Coinvariants.mk (N.ρ.bisetTprod (G ⧸ V)) (single (g' : G ⧸ V) 1 ⊗ₜ n)) =
        IndV.mk Q.subtype (N.ρ.comp πQ) g'⁻¹ n := by
    rw [bisetTensorFunctorIsoHarishChandraInd_hom_app]
    refine (Rep.mkIso_hom_hom_apply _ _).trans ?_
    rw [IntertwiningMap.toLinearMap_apply, Representation.Equiv.coe_toIntertwiningMap,
      bisetTensorEquivInd_mk_single_tmul, one_smul]
  have h₃ (x : Rep.ind Q.subtype (Rep.res πQ N)) :
      ((bisetTensorFunctorIsoHarishChandraRes.{w} k P πP hπP hk hU hL).hom.app
        (Rep.ind Q.subtype (Rep.res πQ N))).hom
          (Coinvariants.mk ((Rep.ind Q.subtype (Rep.res πQ N)).ρ.bisetTprod (Quotient (rightRel U)))
            (single (Quotient.mk'' g) r ⊗ₜ x)) =
      (Rep.kerAverage πP hπP (Rep.res P.subtype (Rep.ind Q.subtype (Rep.res πQ N)))).hom
        ((Rep.ind Q.subtype (Rep.res πQ N)).ρ g (r • x)) := by
    rw [bisetTensorFunctorIsoHarishChandraRes_hom_app]
    refine (Rep.mkIso_hom_hom_apply _ _).trans ?_
    rw [IntertwiningMap.toLinearMap_apply, Representation.Equiv.coe_toIntertwiningMap,
      Rep.bisetTensorEquivKerInvariants_mk_single_tmul]
  have h₄ : (Rep.ind Q.subtype (Rep.res πQ N)).ρ g (r • IndV.mk Q.subtype (N.ρ.comp πQ) g'⁻¹ n) =
      IndV.mk Q.subtype (N.ρ.comp πQ) (g * g')⁻¹ (r • n) := by
    rw [← map_smul, mul_inv_rev, ind_mk]
  rw [← h₄, ← h₂]
  refine Eq.trans ?_ (h₃ _)
  -- By definition the isomorphism is the composite of its three factors, and the functor
  -- `k[U \ G] ⊗_{k[G]} -` acts on the second one by `a ⊗ y ↦ a ⊗ f y`.
  exact congrArg ((bisetTensorFunctorIsoHarishChandraRes.{w} k P πP hπP hk hU hL).hom.app
    (Rep.ind Q.subtype (Rep.res πQ N))).hom ((congrArg ((bisetTensorFunctor k L _).map
      ((bisetTensorFunctorIsoHarishChandraInd.{w} k Q πQ hπQ hV hM).hom.app N)).hom h₁).trans
        (IntertwiningMap.bisetTensor_mk_tmul _ _ _))

end

/-- **Harish-Chandra restriction after Harish-Chandra induction is tensoring with the permutation
bimodule of double cosets.** Let `U` be a normal subgroup of a subgroup `P` of `G`, finite of order
a unit in `k`, and `V` a normal subgroup of a subgroup `Q` of `G`. Harish-Chandra induction
along `Q → Q ⧸ V` followed by Harish-Chandra restriction along `P → P ⧸ U` is tensoring with
`k[U \ G / V]`, on which `P ⧸ U` acts on the left and `Q ⧸ V` on the right by
`[p] · U g V · [q] = U p g q V`. -/
def doubleCosetTensorFunctorIsoHarishChandraIndRes (U : Subgroup P) [U.Normal] (V : Subgroup Q)
    [V.Normal] [Finite U] (hU : IsUnit (Nat.card U : k)) :
    bisetTensorFunctor.{max w u v} k (P ⧸ U) (L := Q ⧸ V)
        (DoubleCoset.Quotient (U.map P.subtype : Set G) (V.map Q.subtype)) ≅
      Rep.harishChandraInd.{w} k Q (QuotientGroup.mk' V) ⋙
        Rep.harishChandraRes.{w} k P (QuotientGroup.mk' U) (QuotientGroup.mk'_surjective U) :=
  haveI : Finite (QuotientGroup.mk' U).ker := by rwa [QuotientGroup.ker_mk']
  (bisetTensorFunctorCongr k (P ⧸ U)
    (DoubleCoset.bisetProductEquiv (U.map P.subtype) (V.map Q.subtype))
    DoubleCoset.bisetProductEquiv_smul DoubleCoset.bisetProductEquiv_op_smul).symm ≪≫
  bisetTensorFunctorIsoHarishChandraIndRes k P (QuotientGroup.mk' U)
    (QuotientGroup.mk'_surjective U) Q (QuotientGroup.mk' V) (QuotientGroup.mk'_surjective V)
    (by rwa [QuotientGroup.ker_mk'])
    (Subgroup.map_mono (QuotientGroup.ker_mk' U).ge) (fun p ↦ by simp)
    (Subgroup.map_mono (QuotientGroup.ker_mk' V).ge) (fun q ↦ by simp)

variable {k P Q}

/-- Under `TauCeti.doubleCosetTensorFunctorIsoHarishChandraIndRes`, the vector `[U g V] ⊗ n`
corresponds to the average over `U` of the vector `⟦g⁻¹ ⊗ n⟧` of the induced representation. -/
@[simp↓]
theorem _root_.Subgroup.doubleCosetTensorFunctorIsoHarishChandraIndRes_hom_app_hom_apply_mk
    (U : Subgroup P) [U.Normal] (V : Subgroup Q) [V.Normal]
    [Finite U] [Fintype (QuotientGroup.mk' U).ker]
    [Invertible (Fintype.card (QuotientGroup.mk' U).ker : k)]
    (hU : IsUnit (Nat.card U : k)) (N : Rep.{max w u v} k (Q ⧸ V))
    (g : G) (r : k) (n : N) :
    ((doubleCosetTensorFunctorIsoHarishChandraIndRes.{w} k P Q U V hU).hom.app N).hom
        (Coinvariants.mk _
          (single (DoubleCoset.mk (U.map P.subtype) (V.map Q.subtype) g) r ⊗ₜ n)) =
      (Rep.kerAverage (QuotientGroup.mk' U) (QuotientGroup.mk'_surjective U)
        (Rep.res P.subtype (Rep.ind Q.subtype (Rep.res (QuotientGroup.mk' V) N)))).hom
          (IndV.mk Q.subtype (N.ρ.comp (QuotientGroup.mk' V)) g⁻¹ (r • n)) := by
  have h₁ : ((bisetTensorFunctorCongr k (P ⧸ U)
      (DoubleCoset.bisetProductEquiv (U.map P.subtype) (V.map Q.subtype))
      DoubleCoset.bisetProductEquiv_smul DoubleCoset.bisetProductEquiv_op_smul).inv.app N).hom
        (Coinvariants.mk _
          (single (DoubleCoset.mk (U.map P.subtype) (V.map Q.subtype) g) r ⊗ₜ n)) =
      Coinvariants.mk _ (single (BisetProduct.mk G
        (Quotient.mk'' 1 : Quotient (rightRel (U.map P.subtype))) (g : G ⧸ V.map Q.subtype)) r ⊗ₜ
          n) := by
    rw [Rep.bisetTensorFunctorCongr_inv_app]
    -- As in the previous proof, `rw` does not find the pattern of this lemma, since the component
    -- is typed between values of `bisetTensorFunctor` and not between objects `Rep.of _`.
    refine (Rep.mkIso_inv_hom_apply _ _).trans ?_
    rw [bisetTensorCongr_symm_mk_single_tmul, DoubleCoset.bisetProductEquiv_symm_mk]
  have h₂ := bisetTensorFunctorIsoHarishChandraIndRes_hom_app_hom_apply_mk
    (QuotientGroup.mk'_surjective U) (QuotientGroup.mk'_surjective V)
    (by rwa [QuotientGroup.ker_mk'])
    (Subgroup.map_mono (QuotientGroup.ker_mk' U).ge) (fun p ↦ by simp)
    (Subgroup.map_mono (QuotientGroup.ker_mk' V).ge) (fun q ↦ by simp) N 1 g r n
  rw [one_mul] at h₂
  rw [← h₂, ← h₁]
  -- By definition the isomorphism is the composite of the inverse of
  -- `TauCeti.bisetTensorFunctorCongr` with `TauCeti.bisetTensorFunctorIsoHarishChandraIndRes`.
  rfl

end TauCeti
