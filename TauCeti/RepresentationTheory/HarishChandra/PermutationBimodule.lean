/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Quotient.RightAction
public import TauCeti.RepresentationTheory.HarishChandra.Basic
public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.OfMulAction.Biset.Tensor
import TauCeti.RepresentationTheory.Induction.Transitivity
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift

/-!
# Harish-Chandra induction as tensoring with a permutation bimodule

Let `P` be a subgroup of a group `G` and `π : P →* L` a surjective homomorphism with kernel `U`,
for instance a parabolic subgroup `P = L ⋉ U` of a finite reductive group with its projection onto
a Levi factor. The group `L` acts on the right of the coset space `G ⧸ U` through lifts along `π`,
`[g] · π p = [g * p]`, so that `G ⧸ U` is a `(G, L)`-biset and `k[G ⧸ U]` a
`(k[G], k[L])`-bimodule. Dudas and Michel define Harish-Chandra induction as tensoring with this
bimodule,

`R^G_{L⊂P}(M) = k[G ⧸ U] ⊗_{k[L]} M`,

while `Rep.harishChandraInd` is defined as `Ind_P^G (Inf_L^P M)`. This file identifies the two,
naturally in the representation `M` of `L` and for every commutative coefficient ring `k`, by

`[g] ⊗ m ↦ ⟦g⁻¹ ⊗ m⟧`,

where the inverse appears because Mathlib's induced representation `Representation.IndV` is the
quotient of `k[G] ⊗ M` by the diagonal action of `P`, `p • (g ⊗ m) = pg ⊗ ρ (π p) m`, on which `G`
acts by right translation by the inverse, `h • ⟦g ⊗ m⟧ = ⟦gh⁻¹ ⊗ m⟧`.

The right action of `L` on `G ⧸ U` is an instance argument, so that the statement applies to
whichever realisation of the action is at hand; it is pinned down by the hypothesis that `π p` moves
the base coset `[1]` to `[p]`. The canonical realisation is the right action of `P ⧸ N` on `G ⧸ N`
for a normal subgroup `N` of `P` (`Subgroup.instMulActionOpQuotientQuotientMapSubtype`), for which
the hypotheses hold by construction.

## Main definitions

* `Representation.bisetTensorEquivInd`: the equivalence of representations of `G` between
  `k[G ⧸ U] ⊗_{k[L]} V` and the induction from `P` of the inflation of `V`.
* `TauCeti.bisetTensorFunctorIsoHarishChandraInd`: the natural isomorphism between the functor
  `k[G ⧸ U] ⊗_{k[L]} -` and `Rep.harishChandraInd k P π`.
* `TauCeti.bisetTensorFunctorIsoHarishChandraIndMk`: the same for the quotient map `P → P ⧸ N` by
  a normal subgroup `N` of `P`, with no hypotheses.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations* (2015),
  Definition 9.2 and Remark 9.3.
* S. Bouc, *Biset functors for finite groups*, Lecture Notes in Math. **1990**, Springer, 2010,
  Chapter 1 (induction and inflation as tensoring with the bisets `G` and `L`, and their
  composite `G ⧸ U`).
-/

public noncomputable section

open CategoryTheory MonoidAlgebra MulOpposite
open scoped TensorProduct

universe w u v v'

namespace Representation

variable {k G L V : Type*} [CommRing k] [Group G] [Group L] [AddCommGroup V] [Module k V]
  {P : Subgroup G} {π : P →* L} {U : Subgroup G} (ρ : Representation k L V)

/-- The linear map `V → Ind_P^G (Inf V)`, `v ↦ ⟦1 ⊗ v⟧`, is fixed by `U` for the action of `G` on
linear maps into the induced representation, because `U` lies in the kernel of `π`. -/
private theorem le_stabilizer_linHom_indV_mk_one (hU : U ≤ π.ker.map P.subtype) :
    U ≤ (linHom (trivial k G V) (ind P.subtype (ρ.comp π))).stabilizer
      (IndV.mk P.subtype (ρ.comp π) 1) := fun u hu ↦ by
  obtain ⟨p, hp, rfl⟩ := hU hu
  rw [mem_stabilizer]
  ext v
  simpa [MonoidHom.mem_ker.mp hp] using ind_apply_map_mk_one (φ := P.subtype) (ρ.comp π) p v

variable [MulAction Lᵐᵒᵖ (G ⧸ U)] [SMulCommClass G Lᵐᵒᵖ (G ⧸ U)]

/-- The map `k[G ⧸ U] ⊗_{k[L]} V → Ind_P^G (Inf V)`, `[g] ⊗ v ↦ ⟦g⁻¹ ⊗ v⟧`: on `k[G ⧸ U]` it is
the equivariant extension `Representation.cosetLift` of `v ↦ ⟦1 ⊗ v⟧`. -/
private def bisetTensorToInd (hπ : Function.Surjective π) (hU : U ≤ π.ker.map P.subtype)
    (h : ∀ p : P, op (π p) • ((1 : G) : G ⧸ U) = ((p : G) : G ⧸ U)) :
    (ρ.bisetTprod (G ⧸ U)).Coinvariants →ₗ[k] IndV P.subtype (ρ.comp π) :=
  Coinvariants.lift _
    (TensorProduct.lift ((linHom (trivial k G V) (ind P.subtype (ρ.comp π))).cosetLift U _
      (le_stabilizer_linHom_indV_mk_one ρ hU)).toLinearMap) fun l ↦ by
    obtain ⟨p, rfl⟩ := hπ l
    ext x v
    induction x using QuotientGroup.induction_on with
    | H g =>
      have hsmul : (op (π p))⁻¹ • (g : G ⧸ U) = ((g * (p : G)⁻¹ : G) : G ⧸ U) := by
        rw [← MulOpposite.op_inv, ← map_inv,
          TauCeti.smul_mk_eq_mk_mul_of_smul_mk_one (h p⁻¹), InvMemClass.coe_inv]
      have key := TauCeti.indV_mk_apply_inv P.subtype (ρ.comp π) p⁻¹ ((p : G) * g⁻¹) v
      rw [inv_inv, map_inv, Subgroup.subtype_apply, inv_mul_cancel_left] at key
      simpa [ofMulAction_single, hsmul] using key

private theorem bisetTensorToInd_mk_single_tmul (hπ : Function.Surjective π)
    (hU : U ≤ π.ker.map P.subtype)
    (h : ∀ p : P, op (π p) • ((1 : G) : G ⧸ U) = ((p : G) : G ⧸ U)) (g : G) (r : k) (v : V) :
    bisetTensorToInd ρ hπ hU h (Coinvariants.mk _ (single (g : G ⧸ U) r ⊗ₜ v)) =
      IndV.mk P.subtype (ρ.comp π) g⁻¹ (r • v) := by
  simp [bisetTensorToInd]

/-- The map `Ind_P^G (Inf V) → k[G ⧸ U] ⊗_{k[L]} V`, `⟦g ⊗ v⟧ ↦ [g⁻¹] ⊗ v`, given by the universal
property of induction. -/
private def indToBisetTensor (h : ∀ p : P, op (π p) • ((1 : G) : G ⧸ U) = ((p : G) : G ⧸ U)) :
    IndV P.subtype (ρ.comp π) →ₗ[k] (ρ.bisetTprod (G ⧸ U)).Coinvariants :=
  IndV.lift P.subtype (τ := ρ.bisetTensor G (G ⧸ U))
    (Coinvariants.mk _ ∘ₗ TensorProduct.mk k k[G ⧸ U] V (single ((1 : G) : G ⧸ U) (1 : k)))
    fun p ↦ by
    ext v
    simp [ofMulAction_single, MulAction.Quotient.smul_mk, ← h p]

private theorem indToBisetTensor_mk
    (h : ∀ p : P, op (π p) • ((1 : G) : G ⧸ U) = ((p : G) : G ⧸ U)) (g : G) (v : V) :
    indToBisetTensor ρ h (Coinvariants.mk
        (tprod ((leftRegular k G).comp P.subtype) (ρ.comp π)) (single g (1 : k) ⊗ₜ v)) =
      Coinvariants.mk _ (single ((g⁻¹ : G) : G ⧸ U) (1 : k) ⊗ₜ v) := by
  refine (IndV.lift_mk P.subtype _ _ g v).trans ?_
  simp [ofMulAction_single, MulAction.Quotient.smul_mk]

/-- **Tensoring with the permutation bimodule of `G ⧸ U` is induction of the inflation.** Let
`π : P →* L` be a surjective homomorphism from a subgroup `P` of `G`, and let `L` act on the right
of `G ⧸ U`, commuting with `G`, in such a way that `π p` moves the base coset `[1]` to `[p]`,
where `U` lies in the kernel of `π` (it is then equal to it). For a representation `ρ` of `L` on
`V`, the representation of `G` on `k[G ⧸ U] ⊗_{k[L]} V` is equivalent to the induction from `P` to
`G` of the inflation of `ρ` along `π`, by `[g] ⊗ v ↦ ⟦g⁻¹ ⊗ v⟧`. -/
def bisetTensorEquivInd (hπ : Function.Surjective π) (hU : U ≤ π.ker.map P.subtype)
    (h : ∀ p : P, op (π p) • ((1 : G) : G ⧸ U) = ((p : G) : G ⧸ U)) :
    (ρ.bisetTensor G (G ⧸ U)).Equiv (ind P.subtype (ρ.comp π)) :=
  -- The inverse is given by the universal property of induction, which supplies its equivariance.
  (Equiv.mk
    (LinearEquiv.ofLinearMap (indToBisetTensor ρ h) (bisetTensorToInd ρ hπ hU h)
      (by
        ext x v
        induction x using QuotientGroup.induction_on with
        | H g => simp [indToBisetTensor_mk, bisetTensorToInd_mk_single_tmul])
      (IndV.hom_ext _ _ fun g ↦ LinearMap.ext fun v ↦ by
        simp [indToBisetTensor_mk, bisetTensorToInd_mk_single_tmul]))
    (IndV.lift_comp_ind P.subtype _ _)).symm

variable {ρ} (hπ : Function.Surjective π) (hU : U ≤ π.ker.map P.subtype)
  (h : ∀ p : P, op (π p) • ((1 : G) : G ⧸ U) = ((p : G) : G ⧸ U))

@[simp]
theorem bisetTensorEquivInd_mk_single_tmul (g : G) (r : k) (v : V) :
    ρ.bisetTensorEquivInd hπ hU h (Coinvariants.mk _ (single (g : G ⧸ U) r ⊗ₜ v)) =
      IndV.mk P.subtype (ρ.comp π) g⁻¹ (r • v) :=
  bisetTensorToInd_mk_single_tmul ρ hπ hU h g r v

-- Pre-order simplification evaluates the map before `simp` unfolds `Representation.IndV.mk`.
@[simp↓]
theorem bisetTensorEquivInd_symm_mk (g : G) (v : V) :
    (ρ.bisetTensorEquivInd hπ hU h).symm (IndV.mk P.subtype (ρ.comp π) g v) =
      Coinvariants.mk _ (single ((g⁻¹ : G) : G ⧸ U) (1 : k) ⊗ₜ v) :=
  indToBisetTensor_mk ρ h g v

/-- The equivalence `Representation.bisetTensorEquivInd` is natural in the representation of `L`:
it carries the map `a ⊗ v ↦ a ⊗ f v` induced by an intertwining map `f` to the induction of the
inflation of `f`. -/
theorem bisetTensorEquivInd_bisetTensor_apply {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k L W} (f : IntertwiningMap ρ σ) (z : (ρ.bisetTprod (G ⧸ U)).Coinvariants) :
    σ.bisetTensorEquivInd hπ hU h (f.bisetTensor G (G ⧸ U) z) =
      (f.res π).ind P.subtype (ρ.bisetTensorEquivInd hπ hU h z) := by
  suffices H : (σ.bisetTensorEquivInd hπ hU h).toLinearMap ∘ₗ
      (f.bisetTensor G (G ⧸ U)).toLinearMap = ((f.res π).ind P.subtype).toLinearMap ∘ₗ
        (ρ.bisetTensorEquivInd hπ hU h).toLinearMap from LinearMap.congr_fun H z
  ext x v
  induction x using QuotientGroup.induction_on with
  | H g => simpa using (IntertwiningMap.ind_mk P.subtype (f.res π) g⁻¹ v).symm

end Representation

namespace TauCeti

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (P : Subgroup G) {L : Type v'}
  [Group L] (π : P →* L)

section

variable {U : Subgroup G} [MulAction Lᵐᵒᵖ (G ⧸ U)] [SMulCommClass G Lᵐᵒᵖ (G ⧸ U)]

/-- **Harish-Chandra induction is tensoring with the permutation bimodule `k[G ⧸ U]`.** Let
`π : P →* L` be a surjective homomorphism from a subgroup `P` of `G`, and let `L` act on the right
of `G ⧸ U`, commuting with `G`, in such a way that `π p` moves the base coset `[1]` to `[p]`,
where `U` lies in the kernel of `π`. Then the functor `k[G ⧸ U] ⊗_{k[L]} -` is naturally isomorphic
to Harish-Chandra induction `M ↦ Ind_P^G (Inf_L^P M)`. -/
def bisetTensorFunctorIsoHarishChandraInd (hπ : Function.Surjective π)
    (hU : U ≤ π.ker.map P.subtype)
    (h : ∀ p : P, op (π p) • ((1 : G) : G ⧸ U) = ((p : G) : G ⧸ U)) :
    bisetTensorFunctor.{max w u v} k G (G ⧸ U) ≅ Rep.harishChandraInd.{w} k P π :=
  NatIso.ofComponents (fun M ↦ Rep.mkIso (M.ρ.bisetTensorEquivInd hπ hU h)) fun f ↦ by
    ext z
    have key := Representation.bisetTensorEquivInd_bisetTensor_apply hπ hU h f.hom z
    have hres : (Rep.resMap π f).hom = f.hom.res π := Representation.IntertwiningMap.ext (by simp)
    rw [← hres, ← Rep.indMap_hom] at key
    -- The two sides of the naturality square, evaluated at `z`, unfold to the two sides of `key`:
    -- composition in `Rep` is composition of intertwining maps (`Rep.hom_comp`), the components
    -- are `Rep.mkIso` of the equivalences (`Rep.mkIso_hom_hom_apply`), and the two functors act
    -- on `f` by `bisetTensorFunctor_map` and `Rep.harishChandraInd_map`.
    exact key

variable {k P π} (hπ : Function.Surjective π) (hU : U ≤ π.ker.map P.subtype)
  (h : ∀ p : P, op (π p) • ((1 : G) : G ⧸ U) = ((p : G) : G ⧸ U))

@[simp]
theorem bisetTensorFunctorIsoHarishChandraInd_hom_app (M : Rep.{max w u v} k L) :
    (bisetTensorFunctorIsoHarishChandraInd.{w} k P π hπ hU h).hom.app M =
      (Rep.mkIso (M.ρ.bisetTensorEquivInd hπ hU h)).hom :=
  (rfl)

@[simp]
theorem bisetTensorFunctorIsoHarishChandraInd_inv_app (M : Rep.{max w u v} k L) :
    (bisetTensorFunctorIsoHarishChandraInd.{w} k P π hπ hU h).inv.app M =
      (Rep.mkIso (M.ρ.bisetTensorEquivInd hπ hU h)).inv :=
  (rfl)

end

/-- For a normal subgroup `N` of a subgroup `P` of `G`, Harish-Chandra induction along the
quotient map `P → P ⧸ N` is tensoring with the permutation bimodule of `G ⧸ N`, on which
`P ⧸ N` acts on the right by `[g] · [p] = [g * p]`. -/
abbrev bisetTensorFunctorIsoHarishChandraIndMk (N : Subgroup P) [N.Normal] :
    bisetTensorFunctor.{max w u v} k G (G ⧸ N.map P.subtype) ≅
      Rep.harishChandraInd.{w} k P (QuotientGroup.mk' N) :=
  bisetTensorFunctorIsoHarishChandraInd k P (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    (Subgroup.map_mono (QuotientGroup.ker_mk' N).ge) fun p ↦ by simp

end TauCeti
