/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.BaseChange
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.BaseChange
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Crossed.Restriction
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Lie.BaseChange.Basic

/-!
# Change of coefficients for Weil–Deligne parameters with values in an L-group

Let `K` be a nonarchimedean local field, and let the Weil group `W_K` act through a finite group `Q`
on an affine group `G = Spec H` over a field `E` of characteristic zero, for example the dual group
of a reductive group over `K`. Let `E → E'` be a homomorphism of fields. Then `W_K` acts on the base
change `G_{E'}`, and a Weil–Deligne parameter `(c, N)` for the L-group of `G`
(`TauCeti.LocalCrossedWeilDeligneParameter`) has a **scalar extension** `(c', N')`, a parameter for
the L-group of `G_{E'}`: the cocycle `c'` is the composite of `c` with `G(E) → G_{E'}(E')`, and `N'`
is the image of `N` in the Lie algebra of `G_{E'}`. For an isomorphism `γ : E → E'`, such as an
isomorphism from an algebraic closure of `ℚ_ℓ` to `ℂ`, take the algebra structure given by `γ`. Then
`(c', N')` is the transport of `(c, N)` along `γ`.

This is a special case of a comparison for the values in an arbitrary `E'`-algebra `Λ`: the
parameters for `G` with values in `Λ` are the parameters for `G_{E'}` with values in `Λ`.

**Purity is invariant under scalar extension.** The definition of purity involves the affine group
`G ⋊ Q`. The proof does not compare the base change of `G ⋊ Q` with `G_{E'} ⋊ Q`. It restricts the
parameter to a power of a Frobenius lift that acts trivially on `G`
(`TauCeti.LocalCrossedWeilDeligneParameter.isPure_iff_isPure_restrict_zpowersHom`), which gives a
parameter with values in `G`, and restriction commutes with scalar extension.

## Main definitions

* `TauCeti.LocalCrossedWeilDeligneParameter.baseChangeEquiv`: the parameters for `G` and for
  `G_{E'}` with values in an `E'`-algebra.
* `TauCeti.LocalCrossedWeilDeligneParameter.baseChange E' D`: the scalar extension of `D` to `E'`.
* `TauCeti.LocalCrossedWeilDeligneParameter.baseChangeAdjointCompIso`: the scalar extension of the
  adjoint composite is the adjoint composite of the scalar extension.

## Main results

* `TauCeti.LocalCrossedWeilDeligneParameter.baseChange_smul`: scalar extension commutes with gauge.
* `TauCeti.LocalCrossedWeilDeligneParameter.baseChange_injective`: a parameter is determined by its
  scalar extension.
* `TauCeti.LocalCrossedWeilDeligneParameter.baseChange_congrAction`: scalar extension commutes with
  change of the group `Q`.
* `TauCeti.LocalCrossedWeilDeligneParameter.restrict_baseChange`: scalar extension commutes with
  restriction to a group that acts trivially on `G`.
* `TauCeti.LocalCrossedWeilDeligneParameter.isPure_baseChange_iff` and
  `TauCeti.LocalCrossedWeilDeligneParameter.isPure_adjointComp_baseChange_iff`: scalar extension
  preserves and reflects purity of a parameter and of its adjoint composite.

## References

* A. Borel, *Automorphic L-functions*, in *Automorphic forms, representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §§2 and 8.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.6.
-/

public section

noncomputable section

open CategoryTheory WithConv
open _root_.ValuativeRel
open scoped TensorProduct

namespace TauCeti.LocalCrossedWeilDeligneParameter

open ClassFieldTheory Derivation GaloisRep _root_.TauCeti.CommHopfAlgCat

universe u

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {E : Type u} [Field E] [CharZero E]
  {H : _root_.CommHopfAlgCat.{u} E} [Module.Finite E (Bialgebra.CotangentSpace E H)]
  {E' : Type u} [Field E'] [CharZero E'] [Algebra E E']

section Equiv

variable {Q : Type*} [Group Q] [Finite Q] [TopologicalSpace Q] {ρ : Q →* Aut H}
  {η : WeilGroup K →ₜ* Q}

section Points

variable {Λ : Type u} [CommRing Λ] [Algebra E Λ] [Algebra E' Λ] [IsScalarTower E E' Λ]

omit [Finite Q] in
/-- The eigenvalue equations for a pair `(c, N)` over `H` and for its image over the base change
are equivalent. -/
private theorem forall_semidirectAdjoint_baseChangeCocycleEquiv_iff
    (c : CrossedCocycle ((pointsAction ρ Λ).comp η.toMonoidHom))
    (N : Λ ⊗[E] Module.Dual E (Bialgebra.CotangentSpace E H)) :
    (∀ w, semidirectAdjoint (baseChangeAction E' ρ) Λ
        ((baseChangeCocycleEquiv E' Λ ρ η.toMonoidHom c).toSemidirectHom w)
        (cotangentDualTowerEquiv E E' H Λ N) =
      (weilUnramifiedHom K (residueCardUnit K E' Λ) w : Λ) • cotangentDualTowerEquiv E E' H Λ N) ↔
      ∀ w, semidirectAdjoint ρ Λ (c.toSemidirectHom w) N =
        (weilUnramifiedHom K (residueCardUnit K E Λ) w : Λ) • N := by
  refine forall_congr' fun w ↦ ?_
  have hχ : residueCardUnit K E' Λ = residueCardUnit K E Λ := Units.ext (by simp)
  rw [toSemidirectHom_baseChangeCocycleEquiv,
    semidirectAdjoint_baseChangeAction_cotangentDualTowerEquiv, hχ, ← _root_.map_smul,
    EmbeddingLike.apply_eq_iff_eq]

variable (E' ρ η Λ) in
/-- **Parameters over the base change.** For an `E'`-algebra `Λ`, the parameters for `Spec H` with
values in `Λ` are the parameters for the base change of `Spec H` to `E'` with values in `Λ`: the
groups of `Λ`-points and the Lie algebras with coefficients in `Λ` are the same. -/
def baseChangeEquiv : LocalCrossedWeilDeligneParameter K ρ η Λ ≃
    LocalCrossedWeilDeligneParameter K (baseChangeAction E' ρ) η Λ :=
  (equivCocycleMonodromy ρ η Λ).trans <|
    (((baseChangeCocycleEquiv E' Λ ρ (η : WeilGroup K →* Q)).prodCongr
      (cotangentDualTowerEquiv E E' H Λ).toLinearEquiv.toEquiv).subtypeEquiv fun p ↦ by
        rw [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
        refine and_congr (exists_congr fun _ ↦ forall₂_congr fun σ _ ↦ ?_)
          (forall_semidirectAdjoint_baseChangeCocycleEquiv_iff p.1 p.2).symm
        rw [baseChangeCocycleEquiv_apply]
        exact (MulEquiv.map_eq_one_iff _).symm).trans
      (equivCocycleMonodromy (baseChangeAction E' ρ) η Λ).symm

variable (E') (D : LocalCrossedWeilDeligneParameter K ρ η Λ)

/-- The cocycle of the image is the base change of the cocycle. -/
@[simp]
theorem cocycle_baseChangeEquiv : (baseChangeEquiv E' ρ η Λ D).cocycle =
    baseChangeCocycleEquiv E' Λ ρ η.toMonoidHom D.cocycle := by
  rw [baseChangeEquiv, Equiv.trans_apply, Equiv.trans_apply, cocycle_equivCocycleMonodromy_symm,
    Equiv.subtypeEquiv_apply]
  simp

-- Not `@[simp]`: `simp` proves the values of the cocycle from `cocycle_baseChangeEquiv`.
/-- The value at `w` of the cocycle of the image is the `Λ`-point of the base change given by the
value of the cocycle. -/
theorem cocycle_baseChangeEquiv_apply (w : WeilGroup K) :
    (baseChangeEquiv E' ρ η Λ D).cocycle w = AlgHom.baseChangePointsMulEquiv (D.cocycle w) := by
  rw [cocycle_baseChangeEquiv, baseChangeCocycleEquiv_apply]

/-- The monodromy of the image is the image of the monodromy in `Λ ⊗ 𝔤_{E'}`. -/
@[simp]
theorem monodromy_baseChangeEquiv :
    (baseChangeEquiv E' ρ η Λ D).monodromy = cotangentDualTowerEquiv E E' H Λ D.monodromy := by
  rw [baseChangeEquiv, Equiv.trans_apply, Equiv.trans_apply, monodromy_equivCocycleMonodromy_symm,
    Equiv.subtypeEquiv_apply]
  simp

/-- The cocycle of the inverse image is the restriction of the cocycle along `H → E' ⊗ H`. -/
@[simp]
theorem cocycle_baseChangeEquiv_symm
    (D : LocalCrossedWeilDeligneParameter K (baseChangeAction E' ρ) η Λ) :
    ((baseChangeEquiv E' ρ η Λ).symm D).cocycle =
      (baseChangeCocycleEquiv E' Λ ρ η.toMonoidHom).symm D.cocycle := by
  rw [Equiv.eq_symm_apply, ← cocycle_baseChangeEquiv, Equiv.apply_symm_apply]

/-- The monodromy of the inverse image is the monodromy, as an element of `Λ ⊗ 𝔤`. -/
@[simp]
theorem monodromy_baseChangeEquiv_symm
    (D : LocalCrossedWeilDeligneParameter K (baseChangeAction E' ρ) η Λ) :
    ((baseChangeEquiv E' ρ η Λ).symm D).monodromy =
      (cotangentDualTowerEquiv E E' H Λ).symm D.monodromy := by
  rw [LieEquiv.eq_symm_apply, ← monodromy_baseChangeEquiv, Equiv.apply_symm_apply]

/-- The comparison is natural in the coefficient algebra `Λ`. -/
@[simp]
theorem mapAlgHom_baseChangeEquiv {Λ' : Type u} [CommRing Λ'] [Algebra E Λ'] [Algebra E' Λ']
    [IsScalarTower E E' Λ'] (f : Λ →ₐ[E'] Λ') :
    (baseChangeEquiv E' ρ η Λ D).mapAlgHom f =
      baseChangeEquiv E' ρ η Λ' (D.mapAlgHom (f.restrictScalars E)) := by
  refine CrossedWeilDeligneParameter.ext (CrossedCocycle.ext fun w ↦ ?_) ?_
  · rw [cocycle_mapAlgHom, CrossedCocycle.map_apply, cocycle_baseChangeEquiv_apply,
      cocycle_baseChangeEquiv_apply, cocycle_mapAlgHom, CrossedCocycle.map_apply]
    exact AlgHom.mapValue_baseChangePointsMulEquiv f _
  · rw [monodromy_mapAlgHom, monodromy_baseChangeEquiv, monodromy_baseChangeEquiv,
      monodromy_mapAlgHom]
    exact rTensor_cotangentDualTowerEquiv f _

omit [Finite Q] in
/-- The gauge action over the base change. It is the instance
`TauCeti.LocalCrossedWeilDeligneParameter.instMulAction`, which instance search does not find for a
group of points that is written with the coordinate ring `E' ⊗[E] H`. -/
instance instMulActionBaseChange [DiscreteTopology Q] :
    MulAction (WithConv (E' ⊗[E] H →ₐ[E'] Λ))
      (LocalCrossedWeilDeligneParameter K (baseChangeAction E' ρ) η Λ) :=
  instMulAction (H := CommHopfAlgCat.baseChange (K := E') H)

section Gauge

variable [DiscreteTopology Q]

omit [Finite Q] [CharZero E] [Algebra E Λ] [IsScalarTower E E' Λ] in
/-- The case of `TauCeti.LocalCrossedWeilDeligneParameter.cocycle_smul` for a base change. -/
@[simp↓]
theorem cocycle_smul_baseChange (g : WithConv (E' ⊗[E] H →ₐ[E'] Λ))
    (D : LocalCrossedWeilDeligneParameter K (baseChangeAction E' ρ) η Λ) :
    (g • D).cocycle = g • D.cocycle :=
  cocycle_smul (H := CommHopfAlgCat.baseChange (K := E') H) g D

omit [Finite Q] [CharZero E] [Algebra E Λ] [IsScalarTower E E' Λ] in
/-- The case of `TauCeti.LocalCrossedWeilDeligneParameter.monodromy_smul` for a base change. -/
@[simp↓]
theorem monodromy_smul_baseChange (g : WithConv (E' ⊗[E] H →ₐ[E'] Λ))
    (D : LocalCrossedWeilDeligneParameter K (baseChangeAction E' ρ) η Λ) :
    letI := adjointComodule (R := E') (H := E' ⊗[E] H)
    (g • D).monodromy = Comodule.endOfPoint
      (Module.Dual E' (Bialgebra.CotangentSpace E' (E' ⊗[E] H))) g.ofConv D.monodromy :=
  monodromy_smul (H := CommHopfAlgCat.baseChange (K := E') H) g D

/-- The comparison commutes with gauge. -/
@[simp]
theorem baseChangeEquiv_smul (g : WithConv (H →ₐ[E] Λ)) :
    baseChangeEquiv E' ρ η Λ (g • D) =
      AlgHom.baseChangePointsMulEquiv (K := E') g • baseChangeEquiv E' ρ η Λ D := by
  refine CrossedWeilDeligneParameter.ext ?_ ?_
  · rw [cocycle_baseChangeEquiv, cocycle_smul, baseChangeCocycleEquiv_smul,
      cocycle_smul_baseChange, cocycle_baseChangeEquiv]
  · rw [monodromy_baseChangeEquiv, monodromy_smul, monodromy_smul_baseChange,
      monodromy_baseChangeEquiv, AlgHom.baseChangePointsMulEquiv_apply_ofConv,
      endOfPoint_liftEquiv_cotangentDualTowerEquiv]

end Gauge

end Points

variable (E') in
/-- The **scalar extension** of a parameter for the L-group of `Spec H` along a homomorphism of
fields `E → E'`: the parameter for the L-group of the base change of `Spec H` to `E'` given by the
images of the cocycle and of the monodromy. For an isomorphism `E → E'` it is the transport. -/
def baseChange (D : LocalCrossedWeilDeligneParameter K ρ η E) :
    LocalCrossedWeilDeligneParameter K (baseChangeAction E' ρ) η E' :=
  baseChangeEquiv E' ρ η E' (D.mapAlgHom (Algebra.ofId E E'))

variable (E') (D : LocalCrossedWeilDeligneParameter K ρ η E)

/-- The cocycle of the scalar extension is the base change of the image of the cocycle in
`G(E')`. -/
@[simp]
theorem cocycle_baseChange : (D.baseChange E').cocycle =
    baseChangeCocycleEquiv E' E' ρ η.toMonoidHom
      (D.cocycle.map (AlgHom.mapValue (Algebra.ofId E E'))
        fun w ↦ mapValue_pointsAction ρ (Algebra.ofId E E') (η w)) := by
  rw [baseChange, cocycle_baseChangeEquiv, cocycle_mapAlgHom]

-- Not `@[simp]`: the left side is not in `simp` normal form, because `simp` rewrites the carrier of
-- the base change of `H` to `E' ⊗[E] H`.
/-- The values of the cocycle of the scalar extension are the images of the values of the
cocycle. -/
theorem cocycle_baseChange_apply (w : WeilGroup K) :
    (D.baseChange E').cocycle w = AlgHom.pointsBaseChange E' (D.cocycle w) := by
  rw [baseChange, cocycle_baseChangeEquiv_apply, cocycle_mapAlgHom, CrossedCocycle.map_apply,
    AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- The monodromy of the scalar extension is the image of the monodromy in the Lie algebra of the
base change. -/
@[simp]
theorem monodromy_baseChange :
    (D.baseChange E').monodromy = cotangentDualTowerEquiv E E' H E'
      ((Algebra.ofId E E').toLinearMap.rTensor _ D.monodromy) := by
  rw [baseChange, monodromy_baseChangeEquiv, monodromy_mapAlgHom]

/-- A parameter is determined by its scalar extension. -/
theorem baseChange_injective : Function.Injective
    (baseChange E' : LocalCrossedWeilDeligneParameter K ρ η E → _) := fun D D' h ↦ by
  refine CrossedWeilDeligneParameter.ext (CrossedCocycle.ext fun w ↦ ?_) ?_
  · apply AlgHom.pointsBaseChange_injective (K := E')
    rw [← cocycle_baseChange_apply, h, cocycle_baseChange_apply]
  · apply Module.Flat.rTensor_preserves_injective_linearMap (Algebra.ofId E E').toLinearMap
      (algebraMap E E').injective
    apply EquivLike.injective (cotangentDualTowerEquiv E E' H E')
    rw [← monodromy_baseChange, h, monodromy_baseChange]

/-- **Scalar extension commutes with gauge.** -/
@[simp]
theorem baseChange_smul [DiscreteTopology Q] (g : WithConv (H →ₐ[E] E)) :
    (g • D).baseChange E' = AlgHom.pointsBaseChange E' g • D.baseChange E' := by
  rw [baseChange, mapAlgHom_smul, baseChangeEquiv_smul, AlgHom.pointsBaseChange_def,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, baseChange]

/-- Scalar extension commutes with change of the acting group. -/
@[simp]
theorem baseChange_congrAction {Q' : Type*} [Group Q'] [Finite Q'] [TopologicalSpace Q']
    {ρ' : Q' →* Aut H} {η' : WeilGroup K →ₜ* Q'} (h : ∀ w, ρ' (η' w) = ρ (η w)) :
    (congrAction h D).baseChange E' = congrAction
      (fun w ↦ baseChangeAction_congr E' (h w)) (D.baseChange E') := by
  refine CrossedWeilDeligneParameter.ext (CrossedCocycle.ext fun w ↦ ?_) ?_
  · rw [cocycle_congrAction_apply, cocycle_baseChange_apply, cocycle_baseChange_apply,
      cocycle_congrAction_apply]
  · rw [monodromy_congrAction, monodromy_baseChange, monodromy_baseChange, monodromy_congrAction]

/-- Scalar extension preserves parameters with monodromy zero. -/
@[simp]
theorem baseChange_ofCocycle (c : CrossedCocycle ((pointsAction ρ E).comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup (inertiaSubgroup K), ∀ σ ∈ U, c (inertiaToWeil K σ) = 1) :
    (ofCocycle c hc).baseChange E' =
      ofCocycle (baseChangeCocycleEquiv E' E' ρ η.toMonoidHom
        (c.map (AlgHom.mapValue (Algebra.ofId E E'))
          fun w ↦ mapValue_pointsAction ρ (Algebra.ofId E E') (η w)))
        (hc.imp fun _ hU σ hσ ↦ by
          rw [baseChangeCocycleEquiv_apply, CrossedCocycle.map_apply, hU σ hσ, map_one, map_one]) :=
  CrossedWeilDeligneParameter.ext (by rw [cocycle_baseChange, cocycle_ofCocycle, cocycle_ofCocycle])
    (by rw [monodromy_baseChange, monodromy_ofCocycle, monodromy_ofCocycle, map_zero, map_zero])

/-- Restriction to a group that acts trivially on `Spec H` commutes with scalar extension. -/
@[simp]
theorem restrict_baseChange {W' : Type*} [Group W'] [TopologicalSpace W']
    {deg' : W' →* Multiplicative ℤ} {ι : W' →* WeilGroup K} {hι : Continuous ι} {f : ℕ}
    {hf : ∀ w, (weilDegree K (ι w)).toAdd = f * (deg' w).toAdd}
    (hρ : ∀ w, baseChangeAction E' ρ (η (ι w)) = 1) :
    (D.baseChange E').restrict ι hι f hf hρ =
      (D.restrict ι hι f hf fun w ↦ orderOf_eq_one_iff.mp <| by
        rw [← orderOf_baseChangeAction (algebraMap E E').injective, hρ,
          orderOf_one]).baseChange E' := by
  refine GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · rw [restrict_φ_apply, cocycle_baseChange_apply, GroupWeilDeligneParameter.baseChange_φ,
      MonoidHom.comp_apply, restrict_φ_apply]
  · rw [restrict_N, monodromy_baseChange, tangentScalarExtensionEquiv_cotangentDualTowerEquiv,
      GroupWeilDeligneParameter.baseChange_N, restrict_N, mapValue_tangentScalarExtensionEquiv]

end Equiv

section Pure

variable {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q} {D : LocalCrossedWeilDeligneParameter K ρ η E}

/-- **Purity is invariant under scalar extension**, in particular under transport along an
isomorphism of coefficient fields: a parameter for the L-group of `Spec H` is pure exactly when its
scalar extension to `E'` is. The group `Spec H` need not be linearly reductive. -/
@[simp]
theorem isPure_baseChange_iff : (D.baseChange E').IsPure ↔ D.IsPure := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  have hn : Nat.card Q ≠ 0 := Nat.card_pos.ne'
  have h : ρ (η (Φ ^ Nat.card Q)) = 1 := by rw [map_pow, pow_card_eq_one', map_one]
  rw [isPure_iff_isPure_restrict_zpowersHom hΦ hn h, isPure_iff_isPure_restrict_zpowersHom hΦ hn
    (baseChangeAction_eq_one E' h), restrict_baseChange,
    GroupWeilDeligneParameter.isPure_baseChange_iff]

variable (E E' H) in
/-- The identification of `E' ⊗ (E ⊗ 𝔤)` with `E' ⊗ 𝔤_{E'}`. -/
private def adjointBaseChangeEquiv :
    E' ⊗[E] (E ⊗[E] Module.Dual E (Bialgebra.CotangentSpace E H)) ≃ₗ[E']
      E' ⊗[E'] Module.Dual E' (Bialgebra.CotangentSpace E' (E' ⊗[E] H)) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange E E E' E'
    (Module.Dual E (Bialgebra.CotangentSpace E H))).trans
      (cotangentDualTowerEquiv E E' H E').toLinearEquiv

omit [CharZero E] [CharZero E'] in
private theorem adjointBaseChangeEquiv_tmul (a : E')
    (z : E ⊗[E] Module.Dual E (Bialgebra.CotangentSpace E H)) :
    adjointBaseChangeEquiv E H E' (a ⊗ₜ z) =
      a • cotangentDualTowerEquiv E E' H E' ((Algebra.ofId E E').toLinearMap.rTensor _ z) := by
  rw [adjointBaseChangeEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor,
    IsScalarTower.toAlgHom_eq_ofId, LieEquiv.coe_toLinearEquiv, _root_.map_smul]

omit [DiscreteTopology Q] in
/-- The adjoint action of the scalar extension of `D` on the image of a vector of `E ⊗ 𝔤`. -/
private theorem semidirectAdjoint_toSemidirectHom_baseChange (w : WeilGroup K)
    (z : E ⊗[E] Module.Dual E (Bialgebra.CotangentSpace E H)) :
    semidirectAdjoint (baseChangeAction E' ρ) E' ((D.baseChange E').cocycle.toSemidirectHom w)
        (cotangentDualTowerEquiv E E' H E' ((Algebra.ofId E E').toLinearMap.rTensor _ z)) =
      cotangentDualTowerEquiv E E' H E' ((Algebra.ofId E E').toLinearMap.rTensor _
        (semidirectAdjoint ρ E (D.cocycle.toSemidirectHom w) z)) := by
  rw [cocycle_baseChange, toSemidirectHom_baseChangeCocycleEquiv,
    semidirectAdjoint_baseChangeAction_cotangentDualTowerEquiv, AlgHom.rTensor_semidirectAdjoint]
  exact congrArg (fun x ↦ cotangentDualTowerEquiv E E' H E' (semidirectAdjoint ρ E' x _))
    (SemidirectProduct.ext (by rw [CrossedCocycle.left_toSemidirectHom,
      CrossedCocycle.left_toSemidirectHom, CrossedCocycle.map_apply]) (by simp))

variable (E' D) in
/-- **The adjoint composite commutes with scalar extension**: the identification of
`E' ⊗ (E ⊗ 𝔤)` with `E' ⊗ 𝔤_{E'}` is an isomorphism from the scalar extension of the adjoint
composite of `D` to the adjoint composite of the scalar extension of `D`. -/
def baseChangeAdjointCompIso :
    WeilDeligneParameter.Iso (D.adjointComp.baseChange E') (D.baseChange E').adjointComp where
  toLinearEquiv := adjointBaseChangeEquiv E H E'
  isIntertwining' w := TensorProduct.AlgebraTensorModule.ext fun a z ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, WeilDeligneParameter.baseChange_r,
      Representation.baseChange_apply, LinearMap.baseChange_tmul, adjointBaseChangeEquiv_tmul,
      _root_.map_smul]
    rw [adjointComp_r_apply, adjointComp_r_apply, semidirectAdjoint_toSemidirectHom_baseChange]
  comp_N := TensorProduct.AlgebraTensorModule.ext fun a z ↦ by
    have h : (Algebra.ofId E E').toLinearMap.rTensor _ ⁅D.monodromy, z⁆ =
        ⁅(Algebra.ofId E E').toLinearMap.rTensor _ D.monodromy,
          (Algebra.ofId E E').toLinearMap.rTensor _ z⁆ := by
      simp only [← LieAlgebra.ExtendScalars.map_lieHomId_eq_rTensor, LieHom.map_lie]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, WeilDeligneParameter.baseChange_N,
      LinearMap.baseChange_tmul, adjointBaseChangeEquiv_tmul, _root_.map_smul]
    rw [adjointComp_N_apply, adjointComp_N_apply, monodromy_baseChange, h, LieEquiv.map_lie]

variable (E' D) in
/-- The comparison sends `a ⊗ z` to `a` times the image of `z` in `E' ⊗ 𝔤_{E'}`. -/
@[simp]
theorem baseChangeAdjointCompIso_tmul (a : E')
    (z : E ⊗[E] Module.Dual E (Bialgebra.CotangentSpace E H)) :
    D.baseChangeAdjointCompIso E' (a ⊗ₜ z) =
      a • cotangentDualTowerEquiv E E' H E' ((Algebra.ofId E E').toLinearMap.rTensor _ z) :=
  adjointBaseChangeEquiv_tmul a z

variable (E' D) in
/-- The inverse of the comparison sends `a ⊗ (b ⊗ x)`, for a tangent vector `b ⊗ x` of the base
change, to `(b * a) ⊗ (1 ⊗ x)`. -/
@[simp]
theorem baseChangeAdjointCompIso_symm_tmul (a b : E')
    (x : Module.Dual E (Bialgebra.CotangentSpace E H)) :
    (D.baseChangeAdjointCompIso E').symm (a ⊗ₜ cotangentDualBaseChangeEquiv E E' H (b ⊗ₜ x)) =
      (b * a) ⊗ₜ (1 ⊗ₜ x) := by
  refine EquivLike.injective (D.baseChangeAdjointCompIso E') ?_
  rw [WeilDeligneParameter.Iso.apply_symm_apply, baseChangeAdjointCompIso_tmul, ← _root_.map_smul,
    ← LieEquiv.symm_apply_eq, cotangentDualTowerEquiv_symm_tmul]
  simp [TensorProduct.smul_tmul']

/-- **Purity of the adjoint composite is invariant under scalar extension.** This is the condition
that is relevant for a group with a central torus. -/
@[simp]
theorem isPure_adjointComp_baseChange_iff {n : ℤ} :
    (D.baseChange E').adjointComp.IsPure n ↔ D.adjointComp.IsPure n := by
  rw [← (D.baseChangeAdjointCompIso E').isPure_iff, WeilDeligneParameter.isPure_baseChange_iff]

end Pure

end TauCeti.LocalCrossedWeilDeligneParameter
