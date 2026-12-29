/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.TransferInstance
public import TauCeti.Algebra.Module.GradedModule.BaseChange
public import TauCeti.GroupTheory.GroupExtension.Pullback
public import TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor
public import TauCeti.RepresentationTheory.GaloisGerb.Basic

/-!
# Scalar extension of a gerb representation along the pullback group

Let a group `G` act on the commutative `K`-algebra `L` compatibly with a homomorphism
`q : G →* (K ≃ₐ[F] K)`. For a gerb representation `V` over `K`,
`GroupExtension.GerbRep.baseChangePullback` gives the pullback group its diagonal
action on `L ⊗[K] V`. The action is semilinear over `L` and transports the extended
weight spaces along `q`. The original band acts on each piece by the image of its character.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.10.
* `TauCeti.SemilinearTensor` and `TauCeti.InternalGrading.baseChange`.
-/

public section

open TauCeti TensorProduct

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S ρ)
    {G L : Type*} [Group G] [CommSemiring L] [Algebra K L] [MulSemiringAction G L]
    (q : G →* (K ≃ₐ[F] K)) (hq : ∀ g c, g • algebraMap K L c = algebraMap K L (q g c))

omit [DecidableEq X] in
include hq in
/-- The two projections of the pullback induce compatible scalar actions. -/
private theorem pullback_smulDistribClass (S : GroupExtension (Multiplicative X →* Kˣ)
    E (K ≃ₐ[F] K)) :
    letI := MulSemiringAction.compHom K (S.rightHom.comp (S.pullbackSnd q))
    letI := MulSemiringAction.compHom L (S.pullback q).rightHom
    SMulDistribClass (S.pullbackSubgroup q) K L := by
  let := MulSemiringAction.compHom K (S.rightHom.comp (S.pullbackSnd q))
  let := MulSemiringAction.compHom L (S.pullback q).rightHom
  constructor
  intro g c a
  rw [MulAction.compHom_smul_def (S.pullback q).rightHom,
    MulAction.compHom_smul_def (S.pullback q).rightHom]
  rw [MulAction.compHom_smul_def (S.rightHom.comp (S.pullbackSnd q)),
    S.rightHom_comp_pullbackSnd, MonoidHom.comp_apply, AlgEquiv.smul_def]
  rw [Algebra.smul_def, smul_mul', hq, Algebra.smul_def]

/-- Construct the action and compute it with the same local scalar actions on the factors. -/
private noncomputable def baseChangePullbackWithFormula :
    {act : DistribMulAction (S.pullbackSubgroup q) (L ⊗[K] V.toEquivariant) //
      letI := act
      ∀ (g : S.pullbackSubgroup q) (a : L) (v : V.toEquivariant),
        g • (a ⊗ₜ[K] v) = ((S.pullback q).rightHom g • a) ⊗ₜ[K] (S.pullbackSnd q g • v)} := by
  letI := MulSemiringAction.compHom K S.rightHom
  letI := MulSemiringAction.compHom K (S.rightHom.comp (S.pullbackSnd q))
  letI := MulSemiringAction.compHom L (S.pullback q).rightHom
  letI := pullback_smulDistribClass q hq S
  letI := DistribMulAction.compHom V.toEquivariant (S.pullbackSnd q)
  letI : SMulDistribClass (S.pullbackSubgroup q) K V.toEquivariant :=
    ⟨fun g c v ↦ by
      rw [MulAction.compHom_smul_def (S.pullbackSnd q), smul_distrib_smul,
        MulAction.compHom_smul_def S.rightHom]
      rw [MulAction.compHom_smul_def (S.rightHom.comp (S.pullbackSnd q)),
        MonoidHom.comp_apply, MulAction.compHom_smul_def (S.pullbackSnd q)]⟩
  let e := SemilinearTensor.equiv K L V.toEquivariant L
  refine ⟨e.symm.toAddEquiv.distribMulAction _, ?_⟩
  intro g a v
  -- The action transported by AddEquiv.distribMulAction evaluates as e (g • e.symm z).
  suffices e (g • e.symm (a ⊗ₜ[K] v)) = (g • a) ⊗ₜ[K] (g • v) from this
  simp only [e, SemilinearTensor.equiv_symm_tmul, SemilinearTensor.smul_tmul,
    SemilinearTensor.equiv_tmul]

/-- Pull back the extension along `q` and act diagonally on the scalar extension of `V`.
The action on `L` must restrict to the action of `q` on `K`. -/
@[instance_reducible] noncomputable def baseChangePullback :
    DistribMulAction (S.pullbackSubgroup q) (L ⊗[K] V.toEquivariant) :=
  (V.baseChangePullbackWithFormula q hq).val

/-- On a pure tensor the first projection acts on the scalar and the second on the vector. -/
@[simp] theorem baseChangePullback_smul_tmul (g : S.pullbackSubgroup q) (a : L)
    (v : V.toEquivariant) :
    letI := V.baseChangePullback q hq
    g • (a ⊗ₜ[K] v) = ((S.pullback q).rightHom g • a) ⊗ₜ[K] (S.pullbackSnd q g • v) :=
  (V.baseChangePullbackWithFormula q hq).property g a v

/-- The pullback action is semilinear over the new coefficient ring. -/
theorem baseChangePullback_smul_smul (g : S.pullbackSubgroup q) (a : L)
    (z : L ⊗[K] V.toEquivariant) :
    letI := V.baseChangePullback q hq
    g • (a • z) = ((S.pullback q).rightHom g • a) • (g • z) := by
  let := V.baseChangePullback q hq
  induction z with
  | tmul b v =>
    rw [smul_tmul', V.baseChangePullback_smul_tmul q hq, V.baseChangePullback_smul_tmul q hq]
    rw [smul_tmul', smul_eq_mul, smul_mul', smul_eq_mul]
  | add z w hz hw => simp only [smul_add, hz, hw]

/-- The pullback transports the scalar extension of weight `x` to the translated weight. -/
theorem baseChangePullback_smul_mem (g : S.pullbackSubgroup q) (x : X)
    {z : L ⊗[K] V.toEquivariant} (hz : z ∈ (V.grading.baseChange L).piece x) :
    letI := V.baseChangePullback q hq
    g • z ∈ (V.grading.baseChange L).piece (ρ (q ((S.pullback q).rightHom g)) x) := by
  let := V.baseChangePullback q hq
  rw [InternalGrading.baseChange_piece, Submodule.baseChange, LinearMap.mem_range] at hz
  obtain ⟨w, rfl⟩ := hz
  induction w with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, V.baseChangePullback_smul_tmul q hq,
      InternalGrading.baseChange_piece]
    apply Submodule.tmul_mem_baseChange_of_mem
    rw [← MonoidHom.comp_apply q (S.pullback q).rightHom,
      ← S.rightHom_comp_pullbackSnd, MonoidHom.comp_apply]
    exact V.smul_mem _ x _ v.property
  | add a b ha hb =>
    rw [map_add, smul_add]
    exact add_mem ha hb

/-- On weight `x`, the original band acts by its character extended to `L`. -/
theorem baseChangePullback_inl_smul (x : X) (d : Multiplicative X →* Kˣ)
    {z : L ⊗[K] V.toEquivariant} (hz : z ∈ (V.grading.baseChange L).piece x) :
    letI := V.baseChangePullback q hq
    (S.pullback q).inl d • z = algebraMap K L (d (.ofAdd x) : K) • z := by
  let := V.baseChangePullback q hq
  rw [InternalGrading.baseChange_piece, Submodule.baseChange, LinearMap.mem_range] at hz
  obtain ⟨w, rfl⟩ := hz
  induction w with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, V.baseChangePullback_smul_tmul q hq,
      rightHom_inl, one_smul, Submodule.subtype_apply]
    rw [← MonoidHom.comp_apply (S.pullbackSnd q), S.pullbackSnd_comp_inl,
      V.inl_smul x d _ v.property]
    rw [← TensorProduct.smul_tmul, smul_tmul', Algebra.smul_def, smul_eq_mul]
  | add a b ha hb => rw [map_add, smul_add, ha, hb, smul_add]

end GroupExtension.GerbRep
