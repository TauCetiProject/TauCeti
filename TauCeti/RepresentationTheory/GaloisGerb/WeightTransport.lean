/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.RepresentationTheory.GaloisGerb.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Automatic transport of gerb weights

The hypothesis `hact` is the pointwise equation of `GroupExtension.InducesAction` for
`rho.diagonalizablePointsAction`. Conjugation and semilinearity transport the character
of a single vector.
When the characters separate weights, any spanning family of subspaces with the prescribed
band action therefore satisfies the weight transport law. No transport axiom, directness
or finite-dimensionality is required.
-/

public section

namespace GroupExtension.GerbModule

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    (rho : Representation ℤ (K ≃ₐ[F] K) X)
    (hact : ∀ e d, S.conjAct e d = rho.diagonalizablePointsAction (S.rightHom e) d)
    {M : GerbModule S}

include hact

/-- Translating a band eigenvector by an element over `σ` transports its weight by `σ`.
This identity holds even when distinct weights give the same band character. -/
theorem inl_smul_smul_of_weight {x : X} {v : M}
    (hv : ∀ d, S.inl d • v = (d (.ofAdd x) : K) • v)
    (e : E) (d : Multiplicative X →* Kˣ) :
    S.inl d • e • v = (d (.ofAdd (rho (S.rightHom e) x)) : K) • e • v := by
  let := MulSemiringAction.compHom K S.rightHom
  obtain ⟨b, rfl⟩ := (S.conjAct e).surjective d
  have heval : (S.conjAct e b (.ofAdd (rho (S.rightHom e) x)) : K) =
      S.rightHom e (b (.ofAdd x) : K) := by
    rw [hact e b, Representation.coe_diagonalizablePointsAction_apply, toAdd_ofAdd,
      Representation.inv_self_apply]
  rw [heval, S.inl_conjAct_comm, mul_smul, inv_smul_smul, mul_smul]
  rw [hv b, smul_distrib_smul, MulAction.compHom_smul_def S.rightHom, AlgEquiv.smul_def]

/-- For a separating band, the weight transport axiom follows from the band law on a
spanning family. For an internal grading use its pieces and the spanning property. -/
theorem smul_mem_of_separates (W : X → Submodule K M) (hspan : ⨆ x, W x = ⊤)
    (hW : ∀ x d, ∀ v ∈ W x, S.inl d • v = (d (.ofAdd x) : K) • v)
    (hsep : Function.Injective (fun x : X ↦ fun d : Multiplicative X →* Kˣ ↦
      (d (.ofAdd x) : K))) (e : E) {x : X} {v : M} (hv : v ∈ W x) :
    e • v ∈ W (rho (S.rightHom e) x) := by
  let := MulSemiringAction.compHom K S.rightHom
  let := DistribMulAction.compHom M S.inl
  let : SMulCommClass (Multiplicative X →* Kˣ) K M := ⟨fun d a w ↦ by
    simp only [MulAction.compHom_smul_def S.inl, smul_distrib_smul,
      MulAction.compHom_smul_def S.rightHom, S.rightHom_inl, one_smul]⟩
  have h := TauCeti.iInf_eigenspace_eq_of_iSup_eq_top
    (fun d : Multiplicative X →* Kˣ ↦ DistribSMul.toLinearMap K M d) (W := W)
    (g := fun y d ↦ (d (.ofAdd y) : K))
    (fun y w hw ↦ (Submodule.mem_iInf _).mpr fun d ↦
      Module.End.mem_eigenspace_iff.mpr (hW y d w hw)) hspan hsep (rho (S.rightHom e) x)
  rw [← h, Submodule.mem_iInf]
  exact fun d ↦ Module.End.mem_eigenspace_iff.mpr
    (inl_smul_smul_of_weight (S := S) (M := M) rho hact (fun b ↦ hW x b v hv) e d)

end GroupExtension.GerbModule
