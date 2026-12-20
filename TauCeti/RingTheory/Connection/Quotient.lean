/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotient connections on horizontal submodules

Let `c : ModuleConnection d M` be a connection over `d : Derivation R A Ω`, and let
`N : Submodule A M` be a submodule whose image under `c` is annihilated by `N.mkQ.rTensor Ω`
(equivalently, `N` is horizontal in the sense that `c N ⊆ ker (N.mkQ.rTensor Ω)`, which holds
whenever `c N ⊆ range (N.subtype.rTensor Ω)`).

Then `(N.mkQ.rTensor Ω) ∘ c` descends via `Submodule.liftQ` to a connection
`c.quotient N hN : ModuleConnection d (M ⧸ N)` such that `N.mkQ` is horizontal, contraction and
covariant derivatives commute with `N.mkQ`, and flatness passes to the quotient ([Kat70, §5]).

## Main definitions

* `TauCeti.ModuleConnection.quotient`: the induced connection on `M ⧸ N`.

## Main results

* `TauCeti.ModuleConnection.quotient_mk`:
  `c.quotient N hN (Submodule.Quotient.mk m) = N.mkQ.rTensor Ω (c m)`.
* `TauCeti.ModuleConnection.isHorizontal_mkQ`: `N.mkQ` is horizontal from `c` to `c.quotient N hN`.
* `TauCeti.ModuleConnection.contract_quotient_mk`,
  `TauCeti.ModuleConnection.evalDerivation_quotient_mk`: contraction and covariant derivative
  commute with `Submodule.Quotient.mk`.
* `TauCeti.ModuleConnection.IsFlat.quotient`: the quotient of a flat connection is flat.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §5.
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section QuotientDef

variable {R A Ω M : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommGroup M] [Module A M]

/-- The **quotient connection** `c.quotient N hN` on `M ⧸ N` for a submodule `N : Submodule A M`
such that `N.mkQ.rTensor Ω (c n) = 0` for all `n ∈ N`. -/
noncomputable def quotient {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) : ModuleConnection d (M ⧸ N) where
  toAddMonoidHom :=
    QuotientAddGroup.lift N.toAddSubgroup
      ((N.mkQ.rTensor Ω).toAddMonoidHom.comp c.toAddMonoidHom)
      fun n hn ↦ by simpa using hN n hn
  leibniz' a q := by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N q
    rw [← map_smul]
    change QuotientAddGroup.lift N.toAddSubgroup _ _ (QuotientAddGroup.mk (a • m)) =
      a • QuotientAddGroup.lift N.toAddSubgroup _ _ (QuotientAddGroup.mk m) + N.mkQ m ⊗ₜ[A] d a
    rw [QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk]
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, toAddMonoidHom_apply,
      c.leibniz, map_add, map_smul, LinearMap.rTensor_tmul]

/-- Action of `c.quotient N hN` on a quotient class `Submodule.Quotient.mk m`. -/
@[simp]
theorem quotient_mk {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) (m : M) :
    c.quotient N hN (Submodule.Quotient.mk m) = N.mkQ.rTensor Ω (c m) :=
  QuotientAddGroup.lift_mk (N := N.toAddSubgroup) (fun n hn ↦ by simpa using hN n hn) m

/-- The quotient map `N.mkQ : M →ₗ[A] M ⧸ N` is horizontal from `c` to `c.quotient N hN`. -/
theorem isHorizontal_mkQ {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) :
    c.IsHorizontal (c.quotient N hN) N.mkQ := by
  rw [isHorizontal_iff]
  intro m
  exact c.quotient_mk N hN m

/-- Contraction of `c.quotient N hN` on `Submodule.Quotient.mk m`. -/
@[simp]
theorem contract_quotient_mk [Module R M] [IsScalarTower R A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) (φ : Ω →ₗ[A] A) (m : M) :
    (c.quotient N hN).contract φ (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (c.contract φ m) :=
  (c.isHorizontal_mkQ N hN).contract φ m

end QuotientDef

section QuotientEval

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Covariant derivative of `c.quotient N hN` on `Submodule.Quotient.mk m`. -/
@[simp]
theorem evalDerivation_quotient_mk (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (N : Submodule A M) (hN : ∀ n ∈ N, N.mkQ.rTensor Ω[A⁄R] (c n) = 0)
    (D : Derivation R A A) (m : M) :
    (c.quotient N hN).evalDerivation D (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (c.evalDerivation D m) :=
  (c.isHorizontal_mkQ N hN).evalDerivation D m

/-- The quotient of a flat connection is flat. -/
theorem IsFlat.quotient {c : ModuleConnection (KaehlerDifferential.D R A) M} (hc : c.IsFlat)
    (N : Submodule A M) (hN : ∀ n ∈ N, N.mkQ.rTensor Ω[A⁄R] (c n) = 0) :
    (c.quotient N hN).IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N q
  have hm := congrArg N.mkQ (LinearMap.congr_fun (hc.evalDerivation_lie D E) m)
  simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, Submodule.mkQ_apply,
    evalDerivation_quotient_mk] using hm

end QuotientEval

end TauCeti.ModuleConnection
