/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RingTheory.Connection.DeRham

/-!
# The graded Higgs field of a Griffiths-transversal connection

Let `c : ModuleConnection d M` be a connection on an `A`-module `M`, and let
`F : ℤ → Submodule A M` be a descending filtration satisfying Griffiths transversality
(`c.IsGriffithsTransversal F`): `c m ∈ range ((F (i - 1)).subtype.rTensor Ω)` for all `m ∈ F i`.

Although `c` itself is only `R`-linear, the Leibniz correction `m ⊗ₜ d a` for `m ∈ F i` lies in
`range ((F i).subtype.rTensor Ω)`. Passing to the quotient by `range ((F i).subtype.rTensor Ω)`
therefore kills the Leibniz term and also kills `F (i + 1)` (by Griffiths transversality at
`i + 1`), inducing an **`A`-linear** graded Higgs component `c.grHiggs hc i` from
`F i ⧸ F (i + 1)` to `(M ⊗[A] Ω) ⧸ range ((F i).subtype.rTensor Ω)`, sending `[m]` to `[c m]`
(`TauCeti.ModuleConnection.grHiggs`).

This yields Katz's horizontality criterion (Katz, Corollary 1.4.1.9): the `i`-th step `F i` is
horizontal (`∀ m ∈ F i, c m ∈ range ((F i).subtype.rTensor Ω)`) iff `c.grHiggs hc i = 0`
(`TauCeti.ModuleConnection.grHiggs_eq_zero_iff`).

## Main definitions

* `TauCeti.ModuleConnection.grHiggs`: the `A`-linear graded Higgs map induced by a
  Griffiths-transversal connection.

## Main results

* `TauCeti.ModuleConnection.grHiggs_mk`: `c.grHiggs hc i [m] = [c m]`.
* `TauCeti.ModuleConnection.grHiggs_eq_zero_iff`: `F i` is horizontal if and only if
  `c.grHiggs hc i = 0`.
* `TauCeti.ModuleConnection.grHiggs_eq_zero_of_horizontal`: a horizontal filtration has vanishing
  graded Higgs field in every degree.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Proposition 1.4.1.7 and Corollary 1.4.1.9.
-/

public section

open scoped TensorProduct

namespace TauCeti.ModuleConnection

variable {R A Ω M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommGroup M] [Module A M] {d : Derivation R A Ω}

/-- The intermediate `A`-linear map `F i →ₗ[A] (M ⊗[A] Ω) ⧸ range ((F i).subtype.rTensor Ω)`
sending `m` to `[c m]`. The Leibniz term `m ⊗ₜ d a` lies in `range ((F i).subtype.rTensor Ω)`
and vanishes in the quotient. -/
private def grHiggsAux (c : ModuleConnection d M) (F : ℤ → Submodule A M) (i : ℤ) :
    F i →ₗ[A] (M ⊗[A] Ω) ⧸ LinearMap.range ((F i).subtype.rTensor Ω) where
  toFun m := Submodule.Quotient.mk (c m.val)
  map_add' m n := by simp only [Submodule.coe_add, map_add, Submodule.Quotient.mk_add]
  map_smul' a m := by
    simp only [SetLike.val_smul, leibniz, Submodule.Quotient.mk_add, RingHom.id_apply,
      Submodule.Quotient.mk_smul]
    have hmem : m.val ⊗ₜ[A] d a ∈ LinearMap.range ((F i).subtype.rTensor Ω) :=
      ⟨m ⊗ₜ[A] d a, rfl⟩
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, add_zero]

/-- **The graded Higgs component** `gr^i_F ∇` of a Griffiths-transversal connection `c`, as an
`A`-linear map `F i ⧸ F (i + 1) →ₗ[A] (M ⊗[A] Ω) ⧸ range ((F i).subtype.rTensor Ω)`. -/
def grHiggs (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hc : c.IsGriffithsTransversal F) (i : ℤ) :
    (F i ⧸ (F (i + 1)).comap (F i).subtype) →ₗ[A]
      (M ⊗[A] Ω) ⧸ LinearMap.range ((F i).subtype.rTensor Ω) :=
  ((F (i + 1)).comap (F i).subtype).liftQ (grHiggsAux c F i) fun m hm ↦ by
    rw [LinearMap.mem_ker, grHiggsAux, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.mk_eq_zero]
    have hgt := (isGriffithsTransversal_iff c F).mp hc (i + 1) m.val hm
    rwa [add_sub_cancel_right] at hgt

/-- Evaluating `c.grHiggs hc i` on the class of `m ∈ F i` gives the class of `c m`. -/
@[simp]
theorem grHiggs_mk (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hc : c.IsGriffithsTransversal F) (i : ℤ) (m : F i) :
    c.grHiggs hc i (Submodule.Quotient.mk m) = Submodule.Quotient.mk (c m.val) := by
  rfl

/-- **Katz's horizontality criterion** (Katz, Corollary 1.4.1.9). For a Griffiths-transversal
filtration `F`, the graded Higgs component `c.grHiggs hc i` vanishes if and only if `F i` is
horizontal for `c`. -/
theorem grHiggs_eq_zero_iff (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hc : c.IsGriffithsTransversal F) (i : ℤ) :
    c.grHiggs hc i = 0 ↔ ∀ m ∈ F i, c m ∈ LinearMap.range ((F i).subtype.rTensor Ω) := by
  constructor
  · intro h m hm
    have h0 : c.grHiggs hc i (Submodule.Quotient.mk ⟨m, hm⟩) = 0 := by rw [h]; rfl
    rwa [grHiggs_mk, Submodule.Quotient.mk_eq_zero] at h0
  · intro h
    ext m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, grHiggs_mk,
      LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact h m.val m.property

/-- If `F` is horizontal (`∀ i, ∀ m ∈ F i, c m ∈ range ((F i).subtype.rTensor Ω)`), then `F` is
Griffiths-transversal (when antitone) and every graded Higgs component vanishes. -/
theorem isGriffithsTransversal_of_horizontal (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hF : Antitone F)
    (hhoriz : ∀ i, ∀ m ∈ F i, c m ∈ LinearMap.range ((F i).subtype.rTensor Ω)) :
    c.IsGriffithsTransversal F := by
  rw [isGriffithsTransversal_iff]
  intro i m hm
  obtain ⟨t, ht⟩ := hhoriz i m hm
  refine ⟨(Submodule.inclusion (hF (by omega : i - 1 ≤ i))).rTensor Ω t, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion, ht]

/-- Every graded Higgs component of a horizontal filtration vanishes. -/
theorem grHiggs_eq_zero_of_horizontal (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hF : Antitone F)
    (hhoriz : ∀ i, ∀ m ∈ F i, c m ∈ LinearMap.range ((F i).subtype.rTensor Ω)) (i : ℤ) :
    c.grHiggs (c.isGriffithsTransversal_of_horizontal hF hhoriz) i = 0 :=
  (c.grHiggs_eq_zero_iff _ i).mpr (hhoriz i)

end TauCeti.ModuleConnection
