/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat

/-!
# Quotient connections on horizontal submodules

Let `c : ModuleConnection d M` be a connection over `d : Derivation R A Ω`, and let
`N : Submodule A M` be a submodule whose image under `c` is annihilated by `N.mkQ.rTensor Ω`.
This is equivalent to `N` being horizontal in the usual sense, that `c` maps `N` into the range of
`N.subtype.rTensor Ω : N ⊗[A] Ω → M ⊗[A] Ω`
(`Submodule.rTensor_mkQ_apply_eq_zero_iff`, applied to `c n` for `n ∈ N`).

Then `(N.mkQ.rTensor Ω) ∘ c` descends via `QuotientAddGroup.lift` to a connection
`c.quotient N hN : ModuleConnection d (M ⧸ N)` such that `N.mkQ` is horizontal, contraction
commutes with `N.mkQ`, and (for `d = KaehlerDifferential.D R A`) covariant derivatives commute with
`N.mkQ` and flatness passes to the quotient. In particular, for a horizontal map `f : L →ₗ[A] M`,
`hf.rTensor_mkQ_range_apply_eq_zero` gives the cokernel connection
`c.quotient (LinearMap.range f) fun _ ↦ hf.rTensor_mkQ_range_apply_eq_zero`.

## Main definitions

* `TauCeti.ModuleConnection.quotient`: the induced connection on `M ⧸ N`.

## Main results

* `TauCeti.ModuleConnection.quotient_mk`:
  `c.quotient N hN (Submodule.Quotient.mk m) = N.mkQ.rTensor Ω (c m)`.
* `TauCeti.ModuleConnection.isHorizontal_mkQ`: `N.mkQ` is horizontal from `c` to `c.quotient N hN`.
* `TauCeti.ModuleConnection.eq_quotient_iff`: uniqueness of `c.quotient N hN` via horizontality of
  `N.mkQ`.
* `TauCeti.ModuleConnection.isHorizontal_quotient_iff`: a map out of `M ⧸ N` is horizontal iff its
  precomposition with `N.mkQ` is horizontal.
* `TauCeti.ModuleConnection.isHorizontal_liftQ_iff`,
  `TauCeti.ModuleConnection.isHorizontal_mapQ_iff`: horizontality of `Submodule.liftQ` and
  `Submodule.mapQ`.
* `TauCeti.ModuleConnection.contract_quotient_mk`,
  `TauCeti.ModuleConnection.evalDerivation_quotient_mk`: contraction and (for
  `d = KaehlerDifferential.D R A`) covariant derivative commute with `Submodule.Quotient.mk`.
* `TauCeti.ModuleConnection.IsFlat.quotient`: the quotient of a flat connection is flat.
* `TauCeti.ModuleConnection.IsHorizontal.rTensor_mkQ_range_apply_eq_zero`: for a horizontal map `f`,
  `(LinearMap.range f).mkQ.rTensor Ω` annihilates the image under `c` of the range of `f`, yielding
  the cokernel connection via `ModuleConnection.quotient`.

## References

* [Kat70] N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39**
  (1970), 175–232, §1, for connections and their horizontal morphisms.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section QuotientDef

variable {R A Ω M : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
  [AddCommGroup M] [Module A M]

private noncomputable def quotientHom {d : Derivation R A Ω} (c : ModuleConnection d M)
    (N : Submodule A M) (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) :
    (M ⧸ N) →+ (M ⧸ N) ⊗[A] Ω :=
  QuotientAddGroup.lift N.toAddSubgroup
    ((N.mkQ.rTensor Ω).toAddMonoidHom.comp c.toAddMonoidHom)
    fun n hn ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        toAddMonoidHom_apply]
      exact hN n hn

private theorem quotientHom_mk {d : Derivation R A Ω} (c : ModuleConnection d M)
    (N : Submodule A M) (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) (m : M) :
    quotientHom c N hN (Submodule.Quotient.mk m) = N.mkQ.rTensor Ω (c m) := by
  rw [← Submodule.Quotient.quotientAddGroupMk_eq_mk]
  exact QuotientAddGroup.lift_mk (N := N.toAddSubgroup) _ m

/-- The **quotient connection** `c.quotient N hN` on `M ⧸ N` for a submodule `N : Submodule A M`
such that `N.mkQ.rTensor Ω (c n) = 0` for all `n ∈ N`. -/
noncomputable def quotient {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) : ModuleConnection d (M ⧸ N) where
  toAddMonoidHom := quotientHom c N hN
  leibniz' a q := by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N q
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, quotientHom_mk, quotientHom_mk,
      c.leibniz]
    simp

/-- Action of `c.quotient N hN` on a quotient class `Submodule.Quotient.mk m`. -/
@[simp]
theorem quotient_mk {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) (m : M) :
    c.quotient N hN (Submodule.Quotient.mk m) = N.mkQ.rTensor Ω (c m) :=
  quotientHom_mk c N hN m

/-- The quotient map `N.mkQ : M →ₗ[A] M ⧸ N` is horizontal from `c` to `c.quotient N hN`. -/
theorem isHorizontal_mkQ {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) :
    c.IsHorizontal (c.quotient N hN) N.mkQ := by
  rw [isHorizontal_iff]
  intro m
  exact c.quotient_mk N hN m

/-- Uniqueness of the quotient connection: `c'` equals `c.quotient N hN` if and only if `N.mkQ` is
horizontal from `c` to `c'`. -/
theorem eq_quotient_iff {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) (c' : ModuleConnection d (M ⧸ N)) :
    c' = c.quotient N hN ↔ c.IsHorizontal c' N.mkQ := by
  refine ⟨fun h ↦ h ▸ c.isHorizontal_mkQ N hN, fun h ↦ ?_⟩
  ext q
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N q
  rw [Submodule.mkQ_apply, quotient_mk]
  exact (isHorizontal_iff _ _ _).mp h m

/-- Horizontal descent through a quotient: a linear map `f : M ⧸ N →ₗ[A] P` is horizontal from
`c.quotient N hN` to `c'` if and only if `f.comp N.mkQ` is horizontal from `c` to `c'`. -/
theorem isHorizontal_quotient_iff {P : Type*} [AddCommMonoid P] [Module A P]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) (c' : ModuleConnection d P)
    (f : M ⧸ N →ₗ[A] P) :
    (c.quotient N hN).IsHorizontal c' f ↔ c.IsHorizontal c' (f.comp N.mkQ) := by
  refine ⟨fun h ↦ h.comp (c.isHorizontal_mkQ N hN),
    fun h ↦ (isHorizontal_iff _ _ _).mpr fun q ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N q
  simpa only [LinearMap.comp_apply, LinearMap.rTensor_comp_apply, Submodule.mkQ_apply,
    quotient_mk] using (isHorizontal_iff _ _ _).mp h m

/-- Contraction of `c.quotient N hN` on `Submodule.Quotient.mk m`. -/
@[simp]
theorem contract_quotient_mk [Module R M] [IsScalarTower R A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) (φ : Ω →ₗ[A] A) (m : M) :
    (c.quotient N hN).contract φ (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (c.contract φ m) :=
  (c.isHorizontal_mkQ N hN).contract φ m

/-- The range of a horizontal map is a horizontal submodule (giving the cokernel connection as
`c.quotient (LinearMap.range f) fun _ ↦ hf.rTensor_mkQ_range_apply_eq_zero`). -/
theorem IsHorizontal.rTensor_mkQ_range_apply_eq_zero {L : Type*} [AddCommMonoid L] [Module A L]
    {d : Derivation R A Ω} {cL : ModuleConnection d L} {c : ModuleConnection d M}
    {f : L →ₗ[A] M} (hf : cL.IsHorizontal c f) {m : M} (hm : m ∈ LinearMap.range f) :
    (LinearMap.range f).mkQ.rTensor Ω (c m) = 0 := by
  obtain ⟨l, rfl⟩ := hm
  rw [(isHorizontal_iff _ _ _).1 hf l, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    LinearMap.range_mkQ_comp, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- The map `N.liftQ f hf : M ⧸ N →ₗ[A] P` is horizontal from `c.quotient N hN` to `c'` iff `f` is
horizontal from `c` to `c'`. -/
theorem isHorizontal_liftQ_iff {P : Type*} [AddCommGroup P] [Module A P]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) (c' : ModuleConnection d P)
    (f : M →ₗ[A] P) (hf : N ≤ LinearMap.ker f) :
    (c.quotient N hN).IsHorizontal c' (N.liftQ f hf) ↔ c.IsHorizontal c' f := by
  have hcomp : (N.liftQ f hf).comp N.mkQ = f :=
    LinearMap.ext fun m ↦ Submodule.liftQ_apply (h := hf) N f m
  rw [isHorizontal_quotient_iff, hcomp]

/-- The induced map `Submodule.mapQ N N' f hf : M ⧸ N →ₗ[A] P ⧸ N'` is horizontal from
`c.quotient N hN` to `c'.quotient N' hN'` iff `N'.mkQ ∘ f` is horizontal from `c` to
`c'.quotient N' hN'`. -/
theorem isHorizontal_mapQ_iff {P : Type*} [AddCommGroup P] [Module A P]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) (c' : ModuleConnection d P) (N' : Submodule A P)
    (hN' : ∀ n ∈ N', N'.mkQ.rTensor Ω (c' n) = 0) (f : M →ₗ[A] P) (hf : N ≤ N'.comap f) :
    (c.quotient N hN).IsHorizontal (c'.quotient N' hN') (Submodule.mapQ N N' f hf) ↔
      c.IsHorizontal (c'.quotient N' hN') (N'.mkQ.comp f) := by
  have hcomp : (Submodule.mapQ N N' f hf).comp N.mkQ = N'.mkQ.comp f :=
    LinearMap.ext fun m ↦ Submodule.mapQ_apply (h := hf) N N' f m
  rw [isHorizontal_quotient_iff, hcomp]

/-- A horizontal map `f : M →ₗ[A] P` carrying `N` into `N'` induces a horizontal map on quotients
`M ⧸ N →ₗ[A] P ⧸ N'`. -/
theorem IsHorizontal.mapQ {P : Type*} [AddCommGroup P] [Module A P]
    {d : Derivation R A Ω} {c : ModuleConnection d M} {c' : ModuleConnection d P}
    {f : M →ₗ[A] P} (hf : c.IsHorizontal c' f) (N : Submodule A M)
    (hN : ∀ n ∈ N, N.mkQ.rTensor Ω (c n) = 0) (N' : Submodule A P)
    (hN' : ∀ n ∈ N', N'.mkQ.rTensor Ω (c' n) = 0) (hNN' : N ≤ N'.comap f) :
    (c.quotient N hN).IsHorizontal (c'.quotient N' hN') (Submodule.mapQ N N' f hNN') :=
  (isHorizontal_mapQ_iff c N hN c' N' hN' f hNN').mpr ((c'.isHorizontal_mkQ N' hN').comp hf)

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
    (c.quotient N hN).IsFlat :=
  (c.isHorizontal_mkQ N hN).isFlat_of_surjective N.mkQ_surjective hc

end QuotientEval

end TauCeti.ModuleConnection
