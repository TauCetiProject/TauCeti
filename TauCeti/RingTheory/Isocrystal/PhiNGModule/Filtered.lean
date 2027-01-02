/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.RingTheory.Isocrystal.PhiNGModule
public import TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor
import TauCeti.Algebra.TensorProduct.Galois

/-!
# Filtered discrete `(φ, N, G)`-modules

Let `K` be a finite extension of `ℚ_p` inside an algebraic closure `K^alg`, let
`ℚ_p^nr ⊆ K^alg` be the maximal unramified extension of `ℚ_p` and let `G = Gal(K^alg / K)`.
Following Betts–Stix, a *filtered discrete `(φ, N, G)`-module* is a triple `(D_pst, D_dR, c_BO)`
where

* `D_pst` is a discrete `(φ, N, G)`-module over `ℚ_p^nr` (`TauCeti.PhiNGModule`);
* `D_dR` is a `K`-vector space with an exhaustive and separated decreasing filtration `F^•`;
* `c_BO : K^alg ⊗_{ℚ_p^nr} D_pst ≃ K^alg ⊗_K D_dR` is a `G`-equivariant isomorphism of
  `K^alg`-vector spaces, where `G` acts diagonally on the source and through `K^alg` on the
  target.

For a de Rham representation `V` of `G` the triple `(D_pst(V), D_dR(V), c_BO)` is an example
(Betts–Stix, Theorem 2.9). Here the coefficients are general: `L` is a field with an
automorphism `σ` fixing the image of a commutative ring `F`, a monoid `G` acts on `L` and on a
field `Ω` by ring automorphisms, compatibly with `L → Ω`, and it fixes the image of a second field
`K → Ω`. As for `TauCeti.PhiNGModule`, finite-dimensionality and discreteness are not part of the
definition.

A morphism is a pair of a morphism `f` of `(φ, N, G)`-modules and a filtered `K`-linear map `h` of
the de Rham spaces, compatible with the comparison isomorphisms:
`c_BO' (1 ⊗ f x) = (Ω ⊗ h) (c_BO (1 ⊗ x))`.

The de Rham component of a morphism is determined by the other one, since base change along
`K → Ω` is injective (`TauCeti.FilteredPhiNGModule.Hom.pst_injective`). When every element of `Ω`
fixed by `G` comes from `K` (for instance for `Ω = K^alg` and `G = Gal(K^alg / K)`), it also
exists: every `G`-equivariant `L`-linear map `f : D_pst → D_pst'` induces, by transport through
the comparison isomorphisms and Galois descent, a unique `K`-linear map
`deRhamMap f : D_dR → D_dR'` compatible with them
(`TauCeti.FilteredPhiNGModule.existsUnique_deRhamMap`). So a morphism is the same as a morphism
`f` of `(φ, N, G)`-modules whose de Rham map respects the filtrations
(`TauCeti.FilteredPhiNGModule.Hom.dR_eq_deRhamMap`, `TauCeti.FilteredPhiNGModule.Hom.ofPst`). On
automorphisms this is the action of the group `Aut(D_pst)` of `F`-points of the automorphism group
of `D_pst` on `D_dR` (`TauCeti.FilteredPhiNGModule.deRhamAut`).

The *retwist* `M(Φ)` of `M` by another filtration `Φ` of `D_dR` keeps `D_pst`, `D_dR` and `c_BO`
and replaces the filtration by `Φ`. The **orbit criterion** of Betts–Stix identifies the
isomorphism classes of retwists with the orbits of `Aut(D_pst)` on filtrations: `M(Φ₁) ≅ M(Φ₂)`
exactly when some automorphism of `D_pst` carries `Φ₁` to `Φ₂` through its de Rham map
(`TauCeti.FilteredPhiNGModule.nonempty_iso_retwist_iff`).

## Main definitions

* `TauCeti.FilteredPhiNGModule σ c G K Ω D E`: a filtered `(φ, N, G)`-module structure with
  potentially semistable component on `D` and de Rham component on `E`.
* `TauCeti.FilteredPhiNGModule.Hom M M'`: morphisms, with `Hom.id` and `Hom.comp`.
* `TauCeti.FilteredPhiNGModule.Iso M M'`: isomorphisms, with `Iso.refl`, `Iso.symm` and
  `Iso.trans`, and the linear equivalences `Iso.pstEquiv` and `Iso.dREquiv` of components.
* `TauCeti.FilteredPhiNGModule.retwist M Φ`: the retwist `M(Φ)`.
* `TauCeti.FilteredPhiNGModule.deRhamMap M M' f hf`: the de Rham map of an equivariant map
  `f : D → D'`.
* `TauCeti.FilteredPhiNGModule.deRhamEnd M` and `TauCeti.FilteredPhiNGModule.deRhamAut M`: the
  actions of the endomorphisms (a ring homomorphism) and of the automorphisms of `D_pst` on `D_dR`.
* `TauCeti.FilteredPhiNGModule.Hom.ofPst` and `TauCeti.FilteredPhiNGModule.Iso.ofPst`: the morphism
  and the isomorphism with a given `(φ, N, G)`-component.
* `TauCeti.FilteredPhiNGModule.retwistIso M u hu`: the isomorphism `M(Φ₁) ≅ M(Φ₂)` given by an
  automorphism `u` of `D_pst` carrying `Φ₁` to `Φ₂`.

## Main results

* `TauCeti.FilteredPhiNGModule.eq_of_comparison_tmul`: a de Rham map compatible with a given
  map of potentially semistable components is unique.
* `TauCeti.FilteredPhiNGModule.existsUnique_deRhamMap`: the de Rham map exists and is unique.
* `TauCeti.FilteredPhiNGModule.Hom.dR_eq_deRhamMap`: the de Rham component of a morphism is the
  de Rham map of its `(φ, N, G)`-component.
* `TauCeti.FilteredPhiNGModule.Hom.pst_injective`: a morphism is determined by its
  `(φ, N, G)`-component.
* `TauCeti.FilteredPhiNGModule.retwist_self`: `M(F^•) = M`.
* `TauCeti.FilteredPhiNGModule.Iso.map_fil`: an isomorphism carries the filtration of the source
  onto that of the target.
* `TauCeti.FilteredPhiNGModule.nonempty_iso_iff`: two filtered `(φ, N, G)`-modules are isomorphic
  exactly when an isomorphism of their `(φ, N, G)`-modules carries one filtration onto the other.
* `TauCeti.FilteredPhiNGModule.nonempty_iso_retwist_iff`: the orbit criterion.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definitions 2.6–2.7,
  Definition 2.13, Remark 2.14 and Lemma 2.15.
* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223
  (1994), 321–347.
-/

public section

open TensorProduct

namespace TauCeti

variable {F L : Type*} [CommRing F] [Field L] [Algebra F L]

/-- A **filtered discrete `(φ, N, G)`-module** with potentially semistable component on the
`L`-vector space `D` and de Rham component on the `K`-vector space `E`: a `(φ, N, G)`-module
structure on `D`, an exhaustive and separated decreasing filtration of `E`, and a `G`-equivariant
isomorphism `Ω ⊗[L] D ≃ Ω ⊗[K] E` of `Ω`-vector spaces, where `G` acts diagonally on the source and
through `Ω` on the target. For `L = ℚ_p^nr`, `c = p`, a finite extension `K` of `ℚ_p`,
`Ω = K^alg` and `G = Gal(K^alg / K)` these are the triples `(D_pst, D_dR, c_BO)` of Betts–Stix,
up to finite-dimensionality and discreteness of the action. -/
@[ext]
structure FilteredPhiNGModule (σ : L ≃ₐ[F] L) (c : L) (G : Type*) [Monoid G]
    [MulSemiringAction G L] (K Ω : Type*) [Field K] [Field Ω] [Algebra L Ω] [Algebra K Ω]
    [MulSemiringAction G Ω] [SMulDistribClass G L Ω] [SMulCommClass K G Ω]
    (D : Type*) [AddCommGroup D] [Module L D] [DistribMulAction G D] [SMulDistribClass G L D]
    (E : Type*) [AddCommGroup E] [Module K E] where
  /-- The potentially semistable component, a `(φ, N, G)`-module. -/
  pst : PhiNGModule σ c G D
  /-- The filtration of the de Rham component. -/
  fil : ℤ → Submodule K E
  /-- The filtration is decreasing. -/
  fil_antitone : Antitone fil
  /-- The filtration is exhaustive. -/
  iSup_fil : ⨆ i, fil i = ⊤
  /-- The filtration is separated. -/
  iInf_fil : ⨅ i, fil i = ⊥
  /-- The comparison isomorphism `c_BO : Ω ⊗[L] D ≃ Ω ⊗[K] E`. -/
  comparison : SemilinearTensor L Ω D ≃ₗ[Ω] Ω ⊗[K] E
  /-- The comparison isomorphism is `G`-equivariant. -/
  comparison_smul (g : G) (z : SemilinearTensor L Ω D) : comparison (g • z) = g • comparison z

namespace FilteredPhiNGModule

variable {σ : L ≃ₐ[F] L} {c : L} {K Ω : Type*} [Field K] [Field Ω] [Algebra L Ω] [Algebra K Ω]
  {D D' D'' : Type*} [AddCommGroup D] [Module L D] [AddCommGroup D'] [Module L D']
  [AddCommGroup D''] [Module L D''] {E E' E'' : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup E'] [Module K E'] [AddCommGroup E''] [Module K E'']

section Monoid

variable {G : Type*} [Monoid G] [MulSemiringAction G L] [MulSemiringAction G Ω]
  [SMulDistribClass G L Ω] [SMulCommClass K G Ω] [DistribMulAction G D] [SMulDistribClass G L D]
  [DistribMulAction G D'] [SMulDistribClass G L D'] [DistribMulAction G D'']
  [SMulDistribClass G L D'']

section Retwist

variable (M : FilteredPhiNGModule σ c G K Ω D E)

/-- The **retwist** `M(Φ)` of `M` by an exhaustive and separated decreasing filtration `Φ` of the
de Rham component: the same `(φ, N, G)`-module, de Rham space and comparison isomorphism, with the
filtration replaced by `Φ`. -/
def retwist (Φ : ℤ → Submodule K E) (hΦ : Antitone Φ) (hex : ⨆ i, Φ i = ⊤)
    (hsep : ⨅ i, Φ i = ⊥) : FilteredPhiNGModule σ c G K Ω D E where
  pst := M.pst
  fil := Φ
  fil_antitone := hΦ
  iSup_fil := hex
  iInf_fil := hsep
  comparison := M.comparison
  comparison_smul := M.comparison_smul

variable (Φ : ℤ → Submodule K E) (hΦ : Antitone Φ) (hex : ⨆ i, Φ i = ⊤) (hsep : ⨅ i, Φ i = ⊥)

@[simp]
theorem retwist_pst : (M.retwist Φ hΦ hex hsep).pst = M.pst :=
  (rfl)

@[simp]
theorem retwist_fil : (M.retwist Φ hΦ hex hsep).fil = Φ :=
  (rfl)

@[simp]
theorem retwist_comparison : (M.retwist Φ hΦ hex hsep).comparison = M.comparison :=
  (rfl)

/-- Retwisting by the filtration of `M` gives back `M`: `M(F^•) = M`. -/
@[simp]
theorem retwist_self : M.retwist M.fil M.fil_antitone M.iSup_fil M.iInf_fil = M :=
  (rfl)

/-- Retwisting twice is retwisting by the second filtration: `M(Φ)(Ψ) = M(Ψ)`. -/
@[simp]
theorem retwist_retwist (Ψ : ℤ → Submodule K E) (hΨ : Antitone Ψ) (hexΨ : ⨆ i, Ψ i = ⊤)
    (hsepΨ : ⨅ i, Ψ i = ⊥) :
    (M.retwist Φ hΦ hex hsep).retwist Ψ hΨ hexΨ hsepΨ = M.retwist Ψ hΨ hexΨ hsepΨ :=
  (rfl)

end Retwist

/-- A `K`-linear map of de Rham components compatible with an `L`-linear map `f` of potentially
semistable components through the comparison isomorphisms is determined by `f`. -/
theorem eq_of_comparison_tmul {M : FilteredPhiNGModule σ c G K Ω D E}
    {M' : FilteredPhiNGModule σ c G K Ω D' E'} {f : D →ₗ[L] D'} {h h' : E →ₗ[K] E'}
    (hh : ∀ x, M'.comparison (SemilinearTensor.tmul L 1 (f x)) =
      h.baseChange Ω (M.comparison (SemilinearTensor.tmul L 1 x)))
    (hh' : ∀ x, M'.comparison (SemilinearTensor.tmul L 1 (f x)) =
      h'.baseChange Ω (M.comparison (SemilinearTensor.tmul L 1 x))) :
    h = h' := by
  have : h.baseChange Ω ∘ₗ M.comparison.toLinearMap = h'.baseChange Ω ∘ₗ M.comparison.toLinearMap :=
    SemilinearTensor.ext_baseChange L fun x ↦ by simp [← hh, ← hh']
  refine (LinearMap.baseChange_inj K E Ω).1 ?_
  simpa using congrArg (· ∘ₗ M.comparison.symm.toLinearMap) this

section Hom

variable [SMulCommClass G F L] [Module F D'] [IsScalarTower F L D'] [Module F D'']
  [IsScalarTower F L D'']

/-- A **morphism** of filtered `(φ, N, G)`-modules: a morphism `pst` of the `(φ, N, G)`-modules and
a `K`-linear map `dR` of the de Rham spaces preserving the filtrations, compatible with the
comparison isomorphisms, `c_BO' (1 ⊗ pst x) = (Ω ⊗ dR) (c_BO (1 ⊗ x))`. -/
structure Hom (M : FilteredPhiNGModule σ c G K Ω D E) (M' : FilteredPhiNGModule σ c G K Ω D' E')
    where
  /-- The potentially semistable component. -/
  pst : D →ₗ[L] D'
  /-- The potentially semistable component is a morphism of `(φ, N, G)`-modules. -/
  pst_mem : pst ∈ M.pst.homSubmodule M'.pst
  /-- The de Rham component. -/
  dR : E →ₗ[K] E'
  /-- The de Rham component preserves the filtrations. -/
  fil_le_comap (i : ℤ) : M.fil i ≤ (M'.fil i).comap dR
  /-- The two components are compatible with the comparison isomorphisms. -/
  comparison_tmul (x : D) :
    M'.comparison (SemilinearTensor.tmul L 1 (pst x)) =
      dR.baseChange Ω (M.comparison (SemilinearTensor.tmul L 1 x))

namespace Hom

variable {M : FilteredPhiNGModule σ c G K Ω D E} {M' : FilteredPhiNGModule σ c G K Ω D' E'}
  {M'' : FilteredPhiNGModule σ c G K Ω D'' E''}

/-- The composite of two morphisms. -/
def comp (ψ : Hom M' M'') (φ : Hom M M') : Hom M M'' where
  pst := ψ.pst ∘ₗ φ.pst
  pst_mem := PhiNGModule.comp_mem_homSubmodule φ.pst_mem ψ.pst_mem
  dR := ψ.dR ∘ₗ φ.dR
  fil_le_comap i := (φ.fil_le_comap i).trans (Submodule.comap_mono (ψ.fil_le_comap i))
  comparison_tmul x := by
    rw [LinearMap.comp_apply, ψ.comparison_tmul, φ.comparison_tmul, LinearMap.baseChange_comp,
      LinearMap.comp_apply]

@[simp]
theorem comp_pst (ψ : Hom M' M'') (φ : Hom M M') : (ψ.comp φ).pst = ψ.pst ∘ₗ φ.pst :=
  (rfl)

@[simp]
theorem comp_dR (ψ : Hom M' M'') (φ : Hom M M') : (ψ.comp φ).dR = ψ.dR ∘ₗ φ.dR :=
  (rfl)

/-- A morphism of filtered `(φ, N, G)`-modules is determined by its `(φ, N, G)`-component. -/
theorem pst_injective : Function.Injective (pst : Hom M M' → D →ₗ[L] D') := by
  rintro ⟨f, hf, h, hfil, hh⟩ ⟨f', hf', h', hfil', hh'⟩ (rfl : f = f')
  obtain rfl : h = h' := eq_of_comparison_tmul hh hh'
  rfl

/-- Two morphisms with the same `(φ, N, G)`-component are equal. -/
@[ext]
theorem ext {φ ψ : Hom M M'} (h : φ.pst = ψ.pst) : φ = ψ :=
  pst_injective h

section Id

variable [Module F D] [IsScalarTower F L D]

variable (M) in
/-- The identity morphism. -/
def id : Hom M M where
  pst := LinearMap.id
  pst_mem := M.pst.id_mem_homSubmodule
  dR := LinearMap.id
  fil_le_comap _ := le_rfl
  comparison_tmul x := by simp

variable (M) in
@[simp]
theorem id_pst : (id M).pst = LinearMap.id :=
  (rfl)

variable (M) in
@[simp]
theorem id_dR : (id M).dR = LinearMap.id :=
  (rfl)

omit [Module F D] [IsScalarTower F L D] in
@[simp]
theorem id_comp (φ : Hom M M') : (id M').comp φ = φ :=
  Hom.ext (LinearMap.id_comp _)

@[simp]
theorem comp_id (φ : Hom M M') : φ.comp (id M) = φ :=
  Hom.ext (LinearMap.comp_id _)

end Id

theorem comp_assoc {D''' E''' : Type*} [AddCommGroup D'''] [Module L D''']
    [DistribMulAction G D'''] [SMulDistribClass G L D'''] [Module F D''']
    [IsScalarTower F L D'''] [AddCommGroup E'''] [Module K E''']
    {M''' : FilteredPhiNGModule σ c G K Ω D''' E'''} (χ : Hom M'' M''') (ψ : Hom M' M'')
    (φ : Hom M M') : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  Hom.ext (LinearMap.comp_assoc _ _ _)

end Hom

/-- An **isomorphism** of filtered `(φ, N, G)`-modules: a morphism with a two-sided inverse. -/
structure Iso [Module F D] [IsScalarTower F L D] (M : FilteredPhiNGModule σ c G K Ω D E)
    (M' : FilteredPhiNGModule σ c G K Ω D' E') where
  /-- The morphism from `M` to `M'`. -/
  hom : Hom M M'
  /-- The inverse morphism. -/
  inv : Hom M' M
  /-- The inverse is a left inverse. -/
  inv_comp_hom : inv.comp hom = Hom.id M
  /-- The inverse is a right inverse. -/
  hom_comp_inv : hom.comp inv = Hom.id M'

namespace Iso

attribute [simp] inv_comp_hom hom_comp_inv

variable [Module F D] [IsScalarTower F L D] {M : FilteredPhiNGModule σ c G K Ω D E}
  {M' : FilteredPhiNGModule σ c G K Ω D' E'} {M'' : FilteredPhiNGModule σ c G K Ω D'' E''}

/-- An isomorphism is determined by its forward morphism, since inverses are unique. -/
@[ext]
theorem ext {e e' : Iso M M'} (h : e.hom = e'.hom) : e = e' := by
  have hinv : e.inv = e'.inv := by
    rw [← Hom.comp_id e.inv, ← e'.hom_comp_inv, ← Hom.comp_assoc, ← h, e.inv_comp_hom,
      Hom.id_comp]
  cases e
  cases e'
  cases h
  cases hinv
  rfl

variable (M) in
/-- The identity isomorphism. -/
def refl : Iso M M where
  hom := Hom.id M
  inv := Hom.id M
  inv_comp_hom := Hom.id_comp _
  hom_comp_inv := Hom.id_comp _

variable (M) in
@[simp]
theorem refl_hom : (refl M).hom = Hom.id M :=
  (rfl)

variable (M) in
@[simp]
theorem refl_inv : (refl M).inv = Hom.id M :=
  (rfl)

/-- The inverse of an isomorphism. -/
def symm (e : Iso M M') : Iso M' M where
  hom := e.inv
  inv := e.hom
  inv_comp_hom := e.hom_comp_inv
  hom_comp_inv := e.inv_comp_hom

@[simp]
theorem symm_hom (e : Iso M M') : e.symm.hom = e.inv :=
  (rfl)

@[simp]
theorem symm_inv (e : Iso M M') : e.symm.inv = e.hom :=
  (rfl)

/-- The composite of two isomorphisms. -/
def trans (e : Iso M M') (e' : Iso M' M'') : Iso M M'' where
  hom := e'.hom.comp e.hom
  inv := e.inv.comp e'.inv
  inv_comp_hom := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc e'.inv, e'.inv_comp_hom, Hom.id_comp, e.inv_comp_hom]
  hom_comp_inv := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc e.hom, e.hom_comp_inv, Hom.id_comp, e'.hom_comp_inv]

@[simp]
theorem trans_hom (e : Iso M M') (e' : Iso M' M'') : (e.trans e').hom = e'.hom.comp e.hom :=
  (rfl)

@[simp]
theorem trans_inv (e : Iso M M') (e' : Iso M' M'') : (e.trans e').inv = e.inv.comp e'.inv :=
  (rfl)

/-- The `L`-linear equivalence of potentially semistable components given by an isomorphism. -/
def pstEquiv (e : Iso M M') : D ≃ₗ[L] D' :=
  .ofLinearMap e.hom.pst e.inv.pst (by rw [← Hom.comp_pst, e.hom_comp_inv, Hom.id_pst])
    (by rw [← Hom.comp_pst, e.inv_comp_hom, Hom.id_pst])

@[simp]
theorem coe_pstEquiv (e : Iso M M') : (e.pstEquiv : D →ₗ[L] D') = e.hom.pst :=
  (rfl)

@[simp]
theorem coe_pstEquiv_symm (e : Iso M M') : (e.pstEquiv.symm : D' →ₗ[L] D) = e.inv.pst :=
  (rfl)

@[simp]
theorem pstEquiv_apply (e : Iso M M') (x : D) : e.pstEquiv x = e.hom.pst x :=
  (rfl)

@[simp]
theorem pstEquiv_symm_apply (e : Iso M M') (x : D') : e.pstEquiv.symm x = e.inv.pst x :=
  (rfl)

@[simp]
theorem hom_pst_inv_pst (e : Iso M M') (x : D') : e.hom.pst (e.inv.pst x) = x :=
  e.pstEquiv.apply_symm_apply x

@[simp]
theorem inv_pst_hom_pst (e : Iso M M') (x : D) : e.inv.pst (e.hom.pst x) = x :=
  e.pstEquiv.symm_apply_apply x

/-- The `K`-linear equivalence of de Rham components given by an isomorphism. -/
def dREquiv (e : Iso M M') : E ≃ₗ[K] E' :=
  .ofLinearMap e.hom.dR e.inv.dR (by rw [← Hom.comp_dR, e.hom_comp_inv, Hom.id_dR])
    (by rw [← Hom.comp_dR, e.inv_comp_hom, Hom.id_dR])

@[simp]
theorem coe_dREquiv (e : Iso M M') : (e.dREquiv : E →ₗ[K] E') = e.hom.dR :=
  (rfl)

@[simp]
theorem coe_dREquiv_symm (e : Iso M M') : (e.dREquiv.symm : E' →ₗ[K] E) = e.inv.dR :=
  (rfl)

@[simp]
theorem dREquiv_apply (e : Iso M M') (x : E) : e.dREquiv x = e.hom.dR x :=
  (rfl)

@[simp]
theorem dREquiv_symm_apply (e : Iso M M') (x : E') : e.dREquiv.symm x = e.inv.dR x :=
  (rfl)

@[simp]
theorem hom_dR_inv_dR (e : Iso M M') (x : E') : e.hom.dR (e.inv.dR x) = x :=
  e.dREquiv.apply_symm_apply x

@[simp]
theorem inv_dR_hom_dR (e : Iso M M') (x : E) : e.inv.dR (e.hom.dR x) = x :=
  e.dREquiv.symm_apply_apply x

variable (M) in
@[simp]
theorem refl_pstEquiv : (refl M).pstEquiv = LinearEquiv.refl L D :=
  LinearEquiv.ext fun _ ↦ rfl

variable (M) in
@[simp]
theorem refl_dREquiv : (refl M).dREquiv = LinearEquiv.refl K E :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp]
theorem symm_pstEquiv (e : Iso M M') : e.symm.pstEquiv = e.pstEquiv.symm :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp]
theorem symm_dREquiv (e : Iso M M') : e.symm.dREquiv = e.dREquiv.symm :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp]
theorem trans_pstEquiv (e : Iso M M') (e' : Iso M' M'') :
    (e.trans e').pstEquiv = e.pstEquiv.trans e'.pstEquiv :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp]
theorem trans_dREquiv (e : Iso M M') (e' : Iso M' M'') :
    (e.trans e').dREquiv = e.dREquiv.trans e'.dREquiv :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The de Rham component of an isomorphism carries the filtration of the source onto the
filtration of the target. -/
@[simp]
theorem map_fil (e : Iso M M') (i : ℤ) : (M.fil i).map e.hom.dR = M'.fil i := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (e.hom.fil_le_comap i)) ?_
  calc M'.fil i = ((M'.fil i).map e.inv.dR).map e.hom.dR := by
        rw [← Submodule.map_comp, ← Hom.comp_dR, e.hom_comp_inv, Hom.id_dR, Submodule.map_id]
    _ ≤ (M.fil i).map e.hom.dR :=
        Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (e.inv.fil_le_comap i))

end Iso

end Hom

end Monoid

section DeRham

variable {G : Type*} [Group G] [MulSemiringAction G L] [MulSemiringAction G Ω]
  [SMulDistribClass G L Ω] [SMulCommClass K G Ω] [Algebra.IsInvariant K Ω G]
  [DistribMulAction G D] [SMulDistribClass G L D] [DistribMulAction G D']
  [SMulDistribClass G L D'] [DistribMulAction G D''] [SMulDistribClass G L D'']

variable (M : FilteredPhiNGModule σ c G K Ω D E) (M' : FilteredPhiNGModule σ c G K Ω D' E')
  (M'' : FilteredPhiNGModule σ c G K Ω D'' E'')

/-- **The de Rham map of an equivariant map.** Suppose that every element of `Ω` fixed by `G`
comes from `K`. Then every `G`-equivariant `L`-linear map `f : D → D'` of potentially semistable
components has a unique `K`-linear map `h : E → E'` of de Rham components compatible with it
through the comparison isomorphisms, `c_BO' (1 ⊗ f x) = (Ω ⊗ h) (c_BO (1 ⊗ x))`. It is obtained by
transporting `Ω ⊗ f` through the comparison isomorphisms and descending along `K → Ω`. -/
theorem existsUnique_deRhamMap (f : D →ₗ[L] D') (hf : ∀ (g : G) (x : D), f (g • x) = g • f x) :
    ∃! h : E →ₗ[K] E', ∀ x, M'.comparison (SemilinearTensor.tmul L 1 (f x)) =
      h.baseChange Ω (M.comparison (SemilinearTensor.tmul L 1 x)) := by
  have : SMulCommClass G K Ω := .symm _ _ _
  -- The extension of scalars `Ω ⊗ f`, on semilinear tensor products; it is `G`-equivariant.
  let fΩ : SemilinearTensor L Ω D →ₗ[Ω] SemilinearTensor L Ω D' :=
    (SemilinearTensor.equiv L Ω D' Ω).symm.toLinearMap ∘ₗ f.baseChange Ω ∘ₗ
      (SemilinearTensor.equiv L Ω D Ω).toLinearMap
  have hfΩ (a : Ω) (x : D) :
      fΩ (SemilinearTensor.tmul L a x) = SemilinearTensor.tmul L a (f x) := by
    simp [fΩ]
  have hfΩ_smul (g : G) (z : SemilinearTensor L Ω D) : fΩ (g • z) = g • fΩ z := by
    induction z using SemilinearTensor.induction_on with
    | tmul a x => simp [hfΩ, hf]
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
  -- Its transport through the comparison isomorphisms is `G`-equivariant, so it descends to `K`.
  let T := M'.comparison.toLinearMap ∘ₗ fΩ ∘ₗ M.comparison.symm.toLinearMap
  obtain ⟨h, hT, -⟩ := (LinearMap.existsUnique_baseChange_eq_iff_forall_smul G T).2 fun g z ↦ by
    have hz := M.comparison_smul g (M.comparison.symm z)
    rw [LinearEquiv.apply_symm_apply] at hz
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [← hz, LinearEquiv.symm_apply_apply, hfΩ_smul, M'.comparison_smul]
  have hh (x : D) : M'.comparison (SemilinearTensor.tmul L 1 (f x)) =
      h.baseChange Ω (M.comparison (SemilinearTensor.tmul L 1 x)) := by
    simp [hT, T, hfΩ]
  exact ⟨h, hh, fun h' hh' ↦ eq_of_comparison_tmul hh' hh⟩

/-- The **de Rham map** `D_dR → D_dR'` of a `G`-equivariant `L`-linear map `f : D_pst → D_pst'`:
the unique `K`-linear map compatible with `f` through the comparison isomorphisms
(`TauCeti.FilteredPhiNGModule.existsUnique_deRhamMap`). -/
noncomputable def deRhamMap (f : D →ₗ[L] D') (hf : ∀ (g : G) (x : D), f (g • x) = g • f x) :
    E →ₗ[K] E' :=
  (M.existsUnique_deRhamMap M' f hf).exists.choose

variable {M M' M''}

theorem comparison_tmul_deRhamMap {f : D →ₗ[L] D'} (hf : ∀ (g : G) (x : D), f (g • x) = g • f x)
    (x : D) : M'.comparison (SemilinearTensor.tmul L 1 (f x)) =
      (M.deRhamMap M' f hf).baseChange Ω (M.comparison (SemilinearTensor.tmul L 1 x)) :=
  (M.existsUnique_deRhamMap M' f hf).exists.choose_spec x

/-- A `K`-linear map compatible with `f` through the comparison isomorphisms is the de Rham map
of `f`. -/
theorem eq_deRhamMap {f : D →ₗ[L] D'} (hf : ∀ (g : G) (x : D), f (g • x) = g • f x)
    {h : E →ₗ[K] E'} (hh : ∀ x, M'.comparison (SemilinearTensor.tmul L 1 (f x)) =
      h.baseChange Ω (M.comparison (SemilinearTensor.tmul L 1 x))) :
    h = M.deRhamMap M' f hf :=
  (M.existsUnique_deRhamMap M' f hf).unique hh (comparison_tmul_deRhamMap hf)

/-- The de Rham map depends only on the comparison isomorphisms, so it does not change under
retwisting. -/
@[simp]
theorem deRhamMap_retwist {f : D →ₗ[L] D'} (hf : ∀ (g : G) (x : D), f (g • x) = g • f x)
    (Φ : ℤ → Submodule K E) (hΦ : Antitone Φ) (hex : ⨆ i, Φ i = ⊤) (hsep : ⨅ i, Φ i = ⊥)
    (Φ' : ℤ → Submodule K E') (hΦ' : Antitone Φ') (hex' : ⨆ i, Φ' i = ⊤)
    (hsep' : ⨅ i, Φ' i = ⊥) :
    (M.retwist Φ hΦ hex hsep).deRhamMap (M'.retwist Φ' hΦ' hex' hsep') f hf =
      M.deRhamMap M' f hf :=
  (eq_deRhamMap hf (comparison_tmul_deRhamMap (M := M) (M' := M') hf)).symm

variable (M) in
@[simp]
theorem deRhamMap_id : M.deRhamMap M LinearMap.id (fun _ _ ↦ rfl) = LinearMap.id :=
  (eq_deRhamMap _ fun x ↦ by simp).symm

theorem deRhamMap_comp {f : D →ₗ[L] D'} (hf : ∀ (g : G) (x : D), f (g • x) = g • f x)
    {f' : D' →ₗ[L] D''} (hf' : ∀ (g : G) (x : D'), f' (g • x) = g • f' x) :
    M.deRhamMap M'' (f' ∘ₗ f) (fun g x ↦ by simp [hf, hf']) =
      M'.deRhamMap M'' f' hf' ∘ₗ M.deRhamMap M' f hf :=
  (eq_deRhamMap _ fun x ↦ by
    rw [LinearMap.comp_apply, comparison_tmul_deRhamMap (M := M') (M' := M'') hf',
      comparison_tmul_deRhamMap (M := M) (M' := M') hf,
      LinearMap.baseChange_comp, LinearMap.comp_apply]).symm

/-- If `f'` is a left inverse of `f`, its de Rham map is a left inverse of that of `f`. -/
theorem deRhamMap_comp_eq_id {f : D →ₗ[L] D'} (hf : ∀ (g : G) (x : D), f (g • x) = g • f x)
    {f' : D' →ₗ[L] D} (hf' : ∀ (g : G) (x : D'), f' (g • x) = g • f' x)
    (h : f' ∘ₗ f = LinearMap.id) :
    M'.deRhamMap M f' hf' ∘ₗ M.deRhamMap M' f hf = LinearMap.id := by
  rw [← deRhamMap_comp, ← deRhamMap_id M]
  congr 1

variable (M M') in
@[simp]
theorem deRhamMap_zero : M.deRhamMap M' 0 (fun _ _ ↦ by simp) = 0 :=
  (eq_deRhamMap _ fun x ↦ by simp).symm

theorem deRhamMap_add {f f' : D →ₗ[L] D'} (hf : ∀ (g : G) (x : D), f (g • x) = g • f x)
    (hf' : ∀ (g : G) (x : D), f' (g • x) = g • f' x) :
    M.deRhamMap M' (f + f') (fun g x ↦ by simp [hf, hf']) =
      M.deRhamMap M' f hf + M.deRhamMap M' f' hf' :=
  (eq_deRhamMap _ fun x ↦ by
    rw [LinearMap.add_apply, SemilinearTensor.tmul_add, map_add,
      comparison_tmul_deRhamMap (M := M) (M' := M') hf,
      comparison_tmul_deRhamMap (M := M) (M' := M') hf', LinearMap.baseChange_add,
      LinearMap.add_apply]).symm

/-- The de Rham map is compatible with the scalars from `F`, when `L → Ω` and `K → Ω` are maps of
`F`-algebras. -/
theorem deRhamMap_smul [Algebra F K] [Algebra F Ω] [IsScalarTower F L Ω] [IsScalarTower F K Ω]
    [Module F D'] [IsScalarTower F L D'] [Module F E'] [IsScalarTower F K E'] (a : F)
    {f : D →ₗ[L] D'} (hf : ∀ (g : G) (x : D), f (g • x) = g • f x) :
    M.deRhamMap M' (a • f) (fun g x ↦ by
      -- `G` fixes the image of `F` in `L`, since it fixes the image of `K` in `Ω`.
      have : SMulCommClass G K Ω := .symm _ _ _
      have : SMulCommClass G F L := TauCeti.MulSemiringAction.smulCommClass_of_forall_apply_eq
        F L K Ω (φ := (· • ·)) (fun g b ↦ smul_algebraMap (R := K) g b) fun g l ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_distrib_smul,
            smul_one]
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, ← algebraMap_smul L a (f x),
        smul_distrib_smul g, smul_algebraMap g a, algebraMap_smul]) =
      a • M.deRhamMap M' f hf :=
  (eq_deRhamMap _ fun x ↦ by
    -- Move `a` across the tensor product, from `D'` to the coefficient `1 : Ω`.
    have h (y : D') : SemilinearTensor.tmul L (1 : Ω) (a • y) =
        algebraMap F Ω a • SemilinearTensor.tmul L 1 y := by
      rw [← algebraMap_smul L a y, SemilinearTensor.tmul_smul, algebraMap_smul,
        ← SemilinearTensor.smul_tmul_left, ← SemilinearTensor.smul_tmul_left]
      simp [Algebra.smul_def]
    -- Turn `a` into a scalar of `K` so that it passes through the base change.
    rw [LinearMap.smul_apply, h, map_smul, comparison_tmul_deRhamMap (M := M) (M' := M') hf,
      ← algebraMap_smul K a (M.deRhamMap M' f hf), LinearMap.baseChange_smul,
      LinearMap.smul_apply]
    simp only [algebraMap_smul]).symm

variable [SMulCommClass G F L] [Module F D'] [IsScalarTower F L D']

namespace Hom

/-- The de Rham component of a morphism is the de Rham map of its `(φ, N, G)`-component. -/
theorem dR_eq_deRhamMap (φ : Hom M M') :
    φ.dR = M.deRhamMap M' φ.pst (PhiNGModule.mem_homSubmodule_iff.1 φ.pst_mem).2.2 :=
  eq_deRhamMap _ φ.comparison_tmul

/-- The morphism with a given `(φ, N, G)`-component `f`, whose de Rham map preserves the
filtrations. -/
noncomputable def ofPst (f : D →ₗ[L] D') (hf : f ∈ M.pst.homSubmodule M'.pst)
    (hfil : ∀ i, M.fil i ≤
      (M'.fil i).comap (M.deRhamMap M' f (PhiNGModule.mem_homSubmodule_iff.1 hf).2.2)) :
    Hom M M' where
  pst := f
  pst_mem := hf
  dR := M.deRhamMap M' f (PhiNGModule.mem_homSubmodule_iff.1 hf).2.2
  fil_le_comap := hfil
  comparison_tmul := comparison_tmul_deRhamMap (PhiNGModule.mem_homSubmodule_iff.1 hf).2.2

variable (f : D →ₗ[L] D') (hf : f ∈ M.pst.homSubmodule M'.pst)
  (hfil : ∀ i, M.fil i ≤
    (M'.fil i).comap (M.deRhamMap M' f (PhiNGModule.mem_homSubmodule_iff.1 hf).2.2))

@[simp]
theorem ofPst_pst : (ofPst f hf hfil).pst = f :=
  (rfl)

@[simp]
theorem ofPst_dR :
    (ofPst f hf hfil).dR = M.deRhamMap M' f (PhiNGModule.mem_homSubmodule_iff.1 hf).2.2 :=
  (rfl)

/-- A morphism `f` of `(φ, N, G)`-modules is the `(φ, N, G)`-component of a morphism of filtered
`(φ, N, G)`-modules exactly when its de Rham map preserves the filtrations. -/
theorem exists_pst_eq_iff :
    (∃ φ : Hom M M', φ.pst = f) ↔ ∀ i, M.fil i ≤
      (M'.fil i).comap (M.deRhamMap M' f (PhiNGModule.mem_homSubmodule_iff.1 hf).2.2) := by
  refine ⟨?_, fun hfil ↦ ⟨ofPst f hf hfil, rfl⟩⟩
  rintro ⟨φ, rfl⟩
  rw [← dR_eq_deRhamMap]
  exact φ.fil_le_comap

end Hom

variable [Module F D] [IsScalarTower F L D]

namespace Iso

/-- The isomorphism with a given `(φ, N, G)`-component `e`, whose de Rham map carries the
filtration of the source onto that of the target. -/
noncomputable def ofPst (e : D ≃ₗ[L] D') (he : (e : D →ₗ[L] D') ∈ M.pst.homSubmodule M'.pst)
    (hfil : ∀ i, (M.fil i).map
      (M.deRhamMap M' e (PhiNGModule.mem_homSubmodule_iff.1 he).2.2) = M'.fil i) :
    Iso M M' where
  hom := Hom.ofPst e he fun i ↦ Submodule.map_le_iff_le_comap.1 (hfil i).le
  inv := Hom.ofPst e.symm (PhiNGModule.symm_mem_homSubmodule he) fun i ↦ by
    rw [← hfil i, ← Submodule.map_le_iff_le_comap, ← Submodule.map_comp,
      deRhamMap_comp_eq_id _ _ e.symm_comp, Submodule.map_id]
  inv_comp_hom := Hom.pst_injective <| by
    rw [Hom.comp_pst, Hom.ofPst_pst, Hom.ofPst_pst, Hom.id_pst, e.symm_comp]
  hom_comp_inv := Hom.pst_injective <| by
    rw [Hom.comp_pst, Hom.ofPst_pst, Hom.ofPst_pst, Hom.id_pst, e.comp_symm]

variable (e : D ≃ₗ[L] D') (he : (e : D →ₗ[L] D') ∈ M.pst.homSubmodule M'.pst)
  (hfil : ∀ i, (M.fil i).map
    (M.deRhamMap M' e (PhiNGModule.mem_homSubmodule_iff.1 he).2.2) = M'.fil i)

@[simp]
theorem ofPst_hom : (ofPst e he hfil).hom =
    Hom.ofPst e he fun i ↦ Submodule.map_le_iff_le_comap.1 (hfil i).le :=
  (rfl)

@[simp]
theorem ofPst_inv : (ofPst e he hfil).inv =
    Hom.ofPst e.symm (PhiNGModule.symm_mem_homSubmodule he) fun i ↦ by
      rw [← hfil i, ← Submodule.map_le_iff_le_comap, ← Submodule.map_comp,
        deRhamMap_comp_eq_id _ _ e.symm_comp, Submodule.map_id] :=
  (rfl)

@[simp]
theorem pstEquiv_ofPst : (ofPst e he hfil).pstEquiv = e :=
  LinearEquiv.toLinearMap_injective (by rw [coe_pstEquiv, ofPst_hom, Hom.ofPst_pst])

/-- The de Rham component of `TauCeti.FilteredPhiNGModule.Iso.ofPst e` is the de Rham map of `e`. -/
theorem coe_dREquiv_ofPst : ((ofPst e he hfil).dREquiv : E →ₗ[K] E') =
    M.deRhamMap M' e (PhiNGModule.mem_homSubmodule_iff.1 he).2.2 :=
  (rfl)

end Iso

variable (M M') in
/-- **The isomorphism criterion.** Two filtered `(φ, N, G)`-modules are isomorphic exactly when
there is an isomorphism of their `(φ, N, G)`-modules whose de Rham map carries the filtration of
the first onto that of the second. -/
theorem nonempty_iso_iff :
    Nonempty (Iso M M') ↔
      ∃ (e : D ≃ₗ[L] D') (he : (e : D →ₗ[L] D') ∈ M.pst.homSubmodule M'.pst),
        ∀ i, (M.fil i).map (M.deRhamMap M' e (PhiNGModule.mem_homSubmodule_iff.1 he).2.2) =
          M'.fil i := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.pstEquiv, e.hom.pst_mem, fun i ↦ ?_⟩,
    fun ⟨e, he, hfil⟩ ↦ ⟨Iso.ofPst e he hfil⟩⟩
  simpa only [Hom.dR_eq_deRhamMap, Iso.coe_pstEquiv] using e.map_fil i

variable (M)

/-- The **action of the endomorphisms of `D_pst` on the de Rham component**: an endomorphism `f`
of the `(φ, N, G)`-module `D_pst` acts on `D_dR` by its de Rham map, obtained by transporting
`Ω ⊗ f` through the comparison isomorphism and descending along `K → Ω`. -/
noncomputable def deRhamEnd : M.pst.endSubalgebra →+* Module.End K E where
  toFun f := M.deRhamMap M f (PhiNGModule.mem_endSubalgebra_iff.1 f.property).2.2
  map_zero' := deRhamMap_zero M M
  map_add' f f' := deRhamMap_add (PhiNGModule.mem_endSubalgebra_iff.1 f.property).2.2
    (PhiNGModule.mem_endSubalgebra_iff.1 f'.property).2.2
  map_one' := deRhamMap_id M
  map_mul' f f' := deRhamMap_comp (PhiNGModule.mem_endSubalgebra_iff.1 f'.property).2.2
    (PhiNGModule.mem_endSubalgebra_iff.1 f.property).2.2

@[simp]
theorem deRhamEnd_apply (f : M.pst.endSubalgebra) :
    M.deRhamEnd f = M.deRhamMap M f (PhiNGModule.mem_endSubalgebra_iff.1 f.property).2.2 :=
  (rfl)

/-- The **action of `Aut(D_pst)` on the de Rham component**: an automorphism `u` of the
`(φ, N, G)`-module `D_pst`, a unit of its endomorphism algebra, acts on `D_dR` by its de Rham map
`TauCeti.FilteredPhiNGModule.deRhamEnd`. These are the `F`-points of the action of the automorphism
group of `D_pst` on the de Rham component of Betts–Stix. -/
noncomputable def deRhamAut : M.pst.endSubalgebraˣ →* (E ≃ₗ[K] E) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K E).toMonoidHom.comp
    (Units.map (M.deRhamEnd : M.pst.endSubalgebra →* Module.End K E))

@[simp]
theorem coe_deRhamAut (u : M.pst.endSubalgebraˣ) :
    (M.deRhamAut u : E →ₗ[K] E) = M.deRhamEnd u :=
  (rfl)

@[simp]
theorem deRhamAut_apply (u : M.pst.endSubalgebraˣ) (x : E) : M.deRhamAut u x = M.deRhamEnd u x :=
  (rfl)

@[simp]
theorem coe_deRhamAut_symm (u : M.pst.endSubalgebraˣ) :
    ((M.deRhamAut u).symm : E →ₗ[K] E) = M.deRhamEnd ↑u⁻¹ :=
  (rfl)

@[simp]
theorem deRhamAut_symm_apply (u : M.pst.endSubalgebraˣ) (x : E) :
    (M.deRhamAut u).symm x = M.deRhamEnd ↑u⁻¹ x :=
  (rfl)

/-- On submodules of the de Rham component, the action of `u⁻¹` undoes the action of `u`. -/
theorem map_deRhamAut_inv_map_deRhamAut (u : M.pst.endSubalgebraˣ) (S : Submodule K E) :
    (S.map (M.deRhamAut u : E →ₗ[K] E)).map (M.deRhamAut u⁻¹ : E →ₗ[K] E) = S := by
  have h : M.deRhamEnd ↑u⁻¹ ∘ₗ M.deRhamEnd u = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, Units.inv_mul, map_one, Module.End.one_eq_id]
  rw [coe_deRhamAut, coe_deRhamAut, ← Submodule.map_comp, h, Submodule.map_id]

section Retwist

variable {Φ₁ : ℤ → Submodule K E} {hΦ₁ : Antitone Φ₁} {hex₁ : ⨆ i, Φ₁ i = ⊤}
  {hsep₁ : ⨅ i, Φ₁ i = ⊥} {Φ₂ : ℤ → Submodule K E} {hΦ₂ : Antitone Φ₂} {hex₂ : ⨆ i, Φ₂ i = ⊤}
  {hsep₂ : ⨅ i, Φ₂ i = ⊥}

/-- The morphism of retwists `M(Φ₁) → M(Φ₂)` whose `(φ, N, G)`-component is an endomorphism `f` of
`D_pst` whose action on the de Rham component carries `Φ₁` into `Φ₂`. -/
noncomputable def retwistHom (f : M.pst.endSubalgebra)
    (hf : ∀ i, (Φ₁ i).map (M.deRhamEnd f) ≤ Φ₂ i) :
    Hom (M.retwist Φ₁ hΦ₁ hex₁ hsep₁) (M.retwist Φ₂ hΦ₂ hex₂ hsep₂) :=
  Hom.ofPst f
    (PhiNGModule.mem_homSubmodule_iff.2 (PhiNGModule.mem_endSubalgebra_iff.1 f.property)) fun i ↦ by
    rw [deRhamMap_retwist, ← Submodule.map_le_iff_le_comap, ← deRhamEnd_apply]
    exact hf i

@[simp]
theorem retwistHom_pst (f : M.pst.endSubalgebra)
    (hf : ∀ i, (Φ₁ i).map (M.deRhamEnd f) ≤ Φ₂ i) :
    (M.retwistHom (hΦ₁ := hΦ₁) (hex₁ := hex₁) (hsep₁ := hsep₁) (hΦ₂ := hΦ₂) (hex₂ := hex₂)
      (hsep₂ := hsep₂) f hf).pst = f :=
  (rfl)

@[simp]
theorem retwistHom_dR (f : M.pst.endSubalgebra)
    (hf : ∀ i, (Φ₁ i).map (M.deRhamEnd f) ≤ Φ₂ i) :
    (M.retwistHom (hΦ₁ := hΦ₁) (hex₁ := hex₁) (hsep₁ := hsep₁) (hΦ₂ := hΦ₂) (hex₂ := hex₂)
      (hsep₂ := hsep₂) f hf).dR = M.deRhamEnd f := by
  rw [retwistHom, Hom.ofPst_dR, deRhamMap_retwist, deRhamEnd_apply]

/-- The isomorphism of retwists `M(Φ₁) ≅ M(Φ₂)` given by an automorphism `u` of `D_pst` whose
action on the de Rham component carries `Φ₁` onto `Φ₂`. -/
noncomputable def retwistIso (u : M.pst.endSubalgebraˣ)
    (hu : ∀ i, (Φ₁ i).map (M.deRhamAut u : E →ₗ[K] E) = Φ₂ i) :
    Iso (M.retwist Φ₁ hΦ₁ hex₁ hsep₁) (M.retwist Φ₂ hΦ₂ hex₂ hsep₂) :=
  Iso.ofPst (M.pst.linearEquivOfUnit u) (M.pst.linearEquivOfUnit_mem_homSubmodule u) fun i ↦ by
    simpa only [retwist_fil, deRhamMap_retwist, PhiNGModule.coe_linearEquivOfUnit,
      coe_deRhamAut, deRhamEnd_apply] using hu i

@[simp]
theorem retwistIso_hom (u : M.pst.endSubalgebraˣ)
    (hu : ∀ i, (Φ₁ i).map (M.deRhamAut u : E →ₗ[K] E) = Φ₂ i) :
    (M.retwistIso (hΦ₁ := hΦ₁) (hex₁ := hex₁) (hsep₁ := hsep₁) (hΦ₂ := hΦ₂) (hex₂ := hex₂)
      (hsep₂ := hsep₂) u hu).hom = M.retwistHom u fun i ↦ by rw [← hu, coe_deRhamAut] :=
  Hom.ext (PhiNGModule.coe_linearEquivOfUnit _ u)

@[simp]
theorem retwistIso_inv (u : M.pst.endSubalgebraˣ)
    (hu : ∀ i, (Φ₁ i).map (M.deRhamAut u : E →ₗ[K] E) = Φ₂ i) :
    (M.retwistIso (hΦ₁ := hΦ₁) (hex₁ := hex₁) (hsep₁ := hsep₁) (hΦ₂ := hΦ₂) (hex₂ := hex₂)
      (hsep₂ := hsep₂) u hu).inv = M.retwistHom ↑u⁻¹ fun i ↦ by
        rw [← hu, ← coe_deRhamAut, map_deRhamAut_inv_map_deRhamAut] :=
  Hom.ext (PhiNGModule.coe_linearEquivOfUnit_symm _ u)

variable (Φ₁ hΦ₁ hex₁ hsep₁ Φ₂ hΦ₂ hex₂ hsep₂) in
/-- **The orbit criterion.** Two retwists `M(Φ₁)` and `M(Φ₂)` are isomorphic exactly when some
automorphism of the `(φ, N, G)`-module `D_pst` carries `Φ₁` to `Φ₂` through its action on the de
Rham component. -/
theorem nonempty_iso_retwist_iff :
    Nonempty (Iso (M.retwist Φ₁ hΦ₁ hex₁ hsep₁) (M.retwist Φ₂ hΦ₂ hex₂ hsep₂)) ↔
      ∃ u : M.pst.endSubalgebraˣ, ∀ i, (Φ₁ i).map (M.deRhamAut u : E →ₗ[K] E) = Φ₂ i := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨M.retwistIso u hu⟩⟩
  obtain ⟨e, he, hfil⟩ := (nonempty_iso_iff _ _).1 h
  rw [retwist_pst, retwist_pst] at he
  refine ⟨M.pst.unitOfLinearEquiv e he, fun i ↦ ?_⟩
  simpa only [retwist_fil, deRhamMap_retwist, coe_deRhamAut, deRhamEnd_apply,
    PhiNGModule.coe_unitOfLinearEquiv] using hfil i

end Retwist

end DeRham

end FilteredPhiNGModule

end TauCeti
