/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.OfModule
public import TauCeti.RingTheory.CompositionSeries.Semisimplification.Charpoly
import Mathlib.Algebra.Algebra.Pi
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# The semisimplification of a representation

For a finite-dimensional representation `ρ` of a monoid `G` on `V` over a field `k`, the
semisimplification `V^ss` is the direct sum of the Jordan-Hölder factors of `V`, the
semisimplification `TauCeti.semisimplification k[G] ρ.asModule` of the `k[G]`-module attached to
`ρ`. This file equips it with its representation `ρ.semisimplification` of `G`, through
`Representation.ofModule'`, and records its basic properties: it is semisimple, it is equivalent to
`ρ` exactly when `ρ` is semisimple, and every `g ∈ G` has the same characteristic polynomial, trace
and determinant on `V^ss` as on `V`.

## Main declarations

* `Representation.semisimplification ρ`: the representation of `G` on `V^ss`.
* `Representation.isSemisimpleRepresentation_semisimplification`: `V^ss` is semisimple.
* `Representation.nonempty_equiv_semisimplification_iff`: `V^ss ≅ V` exactly when `ρ` is
  semisimple.
* `Representation.finrank_semisimplification`: `V^ss` has the dimension of `V`.
* `Representation.charpoly_semisimplification_apply`,
  `Representation.trace_semisimplification_apply`, `Representation.char_semisimplification`,
  `Representation.det_semisimplification_apply`: `V^ss` and `V` have the same characteristic
  polynomials, traces, characters and determinants.
* `Representation.nonempty_equiv_semisimplification_semisimplification`: `(V^ss)^ss ≅ V^ss`.
* `Representation.nonempty_equiv_semisimplification_of_equiv`: equivalent representations have
  equivalent semisimplifications.
* `Representation.nonempty_equiv_semisimplification_comp`: `(ρ.semisimplification).comp φ ≅
  (ρ.comp φ).semisimplification` for every `φ : MulAut G`.
* `Representation.nonempty_equiv_semisimplification_prod_of_exact`: for a short exact sequence
  `0 → U → V → X → 0` of representations, `V^ss ≅ U^ss ⊕ X^ss`.
* `Subrepresentation.nonempty_equiv_semisimplification_prod_quotient`: for a subrepresentation
  `W` of `V`, `V^ss ≅ W^ss ⊕ (V/W)^ss`.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V)

/-- The **semisimplification** of a finite-dimensional representation: the representation of `G`
on the direct sum `V^ss` of the Jordan-Hölder factors of `V`, read off the `k[G]`-module
semisimplification of `ρ.asModule`. -/
noncomputable def semisimplification :
    Representation k G (TauCeti.semisimplification k[G] ρ.asModule) :=
  ofModule' (TauCeti.semisimplification k[G] ρ.asModule)

theorem semisimplification_def :
    ρ.semisimplification = ofModule' (TauCeti.semisimplification k[G] ρ.asModule) :=
  (rfl)

/-- A group element acts on `V^ss` through the corresponding basis element of `k[G]`. -/
@[simp]
theorem semisimplification_apply (g : G) (x : TauCeti.semisimplification k[G] ρ.asModule) :
    ρ.semisimplification g x = MonoidAlgebra.single g (1 : k) • x :=
  TauCeti.Representation.ofModule'_apply _ g x

/-- The action of `g` on `V^ss` is the action of the basis element `MonoidAlgebra.of k G g` of
`k[G]` on the module semisimplification, as a `k`-linear map. This links `ρ.semisimplification` to
the module-level API of `TauCeti.semisimplification`. -/
theorem semisimplification_apply_eq_lsmul (g : G) :
    ρ.semisimplification g =
      Algebra.lsmul k k (TauCeti.semisimplification k[G] ρ.asModule) (MonoidAlgebra.of k G g) := by
  ext x
  rw [semisimplification_apply, Algebra.lsmul_coe, MonoidAlgebra.of_apply]

/-- The `k[G]`-module attached to `ρ.semisimplification` is the semisimplification of the module
attached to `ρ`. -/
noncomputable def semisimplificationAsModuleEquiv :
    ρ.semisimplification.asModule ≃ₗ[k[G]] TauCeti.semisimplification k[G] ρ.asModule :=
  TauCeti.Representation.ofModule'AsModuleEquiv _

/-- `Representation.semisimplificationAsModuleEquiv` is the identity map of the underlying type. -/
@[simp]
theorem semisimplificationAsModuleEquiv_apply (x : ρ.semisimplification.asModule) :
    ρ.semisimplificationAsModuleEquiv x = x :=
  TauCeti.Representation.ofModule'AsModuleEquiv_apply _ x

/-- The inverse of `Representation.semisimplificationAsModuleEquiv` is the identity map of the
underlying type. -/
@[simp]
theorem semisimplificationAsModuleEquiv_symm_apply
    (x : TauCeti.semisimplification k[G] ρ.asModule) :
    ρ.semisimplificationAsModuleEquiv.symm x = x :=
  (LinearEquiv.symm_apply_eq _).mpr (semisimplificationAsModuleEquiv_apply ..).symm

/-- **The semisimplification is semisimple.** -/
instance isSemisimpleRepresentation_semisimplification :
    ρ.semisimplification.IsSemisimpleRepresentation :=
  (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    (IsSemisimpleModule.congr ρ.semisimplificationAsModuleEquiv)

/-- **`V^ss ≅ V` exactly when `ρ` is semisimple.** -/
theorem nonempty_equiv_semisimplification_iff :
    Nonempty (ρ.semisimplification.Equiv ρ) ↔ ρ.IsSemisimpleRepresentation := by
  refine ⟨fun ⟨e⟩ ↦ e.toIntertwiningMap.isSemisimpleRepresentation_of_surjective
    e.toLinearEquiv.surjective, fun h ↦ ?_⟩
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp h
  obtain ⟨e⟩ := TauCeti.nonempty_linearEquiv_semisimplification_of_isSemisimpleModule
    (R := k[G]) (M := ρ.asModule)
  exact ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv
    (ρ.semisimplificationAsModuleEquiv ≪≫ₗ e)⟩

/-- **The semisimplification has the characteristic polynomials of `ρ`**: every `g ∈ G` has the
same characteristic polynomial on `V^ss` as on `V`. -/
@[simp]
theorem charpoly_semisimplification_apply (g : G) :
    (ρ.semisimplification g).charpoly = (ρ g).charpoly := by
  rw [semisimplification_apply_eq_lsmul, ← charpoly_lsmul_asModule_of ρ g,
    TauCeti.charpoly_lsmul_semisimplification]

/-- Semisimplification preserves the dimension of the representation space. -/
@[simp]
theorem finrank_semisimplification :
    Module.finrank k (TauCeti.semisimplification k[G] ρ.asModule) = Module.finrank k V := by
  simpa only [LinearMap.charpoly_natDegree] using
    congrArg Polynomial.natDegree (ρ.charpoly_semisimplification_apply 1)

/-- The semisimplification has the traces of `ρ`. -/
@[simp]
theorem trace_semisimplification_apply (g : G) :
    LinearMap.trace k _ (ρ.semisimplification g) = LinearMap.trace k _ (ρ g) :=
  LinearMap.trace_eq_of_charpoly_eq (ρ.charpoly_semisimplification_apply g)

/-- The semisimplification has the character of `ρ`. -/
@[simp]
theorem char_semisimplification : ρ.semisimplification.character = ρ.character :=
  funext ρ.trace_semisimplification_apply

/-- The semisimplification has the determinants of `ρ`. -/
@[simp]
theorem det_semisimplification_apply (g : G) :
    LinearMap.det (ρ.semisimplification g) = LinearMap.det (ρ g) :=
  LinearMap.det_eq_of_charpoly_eq (ρ.charpoly_semisimplification_apply g)

/-- **The semisimplification is idempotent**: `(V^ss)^ss ≅ V^ss`. -/
theorem nonempty_equiv_semisimplification_semisimplification :
    Nonempty (ρ.semisimplification.semisimplification.Equiv ρ.semisimplification) :=
  ρ.semisimplification.nonempty_equiv_semisimplification_iff.mpr inferInstance

variable {ρ}

/-- An irreducible representation is equivalent to its semisimplification. -/
theorem nonempty_equiv_semisimplification_of_isIrreducible [ρ.IsIrreducible] :
    Nonempty (ρ.semisimplification.Equiv ρ) :=
  ρ.nonempty_equiv_semisimplification_iff.mpr inferInstance

section Exact

variable {U X : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  {σ : Representation k G U} {τ : Representation k G X}

/-- **Equivalent representations have equivalent semisimplifications.** -/
theorem nonempty_equiv_semisimplification_of_equiv (e : ρ.Equiv σ) :
    Nonempty (ρ.semisimplification.Equiv σ.semisimplification) :=
  let ⟨f⟩ := TauCeti.nonempty_linearEquiv_semisimplification_of_linearEquiv
    (TauCeti.Representation.asModuleLinearEquivOfEquiv e)
  ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv
    (ρ.semisimplificationAsModuleEquiv ≪≫ₗ f ≪≫ₗ σ.semisimplificationAsModuleEquiv.symm)⟩

/-- **Semisimplification is additive in short exact sequences of representations**: for
intertwining maps `f : U → V` injective and `g : V → X` surjective with `range f = ker g`,
`V^ss ≅ U^ss ⊕ X^ss`. -/
theorem nonempty_equiv_semisimplification_prod_of_exact (f : IntertwiningMap σ ρ)
    (g : IntertwiningMap ρ τ) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    Nonempty (ρ.semisimplification.Equiv (σ.semisimplification.prod τ.semisimplification)) :=
  let ⟨e⟩ := TauCeti.nonempty_linearEquiv_semisimplification_prod_of_exact
    (IntertwiningMap.equivLinearMapAsModule σ ρ f) (IntertwiningMap.equivLinearMapAsModule ρ τ g)
    hf hg hfg
  ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv
    (ρ.semisimplificationAsModuleEquiv ≪≫ₗ e ≪≫ₗ
      (LinearEquiv.prodCongr σ.semisimplificationAsModuleEquiv.symm
        τ.semisimplificationAsModuleEquiv.symm ≪≫ₗ
        (σ.semisimplification.prodAsModuleEquiv τ.semisimplification).symm))⟩

end Exact

section Comp

private theorem mapDomainRingHom_algebraMap (f : G →* G) (c : k) :
    MonoidAlgebra.mapDomainRingHom k f (algebraMap k k[G] c) = algebraMap k k[G] c := by
  simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coe_algebraMap]

private theorem mapDomainRingHom_single (f : G →* G) (g : G) (c : k) :
    MonoidAlgebra.mapDomainRingHom k f (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (f g) c := by
  simp [MonoidAlgebra.mapDomainRingHom_apply]

private noncomputable def mapSeriesFactorSub
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k[G] M₁]
    [AddCommGroup M₂] [Module k[G] M₂]
    {σ : k[G] →+* k[G]} [RingHomSurjective σ]
    (f : M₁ →ₛₗ[σ] M₂) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule k[G] M₁)) (i : Fin s.length) :
    ↥(s i.succ) →ₛₗ[σ]
      ↥((TauCeti.mapCompositionSeriesOfInjective f hf s)
        (i.cast (TauCeti.mapCompositionSeriesOfInjective_length f hf s).symm).succ) :=
  (f.comp (s i.succ).subtype).codRestrict _ fun x ↦ by
    rw [TauCeti.mapCompositionSeriesOfInjective_apply]
    exact Submodule.mem_map_of_mem x.property

@[simp]
private theorem coe_mapSeriesFactorSub_apply
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k[G] M₁]
    [AddCommGroup M₂] [Module k[G] M₂]
    {σ : k[G] →+* k[G]} [RingHomSurjective σ]
    (f : M₁ →ₛₗ[σ] M₂) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule k[G] M₁)) (i : Fin s.length)
    (x : ↥(s i.succ)) :
    (mapSeriesFactorSub f hf s i x : M₂) = f x.val :=
  rfl

private theorem map_mem_mapCompositionSeries_castSucc_iff
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k[G] M₁]
    [AddCommGroup M₂] [Module k[G] M₂]
    {σ : k[G] →+* k[G]} [RingHomSurjective σ]
    (f : M₁ →ₛₗ[σ] M₂) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule k[G] M₁)) (i : Fin s.length) (x : M₁) :
    f x ∈ (TauCeti.mapCompositionSeriesOfInjective f hf s)
        (i.cast (TauCeti.mapCompositionSeriesOfInjective_length f hf s).symm).castSucc ↔
      x ∈ s i.castSucc := by
  rw [TauCeti.mapCompositionSeriesOfInjective_apply, Submodule.mem_map]
  exact ⟨fun ⟨d, hd, hfd⟩ ↦ hf hfd ▸ hd, fun hx ↦ ⟨x, hx, rfl⟩⟩

private noncomputable def mapSeriesFactorSemilinear
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k[G] M₁]
    [AddCommGroup M₂] [Module k[G] M₂]
    {σ : k[G] →+* k[G]} [RingHomSurjective σ]
    (f : M₁ →ₛₗ[σ] M₂) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule k[G] M₁)) (i : Fin s.length) :
    let t := TauCeti.mapCompositionSeriesOfInjective f hf s
    let j : Fin t.length := i.cast (TauCeti.mapCompositionSeriesOfInjective_length f hf s).symm
    (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) →ₛₗ[σ]
      (↥(t j.succ) ⧸ Submodule.comap (t j.succ).subtype (t j.castSucc)) :=
  (Submodule.comap (s i.succ).subtype (s i.castSucc)).mapQ _ (mapSeriesFactorSub f hf s i)
    fun x hx ↦ by
      rw [Submodule.mem_comap] at hx
      simpa only [Submodule.mem_comap, Submodule.coe_subtype, coe_mapSeriesFactorSub_apply] using
        (map_mem_mapCompositionSeries_castSucc_iff f hf s i x.val).mpr hx

private theorem mapSeriesFactorSemilinear_bijective
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k[G] M₁]
    [AddCommGroup M₂] [Module k[G] M₂]
    {σ : k[G] →+* k[G]} [RingHomSurjective σ]
    (f : M₁ →ₛₗ[σ] M₂) (hf : Function.Bijective f)
    (s : CompositionSeries (Submodule k[G] M₁)) (i : Fin s.length) :
    Function.Bijective (mapSeriesFactorSemilinear f hf.1 s i) := by
  let t := TauCeti.mapCompositionSeriesOfInjective f hf.1 s
  let j : Fin t.length := i.cast (TauCeti.mapCompositionSeriesOfInjective_length f hf.1 s).symm
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x₀, rfl⟩ := (Submodule.comap (s i.succ).subtype (s i.castSucc)).mkQ_surjective x
    obtain ⟨y₀, rfl⟩ := (Submodule.comap (s i.succ).subtype (s i.castSucc)).mkQ_surjective y
    have h' : (Submodule.comap (t j.succ).subtype (t j.castSucc)).mkQ
        (mapSeriesFactorSub f hf.1 s i x₀) =
        (Submodule.comap (t j.succ).subtype (t j.castSucc)).mkQ
        (mapSeriesFactorSub f hf.1 s i y₀) := by
      simpa only [mapSeriesFactorSemilinear, Submodule.mkQ_apply, Submodule.mapQ_apply] using h
    simp only [Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.coe_subtype, ← map_sub, coe_mapSeriesFactorSub_apply] at h' ⊢
    exact (map_mem_mapCompositionSeries_castSucc_iff f hf.1 s i (x₀.val - y₀.val)).mp h'
  · obtain ⟨y₀, rfl⟩ := (Submodule.comap (t j.succ).subtype (t j.castSucc)).mkQ_surjective y
    have hj : j.succ.cast
        (congrArg (· + 1) (TauCeti.mapCompositionSeriesOfInjective_length f hf.1 s)) = i.succ :=
      Fin.ext rfl
    have hy₀ : y₀.val ∈ (s i.succ).map f := by
      simpa only [t, j, TauCeti.mapCompositionSeriesOfInjective_apply, hj] using y₀.property
    obtain ⟨x₀, hx₀, hfx₀⟩ := Submodule.mem_map.mp hy₀
    refine ⟨(Submodule.comap (s i.succ).subtype (s i.castSucc)).mkQ ⟨x₀, hx₀⟩, ?_⟩
    exact congrArg (Submodule.comap (t j.succ).subtype (t j.castSucc)).mkQ (Subtype.ext hfx₀)

private noncomputable def mapSeriesFactorLinearEquiv
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k[G] M₁] [Module k M₁] [IsScalarTower k k[G] M₁]
    [AddCommGroup M₂] [Module k[G] M₂] [Module k M₂] [IsScalarTower k k[G] M₂]
    {σ : k[G] →+* k[G]} [RingHomSurjective σ]
    (hσk : ∀ c : k, σ (algebraMap k k[G] c) = algebraMap k k[G] c)
    (f : M₁ →ₛₗ[σ] M₂) (hf : Function.Bijective f)
    (s : CompositionSeries (Submodule k[G] M₁)) (i : Fin s.length) :
    let t := TauCeti.mapCompositionSeriesOfInjective f hf.1 s
    let j : Fin t.length := i.cast (TauCeti.mapCompositionSeriesOfInjective_length f hf.1 s).symm
    (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) ≃ₗ[k]
      (↥(t j.succ) ⧸ Submodule.comap (t j.succ).subtype (t j.castSucc)) :=
  let q := mapSeriesFactorSemilinear f hf.1 s i
  LinearEquiv.ofBijective
    { toFun := q
      map_add' := q.map_add
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul k[G] c x, q.map_smulₛₗ, hσk c, algebraMap_smul k[G] c (q x)] }
    (mapSeriesFactorSemilinear_bijective f hf s i)

private theorem seriesSemisimplification_piCongr_smul
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k[G] M₁] [Module k M₁] [IsScalarTower k k[G] M₁]
    [AddCommGroup M₂] [Module k[G] M₂] [Module k M₂] [IsScalarTower k k[G] M₂]
    {σ : k[G] →+* k[G]} [RingHomSurjective σ]
    (hσk : ∀ c : k, σ (algebraMap k k[G] c) = algebraMap k k[G] c)
    (f : M₁ →ₛₗ[σ] M₂) (hf : Function.Bijective f)
    (s : CompositionSeries (Submodule k[G] M₁))
    (a : k[G]) (x : TauCeti.seriesSemisimplification s) :
    let t := TauCeti.mapCompositionSeriesOfInjective f hf.1 s
    let hlen : t.length = s.length := TauCeti.mapCompositionSeriesOfInjective_length f hf.1 s
    let ψ (i : Fin s.length) := mapSeriesFactorLinearEquiv hσk f hf s i
    let F (j : Fin t.length) := ↥(t j.succ) ⧸ Submodule.comap (t j.succ).subtype (t j.castSucc)
    let Ψ : TauCeti.seriesSemisimplification s ≃ₗ[k] TauCeti.seriesSemisimplification t :=
      (LinearEquiv.piCongrRight ψ).trans (LinearEquiv.piCongrLeft' k F (finCongr hlen)).symm
    Ψ (a • x) = σ a • Ψ x := by
  intro t hlen ψ F Ψ
  let eL := LinearEquiv.piCongrLeft' k F (finCongr hlen)
  apply eL.injective
  have he1 : eL (Ψ (a • x)) = LinearEquiv.piCongrRight ψ (a • x) := eL.apply_symm_apply _
  have he2 : eL (σ a • Ψ x) = σ a • LinearEquiv.piCongrRight ψ x := by
    ext i
    have hx : Ψ x ((finCongr hlen).symm i) = ψ i (x i) :=
      congrFun (eL.apply_symm_apply (LinearEquiv.piCongrRight ψ x)) i
    rw [LinearEquiv.piCongrLeft'_apply, Pi.smul_apply, hx]
    rfl
  rw [he1, he2]
  ext i
  exact (mapSeriesFactorSemilinear f hf.1 s i).map_smulₛₗ a (x i)

/-- **Pullback commutes with semisimplification.** For any automorphism `φ : MulAut G` and
finite-dimensional representation `ρ`, `(ρ.semisimplification).comp φ` is equivalent to
`(ρ.comp φ).semisimplification`. -/
theorem nonempty_equiv_semisimplification_comp (ρ : Representation k G V) (φ : MulAut G) :
    Nonempty (Representation.Equiv (ρ.semisimplification.comp φ.toMonoidHom)
      (Representation.semisimplification (ρ.comp φ.toMonoidHom))) := by
  let σ : k[G] →+* k[G] := MonoidAlgebra.mapDomainRingHom k φ.toMonoidHom
  have : RingHomSurjective σ :=
    ⟨fun y ↦ by simpa [σ] using MonoidAlgebra.mapDomain_surjective φ.surjective y⟩
  let ρφ : Representation k G V := ρ.comp φ.toMonoidHom
  let f := Representation.compAsModuleSemilinear φ.toMonoidHom ρ
  have hf_bij : Function.Bijective f := Representation.compAsModuleSemilinear_bijective _ _
  -- Step 1: Choose a composition series `s` of `ρφ.asModule` and push it forward along `f`.
  obtain ⟨s, hs_bot, hs_top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian
    k[G] ρφ.asModule
  let t := TauCeti.mapCompositionSeriesOfInjective f hf_bij.1 s
  have ht_bot : t.head = ⊥ := by
    rw [TauCeti.head_mapCompositionSeriesOfInjective f hf_bij.1 s, hs_bot, Submodule.map_bot]
  have ht_top : t.last = ⊤ := by
    rw [TauCeti.last_mapCompositionSeriesOfInjective f hf_bij.1 s, hs_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf_bij.2]
  -- Step 2: Identify both semisimplifications with the direct sums of graded factors.
  obtain ⟨e₁⟩ := TauCeti.nonempty_linearEquiv_seriesSemisimplification s hs_bot hs_top
  obtain ⟨e₂⟩ := TauCeti.nonempty_linearEquiv_seriesSemisimplification t ht_bot ht_top
  -- Step 3: Assemble the factorwise `k`-linear equivalences and verify `G`-equivariance.
  let hlen : t.length = s.length := TauCeti.mapCompositionSeriesOfInjective_length f hf_bij.1 s
  let ψ (i : Fin s.length) :=
    mapSeriesFactorLinearEquiv (mapDomainRingHom_algebraMap φ.toMonoidHom) f hf_bij s i
  let F (j : Fin t.length) := ↥(t j.succ) ⧸ Submodule.comap (t j.succ).subtype (t j.castSucc)
  let Ψ : TauCeti.seriesSemisimplification s ≃ₗ[k] TauCeti.seriesSemisimplification t :=
    (LinearEquiv.piCongrRight ψ).trans (LinearEquiv.piCongrLeft' k F (finCongr hlen)).symm
  let Φ : TauCeti.semisimplification k[G] ρφ.asModule ≃ₗ[k]
      TauCeti.semisimplification k[G] ρ.asModule :=
    (e₁.symm.restrictScalars k).trans (Ψ.trans (e₂.restrictScalars k))
  refine ⟨(Representation.Equiv.mk Φ fun g ↦ ?_).symm⟩
  ext x
  simp only [Φ, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, semisimplification_apply, LinearMap.comp_apply]
  have h1 := e₁.symm.map_smul (MonoidAlgebra.single g (1 : k)) x
  have h2 := e₂.map_smul (MonoidAlgebra.single (φ g) (1 : k)) (Ψ (e₁.symm x))
  have hsmul := seriesSemisimplification_piCongr_smul (mapDomainRingHom_algebraMap φ.toMonoidHom)
    f hf_bij s (MonoidAlgebra.single g (1 : k)) (e₁.symm x)
  rw [mapDomainRingHom_single, MulEquiv.coe_toMonoidHom] at hsmul
  rw [h1]
  exact (congrArg e₂ hsmul).trans h2

end Comp

end Representation

namespace Subrepresentation

open Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k G V}

/-- **`V^ss ≅ W^ss ⊕ (V/W)^ss`** for a subrepresentation `W` of `V`. -/
theorem nonempty_equiv_semisimplification_prod_quotient (W : Subrepresentation ρ) :
    Nonempty (ρ.semisimplification.Equiv
      (W.toRepresentation.semisimplification.prod W.quotient.semisimplification)) :=
  nonempty_equiv_semisimplification_prod_of_exact W.subtype
    ⟨W.toSubmodule.mkQ, fun g ↦ by ext; rfl⟩ W.subtype_injective W.toSubmodule.mkQ_surjective
    (by rw [coe_subtype]; exact LinearMap.exact_subtype_mkQ W.toSubmodule)

end Subrepresentation
