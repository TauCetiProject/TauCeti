/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplex
public import TauCeti.RingTheory.Connection.DeRham

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.LinearAlgebra.ExteriorAlgebra.ModuleValued

/-!
# The filtered de Rham cochain complex of a module with connection

Let `d : A → Ω` be a derivation of a commutative `R`-algebra `A`, let `D` be an exterior derivative
on `⋀Ω` extending it, and let `∇` be an integrable connection on an `A`-module `M` with a
descending filtration `F` satisfying Griffiths transversality. This file assembles the forms
`F (-n) ⊗ ⋀ⁿΩ` of degree `n` and the exterior derivative `d∇` of `∇` into a `ℤ`-indexed cochain
complex of `R`-modules, `TauCeti.ModuleConnection.filteredDeRhamComplex`, which is zero in negative
degrees. For the constant filtration `F j = M` it is the de Rham complex `M ⊗ ⋀•Ω` of `(M, ∇)`.

Let `g : A → B` be a ring homomorphism compatible with the algebra maps from `R`, let
`φ : Ω → Ω'` be a `g`-semilinear map of one-forms whose induced map of forms intertwines the
exterior derivatives, and let `f : M → Q` be a `g`-semilinear map horizontal along `φ` that carries
`F j` into `F' j`. Then `m ⊗ ξ ↦ f m ⊗ φ ξ` is a morphism of filtered de Rham complexes,
`TauCeti.ModuleConnection.filteredDeRhamComplexMap`, and this assignment respects identities and
composition.

These are the complexes of the coefficient mapping fibre of a filtered Frobenius module with
connection over a smooth affine base `S = Spec B` with Frobenius lift `σ` on the weak completion
`B†` (Asakura–Miyatani). Its de Rham side `A_H` is the filtered de Rham complex of the algebraic
realization `H_dR` over `B_K`, its rigid side `B_H` the unfiltered de Rham complex of the
overconvergent realization `H_rig` over `B†_K`, and the map `1 - Φ : A_H → B_H` is the difference of
the morphisms induced by the horizontal comparison map `H_dR → H_rig`, semilinear over
`B_K → B†_K`, and by its composite with the horizontal Frobenius structure `Φ`, semilinear over
`σ`. The fibre of that map is then available through `CochainComplex.mappingCocone`.

## Main definitions

* `TauCeti.filteredForms R Ω F n`: the `R`-submodule of `M ⊗ ⋀Ω` spanned by the forms of degree
  `n` with coefficients in `F (-n)`, and `⊥` for `n < 0`.
* `TauCeti.ModuleConnection.filteredDeRhamComplex`: the filtered de Rham complex, with terms
  `filteredForms R Ω F n` and differential `d∇`.
* `TauCeti.ModuleConnection.filteredDeRhamComplexMap`: the morphism of filtered de Rham complexes
  induced by a filtered semilinear horizontal map.

## Main results

* `TauCeti.ModuleConnection.extDeriv_mem_filteredForms`: `d∇` maps `filteredForms R Ω F n` into
  `filteredForms R Ω F (n + 1)` for a descending filtration satisfying Griffiths transversality.
* `TauCeti.ModuleConnection.isZero_filteredDeRhamComplex_X_of_neg`: the filtered de Rham complex
  is zero in negative degrees; it is `CochainComplex.IsStrictlyGE 0`.
* `TauCeti.ModuleConnection.filteredDeRhamComplexMap_id`,
  `TauCeti.ModuleConnection.filteredDeRhamComplexMap_comp`: functoriality of the induced morphisms.

## References

* M. Asakura and K. Miyatani, *Milnor K-theory, F-isocrystals and syntomic regulators*,
  arXiv:2007.14255, Definition 2.4 and (2.2).
* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970),
  (1.0) and (1.2).
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti

section FilteredForms

variable {R A Ω M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

variable (R Ω) in
/-- The forms of degree `n` with coefficients in `F (-n)`: the image of `F (-n) ⊗ ⋀ⁿΩ` in
`M ⊗ ⋀Ω`, as an `R`-submodule, and `⊥` when `n < 0`. These are the terms of the filtered de Rham
complex `TauCeti.ModuleConnection.filteredDeRhamComplex`. -/
def filteredForms (F : ℤ → Submodule A M) (n : ℤ) : Submodule R (M ⊗[A] ExteriorAlgebra A Ω) :=
  if 0 ≤ n then
    (LinearMap.range
      (TensorProduct.map (F (-n)).subtype (⋀[A]^n.toNat Ω).subtype)).restrictScalars R
  else ⊥

/-- In a natural degree `n`, the filtered forms are the image of `F (-n) ⊗ ⋀ⁿΩ`. -/
@[simp]
theorem mem_filteredForms_natCast_iff {F : ℤ → Submodule A M} {n : ℕ}
    {x : M ⊗[A] ExteriorAlgebra A Ω} :
    x ∈ filteredForms R Ω F n ↔
      x ∈ LinearMap.range (TensorProduct.map (F (-n)).subtype (⋀[A]^n Ω).subtype) := by
  simp [filteredForms]

/-- For the constant filtration `F j = M`, the filtered forms of a natural degree `n` are all the
forms `M ⊗ ⋀ⁿΩ` of degree `n`. -/
theorem mem_filteredForms_top_natCast_iff {n : ℕ} {x : M ⊗[A] ExteriorAlgebra A Ω} :
    x ∈ filteredForms R Ω (fun _ ↦ (⊤ : Submodule A M)) n ↔
      x ∈ LinearMap.range ((⋀[A]^n Ω).subtype.lTensor M) := by
  rw [mem_filteredForms_natCast_iff, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (LinearMap.rTensor_surjective _ fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩))]

/-- In negative degrees there are no filtered forms. -/
theorem filteredForms_of_neg (F : ℤ → Submodule A M) {n : ℤ} (hn : n < 0) :
    filteredForms R Ω F n = ⊥ := by
  simp [filteredForms, not_le.mpr hn]

/-- `filteredForms` is monotone in the filtration `F`. -/
theorem filteredForms_mono {F F' : ℤ → Submodule A M} (h : ∀ j, F j ≤ F' j) (n : ℤ) :
    filteredForms R Ω F n ≤ filteredForms R Ω F' n := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    intro x hx
    rw [mem_filteredForms_natCast_iff] at hx ⊢
    obtain ⟨t, rfl⟩ := hx
    refine ⟨TensorProduct.map (Submodule.inclusion (h (-n))) LinearMap.id t, ?_⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, Submodule.subtype_comp_inclusion,
      LinearMap.comp_id]
  · rw [filteredForms_of_neg F (lt_of_not_ge hn), filteredForms_of_neg F' (lt_of_not_ge hn)]

/-- For semilinear maps `f` of coefficients carrying `F j` into `F' j` and `φ` of one-forms, the
map `m ⊗ ξ ↦ f m ⊗ semilinearMap φ ξ` carries filtered forms of degree `n` to filtered forms of
degree `n`. -/
theorem map_semilinearMapLinear_mem_filteredForms {B Ω' Q : Type*} [CommRing B] [Algebra R B]
    [AddCommGroup Ω'] [Module B Ω'] [AddCommGroup Q] [Module B Q] [Module R Q]
    [IsScalarTower R B Q] {g : A →+* B} {F : ℤ → Submodule A M} {F' : ℤ → Submodule B Q}
    {f : M →ₛₗ[g] Q} (φ : Ω →ₛₗ[g] Ω') (hfF : ∀ j, ∀ m ∈ F j, f m ∈ F' j) {n : ℤ}
    {x : M ⊗[A] ExteriorAlgebra A Ω} (hx : x ∈ filteredForms R Ω F n) :
    TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ) x ∈ filteredForms R Ω' F' n := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [filteredForms_of_neg F hn, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  · lift n to ℕ using hn
    rw [mem_filteredForms_natCast_iff] at hx ⊢
    exact ExteriorAlgebra.map_semilinearMapLinear_mem_range φ
      (fun m ↦ ⟨⟨f m, hfF _ m m.property⟩, rfl⟩) hx

end FilteredForms

namespace ModuleConnection

variable {R A Ω M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}

/-- For a descending (antitone) filtration satisfying Griffiths transversality, the exterior
derivative of a connection maps the filtered forms of degree `n` into the filtered forms of degree
`n + 1`, for every `n : ℤ`. -/
theorem extDeriv_mem_filteredForms (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    {F : ℤ → Submodule A M} (hF : Antitone F) (hcF : c.IsGriffithsTransversal F) {n : ℤ}
    {x : M ⊗[A] ExteriorAlgebra A Ω} (hx : x ∈ filteredForms R Ω F n) :
    c.extDeriv hD x ∈ filteredForms R Ω F (n + 1) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [filteredForms_of_neg F hn, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  · lift n to ℕ using hn
    rw [mem_filteredForms_natCast_iff] at hx
    rw [← Nat.cast_succ, mem_filteredForms_natCast_iff, Nat.cast_succ]
    exact extDeriv_mem_range_map_of_isGriffithsTransversal c hD hF hcF hx

/-- The **filtered de Rham complex** of an integrable connection `∇` on `M` with a Griffiths
transversal descending filtration `F`: the cochain complex of `R`-modules whose term in degree `n`
is the image of `F (-n) ⊗ ⋀ⁿΩ` in `M ⊗ ⋀Ω` (`TauCeti.filteredForms`), zero for `n < 0`, with
differential the exterior derivative `d∇`. -/
@[expose]
noncomputable def filteredDeRhamComplex (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (hc : c.IsIntegrable hD) {F : ℤ → Submodule A M} (hF : Antitone F)
    (hcF : c.IsGriffithsTransversal F) : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (filteredForms R Ω F n))
    (fun _ ↦ ModuleCat.ofHom
      ((c.extDeriv hD).restrict fun _ hx ↦ extDeriv_mem_filteredForms c hD hF hcF hx))
    (fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| hc.extDeriv_extDeriv x)

variable (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (hc : c.IsIntegrable hD)
  {F : ℤ → Submodule A M} (hF : Antitone F) (hcF : c.IsGriffithsTransversal F)

/-- The term of degree `n` of the filtered de Rham complex is `filteredForms R Ω F n`. -/
@[simp]
theorem filteredDeRhamComplex_X (n : ℤ) :
    (c.filteredDeRhamComplex hD hc hF hcF).X n = ModuleCat.of R (filteredForms R Ω F n) :=
  (rfl)

/-- The differential of the filtered de Rham complex is the exterior derivative `d∇`. -/
@[simp]
theorem filteredDeRhamComplex_d_apply (n : ℤ) (x : (c.filteredDeRhamComplex hD hc hF hcF).X n) :
    (((c.filteredDeRhamComplex hD hc hF hcF).d n (n + 1)).hom x).val = c.extDeriv hD x.val := by
  simp only [filteredDeRhamComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
  -- `LinearMap.restrict_apply` does not fire because `x` is typed as an element of the term of
  -- the complex rather than of `filteredForms R Ω F n`; the two sides agree by definition of
  -- `LinearMap.restrict`.
  rfl

/-- The filtered de Rham complex is zero in negative degrees. -/
theorem isZero_filteredDeRhamComplex_X_of_neg {n : ℤ} (hn : n < 0) :
    Limits.IsZero ((c.filteredDeRhamComplex hD hc hF hcF).X n) := by
  have : Subsingleton (filteredForms R Ω F n) := by
    rw [filteredForms_of_neg F hn]
    infer_instance
  rw [filteredDeRhamComplex_X]
  exact ModuleCat.isZero_of_subsingleton _

/-- The filtered de Rham complex is strictly supported in nonnegative degrees. -/
instance : (c.filteredDeRhamComplex hD hc hF hcF).IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff _ 0).2 fun _ hn ↦
    isZero_filteredDeRhamComplex_X_of_neg c hD hc hF hcF hn

section Map

variable {R : Type*} {A B Ω Ω' M Q : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]
  [AddCommGroup Ω'] [Module B Ω'] [Module R Ω'] [IsScalarTower R B Ω']
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
  {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}
  {d' : Derivation R B Ω'} {D' : ExteriorAlgebra B Ω' →ₗ[R] ExteriorAlgebra B Ω'}
  {g : A →+* B}

/-- A semilinear horizontal map `f : M → Q` along `φ : Ω → Ω'`, over a ring homomorphism
`g : A → B` compatible with the algebra maps from `R`, that carries `F j` into `F' j` induces the
morphism of filtered de Rham complexes `m ⊗ ξ ↦ f m ⊗ semilinearMap φ ξ`. The hypothesis `hφD`
says that the induced map of forms intertwines the exterior derivatives. -/
noncomputable def filteredDeRhamComplexMap {c : ModuleConnection d M}
    {c' : ModuleConnection d' Q} (hD : d.IsExtDeriv D) (hD' : d'.IsExtDeriv D')
    (hc : c.IsIntegrable hD) (hc' : c'.IsIntegrable hD') {F : ℤ → Submodule A M}
    {F' : ℤ → Submodule B Q} (hF : Antitone F) (hF' : Antitone F')
    (hcF : c.IsGriffithsTransversal F) (hcF' : c'.IsGriffithsTransversal F')
    (hg : g.comp (algebraMap R A) = algebraMap R B) {φ : Ω →ₛₗ[g] Ω'} {f : M →ₛₗ[g] Q}
    (hf : c.IsSemilinearHorizontal c' φ f)
    (hφD : ∀ ξ, D' (ExteriorAlgebra.semilinearMap φ ξ) = ExteriorAlgebra.semilinearMap φ (D ξ))
    (hfF : ∀ j, ∀ m ∈ F j, f m ∈ F' j) :
    c.filteredDeRhamComplex hD hc hF hcF ⟶ c'.filteredDeRhamComplex hD' hc' hF' hcF' :=
  CochainComplex.ofHom
    (fun _ ↦ ModuleCat.ofHom
      (((TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ)).restrictScalarsₛₗ
        fun a ↦ RingHom.congr_fun hg a).restrict fun _ hx ↦ by
          rw [LinearMap.coe_restrictScalarsₛₗ]
          exact map_semilinearMapLinear_mem_filteredForms φ hfF hx))
    (fun _ ↦ by
      ext x : 2
      simp only [filteredDeRhamComplex, CochainComplex.of_d]
      -- After unfolding the differentials, both sides are `Subtype.val` of restrictions of
      -- `d∇` and of the map of forms, which `map_extDeriv` relates once the map of forms in it
      -- is rewritten to its `R`-linear form.
      have h := hf.map_extDeriv hD hD' hφD x.val
      rw [← LinearMap.coe_restrictScalarsₛₗ (σ := g) (τ := RingHom.id R)
        (fun a ↦ RingHom.congr_fun hg a)
        (TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ))] at h
      exact Subtype.ext h)

variable {c : ModuleConnection d M} {c' : ModuleConnection d' Q} (hD : d.IsExtDeriv D)
  (hD' : d'.IsExtDeriv D') (hc : c.IsIntegrable hD) (hc' : c'.IsIntegrable hD')
  {F : ℤ → Submodule A M} {F' : ℤ → Submodule B Q} (hF : Antitone F) (hF' : Antitone F')
  (hcF : c.IsGriffithsTransversal F) (hcF' : c'.IsGriffithsTransversal F')

/-- The morphism of filtered de Rham complexes induced by `f` and `φ` is
`m ⊗ ξ ↦ f m ⊗ semilinearMap φ ξ` in every degree. -/
@[simp]
theorem filteredDeRhamComplexMap_f_apply (hg : g.comp (algebraMap R A) = algebraMap R B)
    {φ : Ω →ₛₗ[g] Ω'} {f : M →ₛₗ[g] Q} (hf : c.IsSemilinearHorizontal c' φ f)
    (hφD : ∀ ξ, D' (ExteriorAlgebra.semilinearMap φ ξ) = ExteriorAlgebra.semilinearMap φ (D ξ))
    (hfF : ∀ j, ∀ m ∈ F j, f m ∈ F' j) (n : ℤ) (x : (c.filteredDeRhamComplex hD hc hF hcF).X n) :
    (((filteredDeRhamComplexMap hD hD' hc hc' hF hF' hcF hcF' hg hf hφD hfF).f n).hom x).val =
      TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ) x.val :=
  LinearMap.restrictScalarsₛₗ_apply _ _ x.val

/-- The identity of `M` induces the identity of its filtered de Rham complex. -/
@[simp]
theorem filteredDeRhamComplexMap_id :
    filteredDeRhamComplexMap hD hD hc hc hF hF hcF hcF (RingHom.id_comp _)
      ((isSemilinearHorizontal_id_iff c c LinearMap.id).mpr (isHorizontal_id c)) (by simp)
      (fun _ _ hm ↦ hm) = 𝟙 _ := by
  ext n x : 3
  refine Subtype.ext
    ((filteredDeRhamComplexMap_f_apply hD hD hc hc hF hF hcF hcF _ _ _ _ n x).trans ?_)
  simp

/-- The morphisms of filtered de Rham complexes induced by semilinear horizontal maps compose. -/
@[reassoc (attr := simp)]
theorem filteredDeRhamComplexMap_comp {C Ω'' P : Type u} [CommRing C] [Algebra R C]
    [AddCommGroup Ω''] [Module C Ω''] [Module R Ω''] [IsScalarTower R C Ω'']
    [AddCommGroup P] [Module C P] [Module R P] [IsScalarTower R C P]
    {d'' : Derivation R C Ω''} {D'' : ExteriorAlgebra C Ω'' →ₗ[R] ExteriorAlgebra C Ω''}
    {c'' : ModuleConnection d'' P} (hD'' : d''.IsExtDeriv D'') (hc'' : c''.IsIntegrable hD'')
    {F'' : ℤ → Submodule C P} (hF'' : Antitone F'') (hcF'' : c''.IsGriffithsTransversal F'')
    {g' : B →+* C} {g'' : A →+* C} [RingHomCompTriple g g' g'']
    (hg : g.comp (algebraMap R A) = algebraMap R B)
    (hg' : g'.comp (algebraMap R B) = algebraMap R C)
    {φ : Ω →ₛₗ[g] Ω'} {f : M →ₛₗ[g] Q} {φ' : Ω' →ₛₗ[g'] Ω''} {f' : Q →ₛₗ[g'] P}
    (hf : c.IsSemilinearHorizontal c' φ f) (hf' : c'.IsSemilinearHorizontal c'' φ' f')
    (hφD : ∀ ξ, D' (ExteriorAlgebra.semilinearMap φ ξ) = ExteriorAlgebra.semilinearMap φ (D ξ))
    (hφD' : ∀ ξ,
      D'' (ExteriorAlgebra.semilinearMap φ' ξ) = ExteriorAlgebra.semilinearMap φ' (D' ξ))
    (hfF : ∀ j, ∀ m ∈ F j, f m ∈ F' j) (hfF' : ∀ j, ∀ m ∈ F' j, f' m ∈ F'' j) :
    filteredDeRhamComplexMap hD hD' hc hc' hF hF' hcF hcF' hg hf hφD hfF ≫
        filteredDeRhamComplexMap hD' hD'' hc' hc'' hF' hF'' hcF' hcF'' hg' hf' hφD' hfF' =
      filteredDeRhamComplexMap hD hD'' hc hc'' hF hF'' hcF hcF''
        (by rw [← RingHomCompTriple.comp_eq (σ₁₂ := g) (σ₂₃ := g'), RingHom.comp_assoc, hg, hg'])
        (hf'.comp hf)
        (fun ξ ↦ by
          rw [ExteriorAlgebra.semilinearMap_comp_apply, hφD', hφD,
            ExteriorAlgebra.semilinearMap_comp_apply])
        (fun j m hm ↦ hfF' j _ (hfF j m hm)) := by
  ext n x : 3
  refine Subtype.ext ?_
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    filteredDeRhamComplexMap_f_apply, filteredDeRhamComplexMap_f_apply,
    filteredDeRhamComplexMap_f_apply, TensorProduct.map_map,
    ExteriorAlgebra.semilinearMapLinear_comp]

/-- The zero horizontal map induces the zero morphism of filtered de Rham complexes. -/
@[simp]
theorem filteredDeRhamComplexMap_zero (hg : g.comp (algebraMap R A) = algebraMap R B)
    {φ : Ω →ₛₗ[g] Ω'} (h0 : c.IsSemilinearHorizontal c' φ (0 : M →ₛₗ[g] Q))
    (hφD : ∀ ξ, D' (ExteriorAlgebra.semilinearMap φ ξ) = ExteriorAlgebra.semilinearMap φ (D ξ))
    (h0F : ∀ j, ∀ m ∈ F j, (0 : M →ₛₗ[g] Q) m ∈ F' j) :
    filteredDeRhamComplexMap hD hD' hc hc' hF hF' hcF hcF' hg h0 hφD h0F = 0 := by
  ext n x : 3
  refine Subtype.ext ?_
  rw [filteredDeRhamComplexMap_f_apply, TensorProduct.map_zero_left, LinearMap.zero_apply]
  rfl

/-- The morphism of filtered de Rham complexes is additive in the horizontal map `f`. -/
theorem filteredDeRhamComplexMap_add (hg : g.comp (algebraMap R A) = algebraMap R B)
    {φ : Ω →ₛₗ[g] Ω'} {f₁ f₂ : M →ₛₗ[g] Q}
    (hf₁ : c.IsSemilinearHorizontal c' φ f₁) (hf₂ : c.IsSemilinearHorizontal c' φ f₂)
    (hadd : c.IsSemilinearHorizontal c' φ (f₁ + f₂))
    (hφD : ∀ ξ, D' (ExteriorAlgebra.semilinearMap φ ξ) = ExteriorAlgebra.semilinearMap φ (D ξ))
    (hf₁F : ∀ j, ∀ m ∈ F j, f₁ m ∈ F' j) (hf₂F : ∀ j, ∀ m ∈ F j, f₂ m ∈ F' j)
    (haddF : ∀ j, ∀ m ∈ F j, (f₁ + f₂) m ∈ F' j) :
    filteredDeRhamComplexMap hD hD' hc hc' hF hF' hcF hcF' hg hadd hφD haddF =
      filteredDeRhamComplexMap hD hD' hc hc' hF hF' hcF hcF' hg hf₁ hφD hf₁F +
        filteredDeRhamComplexMap hD hD' hc hc' hF hF' hcF hcF' hg hf₂ hφD hf₂F := by
  ext n x : 3
  refine Subtype.ext ?_
  rw [filteredDeRhamComplexMap_f_apply, TensorProduct.map_add_left, LinearMap.add_apply,
    ← filteredDeRhamComplexMap_f_apply hD hD' hc hc' hF hF' hcF hcF' hg hf₁ hφD hf₁F,
    ← filteredDeRhamComplexMap_f_apply hD hD' hc hc' hF hF' hcF hcF' hg hf₂ hφD hf₂F]
  rfl

end Map

end ModuleConnection

end TauCeti
