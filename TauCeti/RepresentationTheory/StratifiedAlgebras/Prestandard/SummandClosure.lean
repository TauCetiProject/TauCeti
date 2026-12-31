/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.Algebra.Module.Trace.Projective
import TauCeti.Algebra.Module.Trace.Quotient
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.Biproducts
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Chains
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Summand closure of standard-filtered modules

For a prestandard stratification over a left Artinian ring and any lower set `s` of simple labels,
the subcategory `𝓕(Δ_s)` of modules admitting a finite flag by `{Δ(i) | i ∈ s}` is closed under
direct summands (retracts). We also record that every finitely generated projective module admits
a finite standard flag.

The proof adapts Dlab–Ringel (1992), Lemma 1.4, to arbitrary finite preorders without passing to a
linear extension. Peeling off one maximal stratum `C` of `s` at a time, the trace `T_C(M)` of the
projectives in `C` is a finite direct sum of standards from `C` (since first extensions within a
stratum vanish) and the quotient `M / T_C(M)` is filtered by `s \ C`. Functoriality of the trace
and Krull–Schmidt uniqueness for indecomposable finite-length standards then transfer both pieces
to any direct summand.

## References

* V. Dlab and C. M. Ringel, *The module theoretical approach to quasi-hereditary algebras*,
  London Mathematical Society Lecture Note Series **168** (1992), 200–224, Lemma 1.4, generalized
  from totally ordered finite-dimensional algebras to preorders over left Artinian rings.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits ZeroObject

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R]

section Helpers

/-- A retract of `M` induces a retract on the trace submodule of any family `P`. -/
private noncomputable def retractTraceFamily {ι : Type*} (P : ι → ModuleCat.{v} R)
    {N M : ModuleCat.{v} R} (r : Retract N M) :
    Retract (ModuleCat.of R (Module.traceFamily R (fun j ↦ ↥(P j)) N))
      (ModuleCat.of R (Module.traceFamily R (fun j ↦ ↥(P j)) M)) where
  i := ModuleCat.ofHom (r.i.hom.restrict fun _ hx ↦
    Module.map_traceFamily_le R (fun j ↦ ↥(P j)) N r.i.hom ⟨_, hx, rfl⟩)
  r := ModuleCat.ofHom (r.r.hom.restrict fun _ hx ↦
    Module.map_traceFamily_le R (fun j ↦ ↥(P j)) M r.r.hom ⟨_, hx, rfl⟩)
  retract := by
    apply ModuleCat.hom_ext
    ext ⟨x, hx⟩
    exact congrArg (fun f : N ⟶ N ↦ f.hom x) r.retract

/-- A retract of `M` induces a retract on the trace quotient by any family `P`. -/
private noncomputable def retractTraceQuotient {ι : Type*} (P : ι → ModuleCat.{v} R)
    {N M : ModuleCat.{v} R} (r : Retract N M) :
    Retract (Module.traceQuotient P N) (Module.traceQuotient P M) where
  i := Module.traceQuotientMap P r.i
  r := Module.traceQuotientMap P r.r
  retract := by rw [← Module.traceQuotientMap_comp, r.retract, Module.traceQuotientMap_id]

/-- An isomorphism `M ≅ N` induces an isomorphism on trace submodules. -/
private noncomputable def isoTraceFamily {ι : Type*} (P : ι → ModuleCat.{v} R)
    {M N : ModuleCat.{v} R} (e : M ≅ N) :
    ModuleCat.of R (Module.traceFamily R (fun j ↦ ↥(P j)) M) ≅
      ModuleCat.of R (Module.traceFamily R (fun j ↦ ↥(P j)) N) where
  hom := ModuleCat.ofHom (e.hom.hom.restrict fun _ hx ↦
    Module.map_traceFamily_le R (fun j ↦ ↥(P j)) M e.hom.hom ⟨_, hx, rfl⟩)
  inv := ModuleCat.ofHom (e.inv.hom.restrict fun _ hx ↦
    Module.map_traceFamily_le R (fun j ↦ ↥(P j)) N e.inv.hom ⟨_, hx, rfl⟩)
  hom_inv_id := by
    apply ModuleCat.hom_ext; ext ⟨x, _⟩
    exact congrArg (fun φ : M ⟶ M ↦ φ.hom x) e.hom_inv_id
  inv_hom_id := by
    apply ModuleCat.hom_ext; ext ⟨x, _⟩
    exact congrArg (fun φ : N ⟶ N ↦ φ.hom x) e.inv_hom_id

/-- An isomorphism `M ≅ N` induces an isomorphism on trace quotients. -/
private noncomputable def isoTraceQuotient {ι : Type*} (P : ι → ModuleCat.{v} R)
    {M N : ModuleCat.{v} R} (e : M ≅ N) :
    Module.traceQuotient P M ≅ Module.traceQuotient P N where
  hom := Module.traceQuotientMap P e.hom
  inv := Module.traceQuotientMap P e.inv
  hom_inv_id := by rw [← Module.traceQuotientMap_comp, e.hom_inv_id, Module.traceQuotientMap_id]
  inv_hom_id := by rw [← Module.traceQuotientMap_comp, e.inv_hom_id, Module.traceQuotientMap_id]

/-- For a family of projective modules, the trace family commutes with surjections. -/
private theorem map_traceFamily_of_surjective {ι : Type*} (P : ι → ModuleCat.{v} R)
    [∀ j, Module.Projective R (P j)] {M N : ModuleCat.{v} R} {p : M →ₗ[R] N}
    (hp : Function.Surjective p) :
    (Module.traceFamily R (fun j ↦ ↥(P j)) M).map p =
      Module.traceFamily R (fun j ↦ ↥(P j)) N := by
  rw [Module.traceFamily_def, Module.traceFamily_def, Submodule.map_iSup]
  exact iSup_congr fun j ↦ Module.map_trace_of_surjective hp

/-- If `U ≤ T ≤ M`, then `T.map U.mkQ` is isomorphic to `T / U`. -/
private noncomputable def mapMkQIsoQuot {M : ModuleCat.{v} R} {U T : Submodule R M} :
    ModuleCat.of R (T.map U.mkQ) ≅ ModuleCat.of R (T ⧸ U.comap T.subtype) := by
  let f : T →ₗ[R] T.map U.mkQ := (U.mkQ.comp T.subtype).codRestrict (T.map U.mkQ)
    (fun x ↦ ⟨x.val, x.property, rfl⟩)
  have hsurj : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : LinearMap.ker f = U.comap T.subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    exact Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero U)
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.quotKerEquivOfSurjective hsurj)).symm.toModuleIso

/-- If `0 → M₁ → M → M₃ → 0` is short exact and `U ≤ M₁`, then
`0 → M₁ / U → M / f(U) → M₃ → 0` is short exact. -/
private theorem shortExact_quot_of_shortExact {S : ShortComplex (ModuleCat.{v} R)}
    (hS : S.ShortExact) (U : Submodule R S.X₁) :
    ∃ (f' : ModuleCat.of R (S.X₁ ⧸ U) ⟶ ModuleCat.of R (S.X₂ ⧸ U.map S.f.hom))
      (g' : ModuleCat.of R (S.X₂ ⧸ U.map S.f.hom) ⟶ S.X₃)
      (w' : f' ≫ g' = 0),
      (ShortComplex.mk f' g' w').ShortExact := by
  let f' : ModuleCat.of R (S.X₁ ⧸ U) ⟶ ModuleCat.of R (S.X₂ ⧸ U.map S.f.hom) :=
    ModuleCat.ofHom (U.mapQ (U.map S.f.hom) S.f.hom (Submodule.le_comap_map _ _))
  have hker : U.map S.f.hom ≤ LinearMap.ker S.g.hom := by
    rintro _ ⟨x, _, rfl⟩
    have h0 := congrArg (fun φ : S.X₁ ⟶ S.X₃ ↦ φ.hom x) S.zero
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h0
    exact h0
  let g' : ModuleCat.of R (S.X₂ ⧸ U.map S.f.hom) ⟶ S.X₃ :=
    ModuleCat.ofHom ((U.map S.f.hom).liftQ S.g.hom hker)
  have hw' : f' ≫ g' = 0 := by
    apply ModuleCat.hom_ext
    ext x
    have h0 := congrArg (fun φ : S.X₁ ⟶ S.X₃ ↦ φ.hom x) S.zero
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h0
    exact h0
  refine ⟨f', g', hw', ?_⟩
  have hinj : Function.Injective f'.hom := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := U.mkQ_surjective q
    obtain ⟨y, hy, hyx⟩ : S.f.hom x ∈ U.map S.f.hom := by
      simpa [f', Submodule.Quotient.mk_eq_zero] using hq
    exact (Submodule.Quotient.mk_eq_zero U).mpr (hS.moduleCat_injective_f hyx ▸ hy)
  have hsurj : Function.Surjective g'.hom := fun z ↦
    let ⟨y, hy⟩ := hS.moduleCat_surjective_g z; ⟨(U.map S.f.hom).mkQ y, hy⟩
  let S' : ShortComplex (ModuleCat.{v} R) := ShortComplex.mk f' g' hw'
  have hex : S'.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro q hq
    obtain ⟨y, rfl⟩ := (U.map S.f.hom).mkQ_surjective q
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS.exact y hq
    exact ⟨U.mkQ x, congrArg (U.map S.f.hom).mkQ hx⟩
  exact ShortComplex.ShortExact.mk' hex
    ((ModuleCat.mono_iff_injective f').mpr hinj)
    ((ModuleCat.epi_iff_surjective g').mpr hsurj)

private theorem traceFamily_biprod_eq_range {ι : Type*} (P : ι → ModuleCat.{v} R)
    {A B : ModuleCat.{v} R}
    (hA : Module.traceFamily R (fun j ↦ ↥(P j)) A = ⊥)
    (hB : Module.traceFamily R (fun j ↦ ↥(P j)) B = ⊤) :
    Module.traceFamily R (fun j ↦ ↥(P j)) ↥(A ⊞ B) =
      LinearMap.range (biprod.inr : B ⟶ A ⊞ B).hom := by
  apply le_antisymm
  · rw [Module.traceFamily_le_iff]
    intro j f
    have hfst : (biprod.fst : A ⊞ B ⟶ A).hom.comp f = 0 := by
      rw [← LinearMap.range_eq_bot]
      exact le_bot_iff.mp ((Module.range_le_traceFamily R (fun j ↦ ↥(P j)) A j _).trans hA.le)
    rintro _ ⟨x, rfl⟩
    refine ⟨(biprod.snd : A ⊞ B ⟶ B).hom (f x), ?_⟩
    have h1 := congrArg (fun φ : A ⊞ B ⟶ A ⊞ B ↦ φ.hom (f x))
      (biprod.total : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (A ⊞ B))
    have h0 : (biprod.fst : A ⊞ B ⟶ A).hom (f x) = 0 := congrArg (fun φ ↦ φ x) hfst
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, h0, map_zero,
      zero_add] at h1
    exact h1
  · rw [← Submodule.map_top, ← hB]
    exact Module.map_traceFamily_le R (fun j ↦ ↥(P j)) B (biprod.inr : B ⟶ A ⊞ B).hom

/-- For a direct sum `A ⊞ B` where `traceFamily P A = ⊥` and `traceFamily P B = ⊤`,
the trace is isomorphic to `B` and the trace quotient is isomorphic to `A`. -/
private theorem traceFamily_biprod_of_bot_top {ι : Type*} (P : ι → ModuleCat.{v} R)
    {A B : ModuleCat.{v} R}
    (hA : Module.traceFamily R (fun j ↦ ↥(P j)) A = ⊥)
    (hB : Module.traceFamily R (fun j ↦ ↥(P j)) B = ⊤) :
    Nonempty (ModuleCat.of R (Module.traceFamily R (fun j ↦ ↥(P j)) ↥(A ⊞ B)) ≅ B) ∧
    Nonempty (Module.traceQuotient P (A ⊞ B) ≅ A) := by
  let T := Module.traceFamily R (fun j ↦ ↥(P j)) ↥(A ⊞ B)
  have hTeq : T = LinearMap.range (biprod.inr : B ⟶ A ⊞ B).hom :=
    traceFamily_biprod_eq_range P hA hB
  have hinj : Function.Injective (biprod.inr : B ⟶ A ⊞ B).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine ⟨⟨(LinearEquiv.ofEq _ _ hTeq).toModuleIso ≪≫
    (LinearEquiv.ofInjective _ hinj).symm.toModuleIso⟩, ?_⟩
  have hker : LinearMap.ker (biprod.fst : A ⊞ B ⟶ A).hom = T := by
    rw [hTeq]
    ext y
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    refine ⟨fun hy ↦ ⟨(biprod.snd : A ⊞ B ⟶ B).hom y, ?_⟩, ?_⟩
    · have h1 := congrArg (fun φ : A ⊞ B ⟶ A ⊞ B ↦ φ.hom y)
        (biprod.total : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (A ⊞ B))
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, hy, map_zero,
        zero_add] at h1
      exact h1
    · rintro ⟨b, rfl⟩
      change (biprod.inr ≫ biprod.fst : B ⟶ A).hom b = 0
      simp
  have hsurj : Function.Surjective (biprod.fst : A ⊞ B ⟶ A).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((biprod.fst : A ⊞ B ⟶ A).hom.quotKerEquivOfSurjective hsurj)).toModuleIso⟩

/-- Appending one object to a finite biproduct indexed by `Fin m`. -/
private noncomputable def biprodSnocIso {α : Type*} (F : α → ModuleCat.{v} R)
    {m : ℕ} (f : Fin m → α) (a : α) :
    (⨁ fun j : Fin m ↦ F (f j)) ⊞ F a ≅
      ⨁ fun j : Fin (m + 1) ↦ F (Fin.snoc (α := fun _ ↦ α) f a j) where
  hom := biprod.desc
    (biproduct.desc fun j ↦ eqToHom (by simp) ≫ biproduct.ι _ j.castSucc)
    (eqToHom (by simp) ≫ biproduct.ι _ (Fin.last m))
  inv := biproduct.desc fun j ↦
    Fin.lastCases (motive := fun j ↦
      F (Fin.snoc (α := fun _ ↦ α) f a j) ⟶ (⨁ fun i : Fin m ↦ F (f i)) ⊞ F a)
      (eqToHom (by simp) ≫ biprod.inr)
      (fun k ↦ eqToHom (by simp) ≫ biproduct.ι _ k ≫ biprod.inl) j
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biproduct.hom_ext'; intro j; simp
    · simp
  inv_hom_id := by
    apply biproduct.hom_ext'; intro j
    refine Fin.lastCases (motive := fun j ↦
      biproduct.ι (fun i : Fin (m + 1) ↦ F (Fin.snoc (α := fun _ ↦ α) f a i)) j ≫ _ =
      biproduct.ι (fun i : Fin (m + 1) ↦ F (Fin.snoc (α := fun _ ↦ α) f a i)) j)
      ?_ (fun k ↦ ?_) j <;> simp

/-- Closure of `hasFiniteFlag` under finite biproducts in `ModuleCat R`. -/
private theorem hasFiniteFlag_biproduct {P : ObjectProperty (ModuleCat.{v} R)}
    {ι : Type*} [Finite ι] (F : ι → ModuleCat.{v} R)
    (hF : ∀ j, (ExactStructure.abelian _).hasFiniteFlag P (F j)) :
    let := Fintype.ofFinite ι
    (ExactStructure.abelian _).hasFiniteFlag P (⨁ F) := by
  let := Fintype.ofFinite ι
  let Q := (ExactStructure.abelian (ModuleCat.{v} R)).hasFiniteFlag P
  have : Q.IsClosedUnderExtensions :=
    (ExactStructure.isExtensionClosed_abelian_iff _).mp
      ((ExactStructure.abelian _).isExtensionClosed_hasFiniteFlag P)
  have : Q.ContainsZero := ⟨0, isZero_zero _, Q.prop_of_isZero (isZero_zero _)⟩
  exact Q.prop_of_iso (biproduct.isoProduct F).symm (Q.prop_pi F hF)

variable {I : Type w} [Preorder I] {D : LabelledCovers.{u, v} R I}

/-- Auxiliary splitting of `X₂ / f(T₁)` for the step `k ∈ C`. -/
private theorem split_quot_step_mem
    (h : IsPrestandardlyStratified D) {s C : Set I}
    (hnoLe : ∀ j ∈ C, ∀ k ∈ s \ C, ¬ j ≤ k) (hnoLt : ∀ j ∈ C, ∀ k ∈ s, ¬ j < k)
    {S : ShortComplex (ModuleCat.{v} R)} (hSex : S.ShortExact)
    {k : I} (hkC : k ∈ C) (e₃ : S.X₃ ≅ standardQuotient D.P k)
    (hQ₁ : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (s \ C))
      (Module.traceQuotient (fun j : C ↦ D.P j.val) S.X₁)) :
    let P_C : C → ModuleCat.{v} R := fun j ↦ D.P j.val
    let U := (Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₁).map S.f.hom
    Nonempty (ModuleCat.of R (Module.traceFamily R (fun j : C ↦ ↥(D.P j.val))
        (ModuleCat.of R (S.X₂ ⧸ U))) ≅ S.X₃) ∧
    Nonempty (Module.traceQuotient P_C (ModuleCat.of R (S.X₂ ⧸ U)) ≅
      Module.traceQuotient P_C S.X₁) := by
  let := HasExt.standard (ModuleCat.{v} R)
  intro P_C U
  let T₁ := Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₁
  obtain ⟨_, g', _, hqex⟩ := shortExact_quot_of_shortExact hSex T₁
  have hsec_ex : ∃ sec : S.X₃ ⟶ ModuleCat.of R (S.X₂ ⧸ U), sec ≫ g' = 𝟙 S.X₃ := by
    refine hqex.extClass_eq_zero_iff_exists_section.mp ?_
    exact (extAddEquivOfIso e₃ (Iso.refl _) _).map_eq_zero_iff.mp
      (ext_eq_zero_of_hasFiniteFlag_standardObjects
        ((ExactStructure.abelian _).le_hasFiniteFlag _ _
          (standardObjects_standardQuotient D.P (Set.mem_singleton k))) hQ₁
        (fun i hi l y ↦ by
          obtain rfl := Set.mem_singleton_iff.mp hi
          exact by_contra fun hy ↦ hnoLt i hkC l.val l.property.1
            (h.lt_of_positive_ext_ne_zero hy)) _)
  obtain ⟨sec, hsec⟩ := hsec_ex
  let esplit : ModuleCat.of R (S.X₂ ⧸ U) ≅ Module.traceQuotient P_C S.X₁ ⊞ S.X₃ :=
    (ShortComplex.Splitting.ofExactOfSection _ hqex.exact sec hsec hqex.mono_f).isoBinaryBiproduct
  have hQ₁_bot : Module.traceFamily R (fun j : C ↦ ↥(D.P j.val))
      (Module.traceQuotient P_C S.X₁) = ⊥ := by
    rw [Module.traceFamily_eq_bot_iff_hom_eq_zero]
    intro j φ
    refine hQ₁.hom_eq_zero_of_tgt (fun Z hZ ψ ↦ ?_) φ
    obtain ⟨l, hl, ⟨eZ⟩⟩ := (standardObjects_iff D.P).mp hZ
    exact (cancel_mono eZ.hom).mp (by
      simpa using hom_standardQuotient_eq_zero D.P l j.val (hnoLe j.val j.property l hl)
        (ψ ≫ eZ.hom))
  have hX₃_top : Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₃ = ⊤ :=
    eq_top_iff.mpr fun x _ ↦
      let ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (standardQuotientπ D.P k ≫ e₃.inv)).mp
        inferInstance x
      Module.range_le_traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₃ ⟨k, hkC⟩
        (standardQuotientπ D.P k ≫ e₃.inv).hom ⟨y, hy⟩
  obtain ⟨⟨eTmid⟩, ⟨eQmid⟩⟩ := traceFamily_biprod_of_bot_top P_C hQ₁_bot hX₃_top
  exact ⟨⟨isoTraceFamily P_C esplit ≪≫ eTmid⟩, ⟨isoTraceQuotient P_C esplit ≪≫ eQmid⟩⟩

private noncomputable def isoComapMapOfInjective {M₁ M₂ : ModuleCat.{v} R} {f : M₁ ⟶ M₂}
    (hf : Function.Injective f.hom) {T₁ : Submodule R M₁} {T₂ : Submodule R M₂}
    (hUT : T₁.map f.hom ≤ T₂) :
    ModuleCat.of R ((T₁.map f.hom).comap T₂.subtype) ≅ ModuleCat.of R T₁ :=
  let g : T₁ →ₗ[R] (T₁.map f.hom).comap T₂.subtype :=
    ((f.hom.comp T₁.subtype).codRestrict T₂ fun x ↦ hUT ⟨x.val, x.property, rfl⟩).codRestrict
      _ fun x ↦ ⟨x.val, x.property, rfl⟩
  (LinearEquiv.ofBijective g
    ⟨fun _ _ hxy ↦ Subtype.ext (hf (congrArg (fun z ↦ z.val.val) hxy)),
     fun ⟨⟨_, _⟩, y, hy, hyx⟩ ↦ ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext hyx)⟩⟩).symm.toModuleIso

/-- Step `k ∈ C` of peeling a maximal stratum `C` off a lower set `s`. -/
private theorem traceFamily_and_traceQuotient_step_mem
    (h : IsPrestandardlyStratified D) {s C : Set I} (hCs : C ⊆ s)
    (hnoLe : ∀ j ∈ C, ∀ k ∈ s \ C, ¬ j ≤ k) (hnoLt : ∀ j ∈ C, ∀ k ∈ s, ¬ j < k)
    {S : ShortComplex (ModuleCat.{v} R)} (hSex : S.ShortExact)
    {m : ℕ} {f : Fin m → C} {k : I} (hkC : k ∈ C) (e₃ : S.X₃ ≅ standardQuotient D.P k)
    (eT : ModuleCat.of R (Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₁) ≅
      ⨁ fun a : Fin m ↦ standardQuotient D.P (f a).val)
    (hQ₁ : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (s \ C))
      (Module.traceQuotient (fun j : C ↦ D.P j.val) S.X₁)) :
    (∃ (m' : ℕ) (f' : Fin m' → C),
      Nonempty (ModuleCat.of R (Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₂) ≅
        ⨁ fun a : Fin m' ↦ standardQuotient D.P (f' a).val)) ∧
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (s \ C))
      (Module.traceQuotient (fun j : C ↦ D.P j.val) S.X₂) := by
  let := HasExt.standard (ModuleCat.{v} R)
  let P_C : C → ModuleCat.{v} R := fun j ↦ D.P j.val
  let T₁ := Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₁
  let T₂ := Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₂
  let U := T₁.map S.f.hom
  have hUT : U ≤ T₂ := Module.map_traceFamily_le R (fun j : C ↦ ↥(D.P j.val)) S.X₁ S.f.hom
  obtain ⟨⟨eTmid⟩, ⟨eQmid⟩⟩ := split_quot_step_mem h hnoLe hnoLt hSex hkC e₃ hQ₁
  have : ∀ j : C, Module.Projective R (P_C j) := fun j ↦ (D.cover j.val).projective
  have hmapT : T₂.map U.mkQ =
      Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) (ModuleCat.of R (S.X₂ ⧸ U)) :=
    map_traceFamily_of_surjective P_C (M := S.X₂) (N := ModuleCat.of R (S.X₂ ⧸ U))
      (p := U.mkQ) U.mkQ_surjective
  have eQ₂ : Module.traceQuotient P_C S.X₂ ≅ Module.traceQuotient P_C S.X₁ :=
    (Submodule.quotientQuotientEquivQuotient U T₂ hUT).symm.toModuleIso ≪≫
      (Submodule.quotEquivOfEq _ _ hmapT).toModuleIso ≪≫ eQmid
  let UinT₂ : Submodule R T₂ := U.comap T₂.subtype
  let eUinT₂ : ModuleCat.of R UinT₂ ≅ ModuleCat.of R T₁ :=
    isoComapMapOfInjective hSex.moduleCat_injective_f hUT
  let eT₂quot : ModuleCat.of R (T₂ ⧸ UinT₂) ≅ S.X₃ :=
    mapMkQIsoQuot.symm ≪≫ (LinearEquiv.ofEq _ _ hmapT).toModuleIso ≪≫ eTmid
  have hTseq := UinT₂.shortExact_quotientShortComplex
  have hTflag : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P C)
      (ModuleCat.of R UinT₂) :=
    ((ExactStructure.abelian _).hasFiniteFlag _).prop_of_iso (eT.symm ≪≫ eUinT₂.symm)
      (hasFiniteFlag_biproduct _ fun a ↦ (ExactStructure.abelian _).le_hasFiniteFlag _ _
        (standardObjects_standardQuotient D.P (f a).property))
  obtain ⟨secT, hsecT⟩ : ∃ secT : ModuleCat.of R (T₂ ⧸ UinT₂) ⟶ ModuleCat.of R T₂,
      secT ≫ UinT₂.quotientShortComplex.g = 𝟙 _ :=
    hTseq.extClass_eq_zero_iff_exists_section.mp
      ((extAddEquivOfIso (eT₂quot ≪≫ e₃) (Iso.refl _) _).map_eq_zero_iff.mp
        (ext_eq_zero_of_hasFiniteFlag_standardObjects
          ((ExactStructure.abelian _).le_hasFiniteFlag _ _
            (standardObjects_standardQuotient D.P (Set.mem_singleton k))) hTflag
          (fun i hi l y ↦ by
            obtain rfl := Set.mem_singleton_iff.mp hi
            exact by_contra fun hy ↦ hnoLt i hkC l.val (hCs l.property)
              (h.lt_of_positive_ext_ne_zero hy)) _))
  let hsp := ShortComplex.Splitting.ofExactOfSection _ hTseq.exact secT hsecT hTseq.mono_f
  refine ⟨⟨m + 1, Fin.snoc (α := fun _ ↦ C) f ⟨k, hkC⟩,
    ⟨hsp.isoBinaryBiproduct ≪≫ biprod.mapIso (eUinT₂ ≪≫ eT) (eT₂quot ≪≫ e₃) ≪≫
      biprodSnocIso (fun j : C ↦ standardQuotient D.P j.val) f ⟨k, hkC⟩⟩⟩,
    ((ExactStructure.abelian _).hasFiniteFlag _).prop_of_iso eQ₂.symm hQ₁⟩

/-- Step `k ∉ C` of peeling a maximal stratum `C` off a lower set `s`. -/
private theorem traceFamily_and_traceQuotient_step_notMem
    {s C : Set I} (hnoLe : ∀ j ∈ C, ∀ k ∈ s \ C, ¬ j ≤ k)
    {S : ShortComplex (ModuleCat.{v} R)} (hSex : S.ShortExact)
    {m : ℕ} {f : Fin m → C} {k : I} (hks : k ∈ s) (hkC : k ∉ C)
    (e₃ : S.X₃ ≅ standardQuotient D.P k)
    (eT : ModuleCat.of R (Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₁) ≅
      ⨁ fun a : Fin m ↦ standardQuotient D.P (f a).val)
    (hQ₁ : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (s \ C))
      (Module.traceQuotient (fun j : C ↦ D.P j.val) S.X₁)) :
    (∃ (m' : ℕ) (f' : Fin m' → C),
      Nonempty (ModuleCat.of R (Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₂) ≅
        ⨁ fun a : Fin m' ↦ standardQuotient D.P (f' a).val)) ∧
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (s \ C))
      (Module.traceQuotient (fun j : C ↦ D.P j.val) S.X₂) := by
  let T₁ := Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₁
  let T₂ := Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₂
  let U := T₁.map S.f.hom
  have hUT : U ≤ T₂ := Module.map_traceFamily_le R (fun j : C ↦ ↥(D.P j.val)) S.X₁ S.f.hom
  obtain ⟨_, _, _, hqex⟩ := shortExact_quot_of_shortExact hSex T₁
  have hTU : T₂ = U := by
    apply le_antisymm _ hUT
    rw [Module.traceFamily_le_iff]
    intro j φ
    have hcomp : ModuleCat.ofHom φ ≫ S.g = 0 := (cancel_mono e₃.hom).mp (by
      simpa using hom_standardQuotient_eq_zero D.P k j.val
        (hnoLe j.val j.property k ⟨hks, hkC⟩) (ModuleCat.ofHom φ ≫ S.g ≫ e₃.hom))
    have := hSex.mono_f
    obtain ⟨ψ, hψ⟩ := hSex.exact.lift' (ModuleCat.ofHom φ) hcomp
    rintro _ ⟨p, rfl⟩
    exact ⟨ψ.hom p, Module.range_le_traceFamily R (fun j : C ↦ ↥(D.P j.val)) S.X₁ j ψ.hom
      ⟨p, rfl⟩, congrArg (fun α : D.P j.val ⟶ S.X₂ ↦ α.hom p) hψ⟩
  have eT₂ : ModuleCat.of R T₂ ≅ ModuleCat.of R T₁ := by
    let g : T₁ →ₗ[R] T₂ :=
      (S.f.hom.comp T₁.subtype).codRestrict T₂ (fun x ↦ hUT ⟨x.val, x.property, rfl⟩)
    have hbij : Function.Bijective g :=
      ⟨fun x y hxy ↦ Subtype.ext (hSex.moduleCat_injective_f
        (congrArg (fun z : T₂ ↦ z.val) hxy)),
       fun ⟨y, hy⟩ ↦ let ⟨x, hx, hyx⟩ := hTU ▸ hy; ⟨⟨x, hx⟩, Subtype.ext hyx⟩⟩
    exact (LinearEquiv.ofBijective g hbij).symm.toModuleIso
  have hQ₂' : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (s \ C))
      (ModuleCat.of R (S.X₂ ⧸ U)) :=
    ((ExactStructure.abelian _).isExtensionClosed_hasFiniteFlag _).prop_X₂
      ((ExactStructure.abelian_conflation _).mpr hqex) hQ₁
      ((ExactStructure.abelian _).le_hasFiniteFlag _ _
        ((standardObjects_iff D.P).mpr ⟨k, ⟨hks, hkC⟩, ⟨e₃⟩⟩))
  exact ⟨⟨m, f, ⟨eT₂ ≪≫ eT⟩⟩,
    ((ExactStructure.abelian _).hasFiniteFlag _).prop_of_iso
      (Submodule.quotEquivOfEq _ _ hTU).symm.toModuleIso hQ₂'⟩

/-- Peeling a maximal stratum `C` off a lower set `s` splits any `Δ_s`-filtered module into
a finite direct sum of standards in `C` (the trace `T_C(M)`) and a `Δ_{s \ C}`-filtered quotient. -/
private theorem traceFamily_and_traceQuotient_of_maximal_stratum
    (h : IsPrestandardlyStratified D) {s C : Set I} (hCs : C ⊆ s)
    (hnoLe : ∀ j ∈ C, ∀ k ∈ s \ C, ¬ j ≤ k) (hnoLt : ∀ j ∈ C, ∀ k ∈ s, ¬ j < k)
    {M : ModuleCat.{v} R}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M) :
    (∃ (m : ℕ) (f : Fin m → C),
      Nonempty (ModuleCat.of R (Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) M) ≅
        ⨁ fun a : Fin m ↦ standardQuotient D.P (f a).val)) ∧
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (s \ C))
      (Module.traceQuotient (fun j : C ↦ D.P j.val) M) := by
  let P_C : C → ModuleCat.{v} R := fun j ↦ D.P j.val
  refine hM.induction_on (motive := fun X : ModuleCat.{v} R ↦
    (∃ (m : ℕ) (f : Fin m → C),
      Nonempty (ModuleCat.of R (Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) X) ≅
        ⨁ fun a : Fin m ↦ standardQuotient D.P (f a).val)) ∧
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (s \ C))
      (Module.traceQuotient P_C X)) ?_ ?_
  · intro X hX
    have := (ModuleCat.isZero_iff_subsingleton (M := X)).mp hX
    have hT0 : IsZero (ModuleCat.of R (Module.traceFamily R (fun j : C ↦ ↥(D.P j.val)) X)) :=
      ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    have hQ0 : IsZero (Module.traceQuotient P_C X) :=
      ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    have hB0 : IsZero (⨁ fun a : Fin 0 ↦ standardQuotient D.P ((Fin.elim0 a : C).val)) :=
      ⟨fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ by apply biproduct.hom_ext'; intro a; exact a.elim0⟩⟩,
       fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ by apply biproduct.hom_ext; intro a; exact a.elim0⟩⟩⟩
    exact ⟨⟨0, Fin.elim0, ⟨hT0.iso hB0⟩⟩,
      ((ExactStructure.abelian _).hasFiniteFlag _).prop_of_isZero hQ0⟩
  · rintro S hS ⟨⟨m, f, ⟨eT⟩⟩, hQ₁⟩ h₃
    have hSex := (ExactStructure.abelian_conflation S).mp hS
    obtain ⟨k, hks, ⟨e₃⟩⟩ := (standardObjects_iff D.P).mp h₃
    by_cases hkC : k ∈ C
    · exact traceFamily_and_traceQuotient_step_mem h hCs hnoLe hnoLt hSex hkC e₃ eT hQ₁
    · exact traceFamily_and_traceQuotient_step_notMem hnoLe hSex hks hkC e₃ eT hQ₁

end Helpers

section Artinian

variable [IsArtinianRing R] {I : Type w} [Preorder I] {D : LabelledCovers.{u, v} R I}

/-- Over a left Artinian ring, every finitely generated projective module is a finite direct sum
of the labelled projective covers, hence admits a finite standard flag. -/
theorem IsPrestandardlyStratified.hasFiniteFlag_standardObjects_of_projective
    (h : IsPrestandardlyStratified D) {P : ModuleCat.{v} R}
    [Module.Finite R P] [Module.Projective R P] :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ) P := by
  have : IsArtinian R P :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite R P)).2
  obtain ⟨n, Q, hQ, ⟨e⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct P
  refine ((ExactStructure.abelian _).hasFiniteFlag _).prop_of_iso e.symm
    (hasFiniteFlag_biproduct Q fun j ↦ ?_)
  have hret : Retract (Q j) P :=
    ⟨biproduct.ι Q j ≫ e.inv, e.hom ≫ biproduct.π Q j, by simp⟩
  have hsplit : Function.RightInverse hret.i.hom hret.r.hom := fun x ↦
    congrArg (fun φ : Q j ⟶ Q j ↦ φ.hom x) hret.retract
  have hfin : Module.Finite R (Q j) :=
    Module.Finite.of_surjective hret.r.hom hsplit.surjective
  have hproj : Module.Projective R (Q j) :=
    Module.Projective.of_split hret.i.hom hret.r.hom (ModuleCat.hom_ext_iff.mp hret.retract)
  have hind : IsIndecomposableModule R (Q j) :=
    (TauCeti.indecomposable_iff_isIndecomposableModule (Q j)).mp (hQ j)
  obtain ⟨i, ⟨ei⟩, -⟩ := (D.existsUnique_nonempty_iso_projective_iff (Q j)).mpr ⟨hfin, hproj, hind⟩
  exact ((ExactStructure.abelian _).hasFiniteFlag _).prop_of_iso ei.symm
    ((ExactStructure.abelian _).hasFiniteFlag_monotone
      (standardObjects_monotone D.P (Set.subset_univ _)) _ (h.hasFiniteFlag_P i))

private theorem hasFiniteFlag_retract_of_maximal_stratum_step [DecidableEq I]
    (h : IsPrestandardlyStratified D) {t C : Finset I}
    (hCs : (C : Set I) ⊆ (t : Set I))
    (hnoLe : ∀ j ∈ (C : Set I), ∀ l ∈ (t : Set I) \ (C : Set I), ¬ j ≤ l)
    (hnoLt : ∀ j ∈ (C : Set I), ∀ l ∈ (t : Set I), ¬ j < l)
    (hret' : ((ExactStructure.abelian (ModuleCat.{v} R)).hasFiniteFlag
      (standardObjects D.P ((t \ C : Finset I) : Set I))).IsStableUnderRetracts)
    {N M : ModuleCat.{v} R} (r : Retract N M)
    (hM : (ExactStructure.abelian (ModuleCat.{v} R)).hasFiniteFlag
      (standardObjects D.P (t : Set I)) M) :
    (ExactStructure.abelian (ModuleCat.{v} R)).hasFiniteFlag
      (standardObjects D.P (t : Set I)) N := by
  let P_C : {x : I // x ∈ (C : Set I)} → ModuleCat.{v} R := fun j ↦ D.P j.val
  obtain ⟨⟨n, f, ⟨eT⟩⟩, hQM⟩ :=
    traceFamily_and_traceQuotient_of_maximal_stratum h hCs hnoLe hnoLt hM
  have hloc : ∀ a : Fin n, IsLocalRing (End (standardQuotient D.P (f a).val)) := fun a ↦ by
    have : Module.Finite R (standardQuotient D.P (f a).val) :=
      Module.Finite.of_surjective _
        ((ModuleCat.epi_iff_surjective (standardQuotientπ D.P _)).mp inferInstance)
    exact (TauCeti.indecomposable_iff_isLocalRing_end _ (isFiniteLength_of_finite R _)).mp
      ((TauCeti.indecomposable_iff_isIndecomposableModule _).mpr
        (isIndecomposableModule_standardQuotient D (f a).val le_rfl))
  obtain ⟨n', σ, _, ⟨eTN⟩⟩ := TauCeti.exists_iso_biproduct_comp_of_retract
    (fun a : Fin n ↦ standardQuotient D.P (f a).val) hloc
    ((retractTraceFamily P_C r).trans (Retract.ofIso eT))
  have hTN : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (t : Set I))
      (ModuleCat.of R (Module.traceFamily R
        (fun j : {x : I // x ∈ (C : Set I)} ↦ ↥(D.P j.val)) N)) :=
    ((ExactStructure.abelian _).hasFiniteFlag _).prop_of_iso eTN.symm
      (hasFiniteFlag_biproduct _ fun b ↦ (ExactStructure.abelian _).le_hasFiniteFlag _ _
        (standardObjects_standardQuotient D.P (hCs (f (σ b)).property)))
  have hQN : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (t : Set I))
      (Module.traceQuotient P_C N) :=
    (ExactStructure.abelian _).hasFiniteFlag_monotone
      (standardObjects_monotone D.P (Finset.coe_subset.mpr Finset.sdiff_subset)) _
      (hret'.of_retract (retractTraceQuotient P_C r) ((Finset.coe_sdiff t C) ▸ hQM))
  exact ((ExactStructure.abelian _).isExtensionClosed_hasFiniteFlag _).prop_X₂
    ((ExactStructure.abelian_conflation _).mpr
      (Module.traceFamily R (fun j : {x : I // x ∈ (C : Set I)} ↦ ↥(D.P j.val))
        N).shortExact_quotientShortComplex) hTN hQN

/-- **Summand closure of `𝓕(Δ_s)`** for a prestandard stratification over a left Artinian ring
and any lower set `s` of labels (generalizing Dlab–Ringel, Lemma 1.4). -/
theorem IsPrestandardlyStratified.isStableUnderRetracts_hasFiniteFlag_standardObjects
    (h : IsPrestandardlyStratified D) {s : Set I} (hs : IsLowerSet s) :
    ((ExactStructure.abelian (ModuleCat.{v} R)).hasFiniteFlag
      (standardObjects D.P s)).IsStableUnderRetracts := by
  classical
  have := D.finite
  let := Fintype.ofFinite I
  suffices ∀ (k : ℕ) (t : Finset I), t.card = k → IsLowerSet (t : Set I) →
      ((ExactStructure.abelian (ModuleCat.{v} R)).hasFiniteFlag
        (standardObjects D.P (t : Set I))).IsStableUnderRetracts by
    have hse : ((s.toFinset : Finset I) : Set I) = s := Set.coe_toFinset s
    rw [← hse]
    exact this s.toFinset.card s.toFinset rfl (hse.symm ▸ hs)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t hcard ht
    by_cases hne : t.Nonempty
    · obtain ⟨m, hm, hmax⟩ := t.exists_maximal hne
      let C : Finset I := t.filter (fun j ↦ m ≤ j)
      have hmC : m ∈ C := Finset.mem_filter.mpr ⟨hm, le_rfl⟩
      have hCs : (C : Set I) ⊆ (t : Set I) := Finset.coe_subset.mpr (Finset.filter_subset _ _)
      have ht'low : IsLowerSet ((t \ C : Finset I) : Set I) := fun a b hab hb ↦ by
        rw [Finset.coe_sdiff] at hb ⊢
        exact ⟨ht hab hb.1, fun haC ↦ hb.2
          (Finset.mem_filter.mpr ⟨hb.1, le_trans (Finset.mem_filter.mp haC).2 hab⟩)⟩
      have hnoLe : ∀ j ∈ (C : Set I), ∀ l ∈ (t : Set I) \ (C : Set I), ¬ j ≤ l :=
        fun j hj l hl hjl ↦
          hl.2 (Finset.mem_filter.mpr ⟨hl.1, le_trans (Finset.mem_filter.mp hj).2 hjl⟩)
      have hnoLt : ∀ j ∈ (C : Set I), ∀ l ∈ (t : Set I), ¬ j < l := fun j hj l hl hjl ↦
        hjl.not_ge (le_trans (hmax hl (le_trans (Finset.mem_filter.mp hj).2 hjl.le))
          (Finset.mem_filter.mp hj).2)
      have hret' := ih (t \ C).card
        (hcard ▸ Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _) ⟨m, hmC⟩))
        (t \ C) rfl ht'low
      exact ⟨fun r hM ↦ hasFiniteFlag_retract_of_maximal_stratum_step h hCs hnoLe hnoLt hret' r hM⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      refine ⟨fun {N M} r hM ↦ ?_⟩
      have hMz : IsZero M := hM.induction_on (motive := IsZero) (fun h0 ↦ h0) fun _ _ h₃ ↦ by
        obtain ⟨_, hmem, _⟩ := (standardObjects_iff D.P).mp h₃
        simp at hmem
      exact ((ExactStructure.abelian _).hasFiniteFlag _).prop_of_isZero (hMz.of_mono r.i)

end Artinian

end TauCeti.StratifiedAlgebras
