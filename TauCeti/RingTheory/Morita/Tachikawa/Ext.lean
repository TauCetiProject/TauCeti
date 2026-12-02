/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
public import TauCeti.Algebra.Module.Generator
public import TauCeti.RingTheory.DominantDimension.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.FGModuleCat.Generator.Endomorphism
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Category.ModuleCat.Ext.DominantDimension
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.Artinian.End

/-!
# Müller's theorem: dominant dimension of an endomorphism ring and self-extensions

Let `A` be an Artin algebra and `M` a generator-cogenerator of `mod A`, with endomorphism ring
`Γ = Module.End A M` acting on `M` by evaluation. By the Morita-Tachikawa correspondence `Γ` has
dominant dimension at least two. **Müller's theorem** measures how much larger it is: for every
`n`, `dom.dim Γ ≥ n + 2` exactly when `Extⁱ_A(M, M) = 0` for `1 ≤ i ≤ n`
(`TauCeti.natCast_add_two_le_dominantDimension_end_iff`).

Since `Γ` acts on `M` on the left, the left `Γ`-modules coming from `mod A` are the modules
`Hom_A(Y, M)`, and the regular module is `Hom_A(M, M)`. The theorem is proved for all of them at
once (`TauCeti.natCast_add_two_le_dominantDimension_linearMap_iff`): for a finitely generated
`A`-module `Y`, the `Γ`-module `Hom_A(Y, M)` has dominant dimension at least `n + 2` exactly when
`Extⁱ_A(Y, M) = 0` for `1 ≤ i ≤ n`. The case `n = 0` always holds
(`TauCeti.two_le_dominantDimension_linearMap_of_projective_of_injective`). For the inductive step
take `0 → K → Aᵏ → Y → 0`, which gives the exact sequence
`0 → Hom_A(Y, M) → Mᵏ → Hom_A(K, M) → Ext¹_A(Y, M) → 0` of `Γ`-modules with `Mᵏ`
projective-injective. Write `C` for the image of `Mᵏ → Hom_A(K, M)`. Then
`dom.dim Hom_A(Y, M) ≥ n + 3` exactly when `dom.dim C ≥ n + 2`
(`ModuleCat.natCast_add_one_le_dominantDimension_iff_of_shortExact`). If `Ext¹_A(Y, M) = 0`,
then `C = Hom_A(K, M)` and `Extⁱ⁺¹_A(Y, M) ≅ Extⁱ_A(K, M)`, so induction applies to `K`.

Conversely, suppose `dom.dim C ≥ 2`; it remains to show that `E = Hom_A(K, M) / C`, which is
`Ext¹_A(Y, M)`, vanishes. Since `M` is injective over `Γ` and `A ≅ Module.End Γ M` by the double
centralizer property of a generator, every `Γ`-linear map `Hom_A(K, M) → M` is evaluation at an
element of `K` (`TauCeti.Module.IsGenerator.exists_forall_eq_apply`). Such a map vanishing on `C`
is evaluation at an element of `K` killed by every map `Aᵏ → M`, hence at zero, as `M` is
faithful. So `E` has no nonzero `Γ`-linear maps to `M`, nor to `Γ`. The Ext criterion for
dominant dimension then gives `Ext¹_Γ(E, C) = 0`, so `E` is a direct summand of `Hom_A(K, M)`.
Evaluations at elements of `K` separate the points of `Hom_A(K, M)`, so `E = 0`.

## Main results

* `TauCeti.Module.IsGenerator.exists_forall_eq_apply`: for a generator `M` that is injective over
  its endomorphism ring `Γ`, every `Γ`-linear map `Hom_A(K, M) → M` with `K` finitely generated
  is evaluation at an element of `K`.
* `TauCeti.natCast_add_two_le_dominantDimension_linearMap_iff`: **Müller's theorem for the modules
  `Hom_A(Y, M)`**.
* `TauCeti.natCast_add_two_le_dominantDimension_end_iff_of_injective`: **Müller's theorem** for a
  generator over a left Noetherian ring that is injective over its Artinian endomorphism ring.
* `TauCeti.natCast_add_two_le_dominantDimension_end_iff`: **Müller's theorem** for a
  generator-cogenerator of `mod A`, for an Artin algebra `A`.

## References

* B. J. Müller, *The classification of algebras by dominant dimension*, Canad. J. Math. 20 (1968),
  398–409, Lemma 3, pp. 401–402.
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe u v w

namespace TauCeti

section Evaluation

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

/-- **Every map into `M` is an evaluation.** Let `M` be a generator over `A` that is injective over
its endomorphism ring `Γ`, and let `K` be a finitely generated `A`-module. Then every `Γ`-linear
map `Hom_A(K, M) → M` is evaluation at an element of `K`.

Choose a surjection `q : Aᵃ → K`. By injectivity of `M` the map extends along the restriction
`Hom_A(K, M) → Hom_A(Aᵃ, M) ≅ Mᵃ`. Each coordinate of the extension is a `Γ`-linear endomorphism
of `M`, hence multiplication by an element of `A` by the double centralizer property, so the
extension is evaluation at an element `c` of `Aᵃ`, and the given map is evaluation at `q c`. -/
theorem Module.IsGenerator.exists_forall_eq_apply [Module.IsGenerator A M]
    [Module.Injective (Module.End A M) M] {K : Type w} [AddCommGroup K] [Module A K]
    [Module.Finite A K] (h : (K →ₗ[A] M) →ₗ[Module.End A M] M) :
    ∃ z : K, ∀ f : K →ₗ[A] M, h f = f z := by
  obtain ⟨a, q, hq⟩ := Module.Finite.exists_fin' A K
  let e := LinearEquiv.piRing A M (Fin a) (Module.End A M)
  obtain ⟨h', hh'⟩ := Module.Injective.extension_property (Module.End A M) M _ _
    (LinearMap.lcomp (Module.End A M) M q) (LinearMap.lcomp_injective_of_surjective q hq) h
  let c : Fin a → A := fun j ↦ (ringEquivEndEndOfIsGenerator A M).symm
    (h' ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single (Module.End A M) (fun _ ↦ M) j)
  -- `h'` is evaluation at `c`: check it on `e.symm x`, a sum of maps supported on one coordinate.
  have key (g : (Fin a → A) →ₗ[A] M) : h' g = g c := by
    obtain ⟨x, rfl⟩ := e.symm.surjective g
    have hsum : h' (e.symm x) = ∑ j, c j • x j := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      simp [map_sum, c, ringEquivEndEndOfIsGenerator_symm_smul]
    rw [hsum, LinearEquiv.piRing_symm_apply]
  refine ⟨q c, fun f ↦ ?_⟩
  rw [← LinearMap.congr_fun hh' f]
  exact key (f ∘ₗ q)

end Evaluation

variable {A : Type u} [Ring A] {M : Type u} [AddCommGroup M] [Module A M]

/-- If the image `C` of the restriction `Hom_A(Aᵏ, M) → Hom_A(K, M)` along an injective map
`ι : K → Aᵏ` has dominant dimension at least two over `Γ`, then the restriction is surjective. -/
private theorem surjective_lcomp_of_two_le_dominantDimension [Module.IsGenerator A M]
    [Module.Injective (Module.End A M) M] {K : Type u} [AddCommGroup K] [Module A K]
    [Module.Finite A K] {k : ℕ} (ι : K →ₗ[A] Fin k → A) (hι : Function.Injective ι)
    (h : 2 ≤ CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M)
      (LinearMap.range (LinearMap.lcomp (Module.End A M) M ι)))) :
    Function.Surjective (LinearMap.lcomp (Module.End A M) M ι) := by
  set r := LinearMap.lcomp (Module.End A M) M ι
  let ev (z : K) : (K →ₗ[A] M) →ₗ[Module.End A M] M :=
    { toFun f := f z, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  -- A `Γ`-linear map from `E = Hom_A(K, M) / C` to `M` is evaluation at an element of `K` killed
  -- by every map `Aᵏ → M`, hence at zero.
  have hM (g : ((K →ₗ[A] M) ⧸ LinearMap.range r) →ₗ[Module.End A M] M) : g = 0 := by
    obtain ⟨z, hz⟩ := Module.IsGenerator.exists_forall_eq_apply (g ∘ₗ (LinearMap.range r).mkQ)
    have hz0 : z = 0 := hι <| by
      refine (map_zero ι).symm ▸ funext fun j ↦ eq_of_smul_eq_smul (α := M) fun m ↦ ?_
      have := hz (r ((LinearMap.proj j : (Fin k → A) →ₗ[A] A).smulRight m))
      rw [LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self r _), map_zero] at this
      simpa [r] using this.symm
    refine Submodule.linearMap_qext _ (LinearMap.ext fun f ↦ ?_)
    simpa [hz0] using hz f
  -- Hence `E` has zero dual, through the evaluations `Γ → M`.
  have hdual : Subsingleton (((K →ₗ[A] M) ⧸ LinearMap.range r) →ₗ[Module.End A M]
      Module.End A M) := by
    refine subsingleton_of_forall_eq 0 fun g ↦ LinearMap.ext fun x ↦ LinearMap.ext fun m ↦ ?_
    let evm : Module.End A M →ₗ[Module.End A M] M :=
      { toFun γ := γ m, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    simpa [evm] using LinearMap.congr_fun (hM (evm ∘ₗ g)) x
  -- `Ext¹_Γ(E, C) = 0`, so `0 → C → Hom_A(K, M) → E → 0` splits.
  let S := (LinearMap.range r).quotientShortComplex
  let E := S.X₃
  have hS := (LinearMap.range r).shortExact_quotientShortComplex
  have hExt : Subsingleton (Ext E S.X₁ 1) :=
    ModuleCat.subsingleton_ext_of_natCast_le_dominantDimension S.X₁ (n := 2) h E hdual 1
      (by norm_num)
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ E hS (Ext.mk₀ (𝟙 E)) rfl (hExt.elim _ _)
  rw [← Ext.mk₀_homEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx
  -- The splitting `E → Hom_A(K, M)` is zero, since evaluations separate points.
  have hE (y : E) : y = 0 := by
    have hy : (Ext.homEquiv₀ x).hom y = 0 := LinearMap.ext fun z ↦
      LinearMap.congr_fun (hM (ev z ∘ₗ (Ext.homEquiv₀ x).hom)) y
    have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((Ext.mk₀_bijective _ _).1 hx)) y
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
      hy, map_zero] at h'
    exact h'.symm
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
    ⟨fun a b ↦ (hE a).trans (hE b).symm⟩)

/-- For a surjection `p : Aᵏ → Y`, the `Γ`-module `Hom_A(Y, M)` has dominant dimension at least
`n + 3` exactly when the image of the restriction `Hom_A(Aᵏ, M) → Hom_A(ker p, M)` has dominant
dimension at least `n + 2`: the sequence `0 → Hom_A(Y, M) → Mᵏ → image → 0` is short exact with
`Mᵏ` projective-injective. -/
private theorem natCast_add_three_le_dominantDimension_linearMap_iff
    [Module.IsGenerator A M] [Module.Injective (Module.End A M) M]
    [IsArtinianRing (Module.End A M)] (hΓ : 1 ≤ dominantDimension (Module.End A M))
    {Y : Type u} [AddCommGroup Y] [Module A Y] {k : ℕ} (p : (Fin k → A) →ₗ[A] Y)
    (hp : Function.Surjective p) (n : ℕ) :
    ((n + 3 : ℕ) : ℕ∞) ≤
        CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M) (Y →ₗ[A] M)) ↔
      ((n + 2 : ℕ) : ℕ∞) ≤ CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M)
        (LinearMap.range (LinearMap.lcomp (Module.End A M) M (LinearMap.ker p).subtype))) := by
  let r := LinearMap.lcomp (Module.End A M) M (LinearMap.ker p).subtype
  have hex := (LinearMap.exact_subtype_ker_map p).lcomp_of_surjective (T := Module.End A M) M hp
  let S := ModuleCat.shortComplexOfCompEqZero (LinearMap.lcomp (Module.End A M) M p)
    r.rangeRestrict (LinearMap.ext fun f ↦ Subtype.ext (hex.apply_apply_eq_zero f))
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (LinearMap.exact_iff.2 ((LinearMap.ker_rangeRestrict r).trans (LinearMap.exact_iff.1 hex)))
    (LinearMap.lcomp_injective_of_surjective p hp) r.surjective_rangeRestrict
  -- `Hom_A(Aᵏ, M) ≅ Mᵏ` is finitely generated, projective and injective over `Γ`.
  let e := LinearEquiv.piRing A M (Fin k) (Module.End A M)
  have : Projective S.X₂ :=
    Projective.of_iso e.toModuleIso.symm ((IsProjective.iff_projective _).1 inferInstance)
  have : Injective S.X₂ :=
    Injective.of_iso e.toModuleIso.symm (Module.injective_object_of_injective_module _ _)
  have : Module.Finite (Module.End A M) S.X₂ := Module.Finite.equiv e.symm
  exact ModuleCat.natCast_add_one_le_dominantDimension_iff_of_shortExact hΓ hS (n + 2)

/-- **Müller's theorem for the modules `Hom_A(Y, M)`.** Let `A` be left Noetherian and `M` a
finitely generated generator over `A` that is injective over its endomorphism ring `Γ`, and
suppose that `Γ` is Artinian. For a finitely generated `A`-module `Y`, the `Γ`-module
`Hom_A(Y, M)` has dominant dimension at least `n + 2` exactly when `Extⁱ_A(Y, M) = 0` for
`1 ≤ i ≤ n`. -/
theorem natCast_add_two_le_dominantDimension_linearMap_iff [IsNoetherianRing A]
    [Module.Finite A M] [Module.IsGenerator A M] [Module.Injective (Module.End A M) M]
    [IsArtinianRing (Module.End A M)] (n : ℕ) (Y : Type u) [AddCommGroup Y] [Module A Y]
    [Module.Finite A Y] :
    ((n + 2 : ℕ) : ℕ∞) ≤
        CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M) (Y →ₗ[A] M)) ↔
      ∀ i < n, Subsingleton (Ext (ModuleCat.of A Y) (ModuleCat.of A M) (i + 1)) := by
  have hΓ : 1 ≤ dominantDimension (Module.End A M) := by
    have := Module.finitePresentation_of_finite A M
    exact le_trans (by norm_num) (two_le_dominantDimension_end_of_projective_of_injective M)
  induction n generalizing Y with
  | zero =>
    have := Module.finitePresentation_of_finite A Y
    simpa using two_le_dominantDimension_linearMap_of_projective_of_injective (A := A) (M := M) Y
  | succ n ih =>
    -- Dimension shifting along `0 → K → Aᵏ → Y → 0`.
    obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' A Y
    let K := LinearMap.ker p
    have hιp : Function.Exact K.subtype p := LinearMap.exact_subtype_ker_map p
    let S := ModuleCat.shortComplexOfCompEqZero K.subtype p hιp.linearMap_comp_eq_zero
    have hS : S.ShortExact :=
      ModuleCat.shortComplex_shortExact S hιp K.injective_subtype hp
    have : Projective S.X₂ := (IsProjective.iff_projective _).1 inferInstance
    -- `Ext¹_A(Y, M) = 0` exactly when every map `K → M` extends to `Aᵏ`.
    have hext : Subsingleton (Ext (ModuleCat.of A Y) (ModuleCat.of A M) 1) ↔
        Function.Surjective (LinearMap.lcomp (Module.End A M) M K.subtype) :=
      ⟨fun h φ ↦ hS.moduleCat_exists_comp_eq_of_ext_eq_zero (fun x ↦ h.elim x 0) φ,
        fun h ↦ subsingleton_of_forall_eq 0 (hS.moduleCat_ext_eq_zero_of_exists_comp_eq h)⟩
    have hshift (i : ℕ) : Subsingleton (Ext (ModuleCat.of A Y) (ModuleCat.of A M) (i + 2)) ↔
        Subsingleton (Ext (ModuleCat.of A K) (ModuleCat.of A M) (i + 1)) :=
      ⟨fun h ↦ subsingleton_of_forall_eq 0
          (hS.ext_X₁_eq_zero_of_ext_X₃_eq_zero fun e ↦ h.elim e 0),
        fun h ↦ subsingleton_of_forall_eq 0
          (hS.ext_X₃_eq_zero_of_ext_X₁_eq_zero fun e ↦ h.elim e 0)⟩
    -- Once restriction to `K` is surjective, its image is all of `Hom_A(K, M)`.
    have hrange (hr : Function.Surjective (LinearMap.lcomp (Module.End A M) M K.subtype)) :
        CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M)
          (LinearMap.range (LinearMap.lcomp (Module.End A M) M K.subtype))) =
        CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M) (K →ₗ[A] M)) :=
      CategoryTheory.dominantDimension_eq_of_iso
        (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hr)).toModuleIso
    rw [show n + 1 + 2 = n + 3 by omega,
      natCast_add_three_le_dominantDimension_linearMap_iff hΓ p hp]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hr := surjective_lcomp_of_two_le_dominantDimension K.subtype
        (Submodule.injective_subtype _) (le_trans (by exact_mod_cast (by omega : 2 ≤ n + 2)) h)
      have hK := (ih K).1 (by rwa [← hrange hr])
      rintro (_ | i) hi
      · exact hext.2 hr
      · exact (hshift i).2 (hK i (by omega))
    · rw [hrange (hext.1 (h 0 (by omega)))]
      exact (ih K).2 fun i hi ↦ (hshift i).1 (h (i + 1) (by omega))

/-- **Müller's theorem.** Let `A` be left Noetherian and `M` a finitely generated generator over
`A` that is injective over its endomorphism ring `Γ`, and suppose that `Γ` is Artinian. Then
`dom.dim Γ ≥ n + 2` exactly when `Extⁱ_A(M, M) = 0` for `1 ≤ i ≤ n`. This is the case `Y = M` of
`TauCeti.natCast_add_two_le_dominantDimension_linearMap_iff`. -/
theorem natCast_add_two_le_dominantDimension_end_iff_of_injective [IsNoetherianRing A]
    [Module.Finite A M] [Module.IsGenerator A M] [Module.Injective (Module.End A M) M]
    [IsArtinianRing (Module.End A M)] (n : ℕ) :
    ((n + 2 : ℕ) : ℕ∞) ≤ dominantDimension (Module.End A M) ↔
      ∀ i < n, Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A M) (i + 1)) := by
  rw [dominantDimension_eq_dominantDimension_of]
  exact natCast_add_two_le_dominantDimension_linearMap_iff n M

open scoped ModuleCat.Algebra in
/-- **Müller's theorem.** Let `A` be an Artin algebra and `M` a generator-cogenerator of `mod A`.
Then the endomorphism ring `Γ` of `M` has dominant dimension at least `n + 2` exactly when
`Extⁱ_A(M, M) = 0` for `1 ≤ i ≤ n`. For `n = 0` this is the forward direction of the
Morita-Tachikawa correspondence, `TauCeti.two_le_dominantDimension_end`. -/
theorem natCast_add_two_le_dominantDimension_end_iff (R : Type*) [CommRing R] [IsArtinianRing R]
    [Algebra R A] [Module.Finite R A] (N : FGModuleCat.{u} A) (hN : IsGeneratorCogenerator N)
    (n : ℕ) :
    ((n + 2 : ℕ) : ℕ∞) ≤ dominantDimension (Module.End A N.obj) ↔
      ∀ i < n, Subsingleton (Ext N.obj N.obj (i + 1)) := by
  obtain ⟨hs, hc⟩ := isGeneratorCogenerator_iff.1 hN
  have := IsArtinianRing.of_finite R A
  have : Module.IsGenerator A N.obj := FGModuleCat.isGenerator_of_isSeparator hs
  have := hc.injective_end R
  have : Module.Finite R N.obj := .trans A N.obj
  have := Module.End.isArtinianRing R (A := A) (M := N.obj)
  exact natCast_add_two_le_dominantDimension_end_iff_of_injective n

end TauCeti
