/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Support
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.CategoryTheory.Abelian.SimpleDetection
import TauCeti.Algebra.Module.LinearMap.Defs

/-!
# Support of proper costandards

For any submodule, test maps out of that submodule that vanish on its intersection
with the marked image. Such maps descend to the image in the ambient quotient,
where injectivity permits extension to the whole quotient.
In particular the quotient by the distinguished image is left orthogonal
to the envelopes outside the strict lower set.

The marked image is supported at its own label. The strict lower bound on
the support of the quotient therefore gives weak lower support for the proper
costandard. When the marked map is monic, maps from quotients of projective
covers outside the strict lower set factor through it.

## References

* A. Frisk, [Two-step tilting for standardly stratified algebras](
  https://admjournal.luguniv.edu.ua/index.php/adm/article/view/998),
  Algebra and Discrete Mathematics 3 (2004), no. 3, 38–59, §2.1, p. 40, dual of (wPS3).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

section

variable {R : Type u} [Ring R] {I : Type w} [LT I] {L E : I → ModuleCat.{v} R}
  (ι : ∀ j, L j ⟶ E j) (i : I)

/-- Maps into an excluded injective are determined on the distinguished submodule. -/
theorem properCostandard_hom_eq_zero {j : I} (hj : ¬j < i) [Injective (E j)]
    (f : properCostandard ι i ⟶ E j) (hf : properCostandardSocle ι i ≫ f = 0) : f = 0 := by
  let g := Injective.factorThru f (properCostandardι ι i)
  have hg : properCostandardι ι i ≫ g = f := Injective.comp_factorThru _ _
  have h : ι i ≫ g = 0 := by
    rw [← properCostandardSocle_ι ι i, Category.assoc, hg, hf]
  exact hg.symm.trans (properCostandardι_comp_eq_zero ι i hj g h)

section

variable {ι i}

/-- Maps into a proper costandard are detected on the marked image if the target
ambient module is injective and its label is not strictly lower. -/
theorem properCostandardSocle_comp_eq_zero_iff {j : I} [Injective (E j)] (hj : ¬j < i)
    (f : properCostandard ι i ⟶ properCostandard ι j) :
    properCostandardSocle ι i ≫ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply Limits.zero_of_comp_mono (properCostandardι ι j)
    exact properCostandard_hom_eq_zero ι i hj _ (by rw [← Category.assoc, h, Limits.zero_comp])
  · rintro rfl
    exact Limits.comp_zero

end

/-- The quotient by the distinguished submodule admits no nonzero maps to the
injectives at labels outside the strict lower set. -/
theorem properCostandard_quotient_hom_eq_zero {j : I} (hj : ¬j < i) [Injective (E j)]
    (f : (properCostandard ι i ⧸ LinearMap.range (properCostandardSocle ι i).hom) →ₗ[R] E j) :
    f = 0 := by
  let p := LinearMap.range (properCostandardSocle ι i).hom
  apply (LinearMap.comp_eq_zero_iff_of_surjective p.mkQ_surjective f).mp
  have h := properCostandard_hom_eq_zero ι i hj (ModuleCat.ofHom (f.comp p.mkQ))
  suffices he : ModuleCat.ofHom (f.comp p.mkQ) = 0 from congrArg ModuleCat.Hom.hom he
  apply h
  apply ModuleCat.hom_ext
  simp [-properCostandardSocle_hom, p, LinearMap.comp_assoc, LinearMap.range_mkQ_comp]

/-- Lift a map when its source has strictly lower support modulo a marked subobject. -/
def properCostandardLiftOfComp {M S : ModuleCat.{v} R} (u : S ⟶ M)
    (hu : ∀ j, ¬j < i → ∀ f : M ⟶ E j, u ≫ f = 0 → f = 0)
    (g : M ⟶ E i) (a : S ⟶ L i) (ha : u ≫ g = a ≫ ι i) : M ⟶ properCostandard ι i :=
  properCostandardLift ι i g fun j hj f hf ↦ hu j hj _ (by
    rw [← Category.assoc, ha, Category.assoc, hf, Limits.comp_zero])

@[reassoc (attr := simp)]
theorem properCostandardLiftOfComp_ι {M S : ModuleCat.{v} R} (u : S ⟶ M)
    (hu : ∀ j, ¬j < i → ∀ f : M ⟶ E j, u ≫ f = 0 → f = 0)
    (g : M ⟶ E i) (a : S ⟶ L i) (ha : u ≫ g = a ≫ ι i) :
    properCostandardLiftOfComp ι i u hu g a ha ≫ properCostandardι ι i = g :=
  properCostandardLift_ι _ _ _ _

/-- On any submodule of the proper costandard, the intersection with the marked image
detects maps to each excluded injective. -/
theorem eq_zero_of_le_properCostandardSubmodule {p : Submodule R (E i)}
    (h : p ≤ properCostandardSubmodule ι i) {j : I} (hj : ¬j < i) [Injective (E j)]
    (f : p →ₗ[R] E j) (hf : ∀ x : p, x.val ∈ LinearMap.range (ι i).hom → f x = 0) :
    f = 0 := by
  let q := LinearMap.range (ι i).hom
  let u := q.mkQ.comp p.subtype
  have hu := ShortComplex.Exact.moduleCat_of_range_eq_ker (ModuleCat.ofHom u.ker.subtype)
    (ModuleCat.ofHom u) u.ker.range_subtype
  have hk : ModuleCat.ofHom u.ker.subtype ≫ ModuleCat.ofHom f = 0 := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ hf x.val ?_
    exact (Submodule.Quotient.mk_eq_zero q).mp (LinearMap.mem_ker.mp x.property)
  let g := hu.descToInjective (J := E j) (ModuleCat.ofHom f) hk
  have hg : ModuleCat.ofHom u ≫ g = ModuleCat.ofHom f := hu.comp_descToInjective _ _
  rw [properCostandardSubmodule_def] at h
  refine LinearMap.ext fun x ↦ ?_
  have hx := h x.property
  rw [Submodule.mem_comap, Module.mem_cotraceFamily_iff] at hx
  exact (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hg) x).symm.trans (hx ⟨j, hj⟩ g.hom)

/-- A submodule lies in the proper costandard exactly when the quotient by its
intersection with the marked image has strictly lower support. -/
theorem le_properCostandardSubmodule_iff
    (hE : ∀ j, ¬j < i → Injective (E j)) (p : Submodule R (E i)) :
    p ≤ properCostandardSubmodule ι i ↔
      ∀ j, ¬j < i → ∀ f : p →ₗ[R] E j,
        (∀ x : p, x.val ∈ LinearMap.range (ι i).hom → f x = 0) → f = 0 := by
  constructor
  · intro h j hj
    have := hE j hj
    exact eq_zero_of_le_properCostandardSubmodule ι i h hj
  · intro h x hx
    refine (mem_properCostandardSubmodule_iff ι i x).mpr fun j hj f hf ↦ ?_
    have he : f.hom.comp p.subtype = 0 := by
      apply h j hj
      have hker : LinearMap.range (ι i).hom ≤ LinearMap.ker f.hom :=
        LinearMap.range_le_ker_iff.mpr (ModuleCat.hom_ext_iff.mp hf)
      exact fun _ hy ↦ hker hy
    exact DFunLike.congr_fun he (⟨x, hx⟩ : p)

end

section ProjectiveSupport

open CategoryTheory.Limits

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} {i j : I}

/-- The quotient of a proper costandard by the marked image has strict lower
support, tested on an individual projective cover. Any embedding of the excluded
simple into its ambient injective suffices. -/
theorem hom_cokernel_properCostandardSocle_eq_zero_of_mono [LT I] [Injective (E i)]
    (u : D.L i ⟶ E i) [Mono u] (hij : ¬ i < j)
    (f : D.P i ⟶ cokernel (properCostandardSocle ι j)) : f = 0 := by
  by_contra hf
  obtain ⟨g, hg⟩ :=
    (D.cover i).isEssentialEpi.exists_ne_zero_of_mono u ⟨f, hf⟩
  apply hg
  apply (comp_eq_zero_iff_of_epi (cokernel.π (properCostandardSocle ι j))).mp
  exact properCostandard_hom_eq_zero ι j hij _ ((cokernel.condition_assoc _ _).trans zero_comp)

/-- The quotient of a proper costandard by the marked image has strict lower
support, tested on an individual projective cover. -/
theorem hom_cokernel_properCostandardSocle_eq_zero [LT I] [Injective (E i)]
    (hi : IsEssentialMono (ι i)) (hij : ¬ i < j)
    (f : D.P i ⟶ cokernel (properCostandardSocle ι j)) : f = 0 := by
  have := hi.mono
  exact hom_cokernel_properCostandardSocle_eq_zero_of_mono (ι i) hij f

/-- The weak support bound only needs injectives containing the labelled simples at
excluded labels. The marked image at `j` is supported at `j`, and its cokernel has strict
lower support when tested at each excluded label. -/
theorem supportedOn_properCostandard_of_mono [Preorder I] (j : I)
    (hu : ∀ i, ¬ i ≤ j → ∃ u : D.L i ⟶ E i, Mono u)
    (hE : ∀ i, ¬ i ≤ j → Injective (E i)) :
    D.supportedOn {i | i ≤ j} (properCostandard ι j) := by
  refine (D.supportedOn _).prop_X₂_of_exact (ShortComplex.exact_cokernel
    (properCostandardSocle ι j)) ((D.supportedOn_simple_iff _ j).mpr le_rfl) ?_
  refine (D.supportedOn_iff _ _).mpr fun i hi ↦ ?_
  obtain ⟨u, hmono⟩ := hu i hi
  have := hE i hi
  exact hom_cokernel_properCostandardSocle_eq_zero_of_mono u (fun h ↦ hi h.le)

/-- A proper costandard is supported on the weak lower set of its label. -/
theorem supportedOn_properCostandard [Preorder I] [∀ k, Injective (E k)]
    (hι : ∀ k, IsEssentialMono (ι k)) (j : I) :
    D.supportedOn {k | k ≤ j} (properCostandard ι j) :=
  supportedOn_properCostandard_of_mono j (fun i _ ↦ ⟨ι i, (hι i).mono⟩)
    (fun _ _ ↦ inferInstance)

/-- Every map from a quotient of the covering projective at a label outside
the strict lower set factors through the marked simple of the target. -/
theorem exists_comp_properCostandardSocle [LT I] [Injective (E i)]
    (hi : IsEssentialMono (ι i)) [Mono (ι j)] (hij : ¬ i < j)
    {M : ModuleCat.{v} R} (π : D.P i ⟶ M) [Epi π] (f : M ⟶ properCostandard ι j) :
    ∃ a : M ⟶ D.L j, a ≫ properCostandardSocle ι j = f := by
  have hf : f ≫ cokernel.π (properCostandardSocle ι j) = 0 := by
    apply (comp_eq_zero_iff_of_epi π).mp
    exact hom_cokernel_properCostandardSocle_eq_zero hi hij _
  exact ⟨Abelian.monoLift _ _ hf, Abelian.monoLift_comp _ _ hf⟩

end ProjectiveSupport

end TauCeti.StratifiedAlgebras
