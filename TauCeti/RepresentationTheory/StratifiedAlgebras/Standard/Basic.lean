/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.Quotient
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Standard quotients of an ordered family of modules

For a family `P`, the standard quotient at `i` is the quotient of `P i` by the traces
of all `P j` for which `j ≤ i` fails. A map from an excluded module to the quotient
vanishes if it factors through a projective module. In particular, if the excluded
modules are projective, the quotient receives no nonzero maps from them. Every map
from `P i` into a module with that vanishing property factors uniquely through the
standard quotient.

For labelled projective covers this construction gives the standard modules of a stratified
algebra. It uses native `ModuleCat` objects without finite generation or cover hypotheses.
It extends the finite-dimensional, totally ordered setting of Ágoston–Dlab–Lukács to an
arbitrary ring and an arbitrary `LE` relation; its intended application is a preorder.
Pointwise isomorphisms of the family and surjective relabellings preserving the relevant
order comparisons preserve the standard quotients, compatibly with their projections.
If `P i` is projective, its standard quotients for two relations are isomorphic exactly
when their kernels coincide. The other modules in the family need not be projective.

## References

* I. Ágoston, V. Dlab and E. Lukács, *Stratified algebras*, C. R. Math. Rep. Acad. Sci.
  Canada 20 (1998), Definitions 1.1–1.2 and the following trace description.
  [Author preprint](https://agostoni.web.elte.hu/papers/stratified.pdf).
  The source defines right standard modules and gives the analogous left-module convention.
  Here we use left modules.
* V. Dlab and C. M. Ringel,
  [The module theoretical approach to quasi-hereditary algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf),
  Lemma 1.2(b) on directed Hom. The implication here only assumes projectivity at the source
  label and works for an arbitrary family over a ring.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w w'

variable {R : Type u} [Ring R] {I : Type w}

section

variable [LE I] (P : I → ModuleCat.{v} R) (i : I)

-- Implicit reducibility identifies quotients by the standard kernel with the shared
-- trace quotient in the types of the native quotient maps.
/-- The sum of the traces in `P i` of the modules whose labels are not at most `i`. -/
@[expose, implicit_reducible] noncomputable def standardKernel : Submodule R (P i) :=
  Module.traceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(P j)) (P i)

/-- The standard kernel is the family trace indexed by the excluded labels. -/
@[simp ←]
theorem standardKernel_def :
    standardKernel P i = Module.traceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(P j)) (P i) := by
  rfl

/-- The trace of any family of excluded labels lies in the standard kernel.
For a preorder this applies in particular to the labels strictly above `i`. -/
theorem traceFamily_le_standardKernel {J : Type w'} (e : J → I) (he : ∀ j, ¬ e j ≤ i) :
    Module.traceFamily R (fun j ↦ ↥(P (e j))) (P i) ≤ standardKernel P i := by
  rw [standardKernel_def]
  exact Module.traceFamily_comp_le R (fun j : {j // ¬j ≤ i} ↦ ↥(P j)) (P i)
    (fun j : J ↦ ⟨e j, he j⟩)

/-- Enlarging the set of allowed labels at a fixed label shrinks its standard kernel. -/
theorem standardKernel_le_of_le (P : I → ModuleCat.{v} R) (s : I → I → Prop)
    (i : I) (h : ∀ j, j ≤ i → s j i) :
    @standardKernel R _ I ⟨s⟩ P i ≤ standardKernel P i := by
  rw [@standardKernel_def R _ I ⟨s⟩]
  exact traceFamily_le_standardKernel P i (fun j : {j // ¬s j i} ↦ j.val)
    (fun j e ↦ j.property (h _ e))

/-- Every map from an excluded label has range contained in the standard kernel. -/
theorem range_le_standardKernel (j : I) (hji : ¬j ≤ i) (f : P j ⟶ P i) :
    LinearMap.range f.hom ≤ standardKernel P i :=
  Module.range_le_traceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(P j)) (P i) ⟨j, hji⟩ f.hom

/-- The standard kernel is the least submodule containing the ranges from excluded labels. -/
theorem standardKernel_le_iff (p : Submodule R (P i)) :
    standardKernel P i ≤ p ↔
      ∀ j, ¬j ≤ i → ∀ f : P j ⟶ P i, LinearMap.range f.hom ≤ p := by
  rw [standardKernel_def, Module.traceFamily_le_iff]
  exact ⟨fun h j hji f ↦ h ⟨j, hji⟩ f.hom,
    fun h j f ↦ h j j.property (ModuleCat.ofHom f)⟩

/-- The quotient by the traces of the excluded labels. -/
noncomputable abbrev standardQuotient : ModuleCat.{v} R :=
  Module.traceQuotient (fun j : {j // ¬j ≤ i} ↦ P j) (P i)

/-- The canonical projection onto the standard quotient. -/
noncomputable def standardQuotientπ : P i ⟶ standardQuotient P i :=
  Module.traceQuotientπ (fun j : {j // ¬j ≤ i} ↦ P j) (P i)

/-- The trace projection for the excluded labels is the standard projection. -/
@[simp]
theorem traceQuotientπ_eq_standardQuotientπ :
    Module.traceQuotientπ (fun j : {j // ¬j ≤ i} ↦ P j) (P i) = standardQuotientπ P i :=
  (rfl)

/-- The underlying standard-quotient projection is the native quotient map. -/
@[simp]
theorem standardQuotientπ_hom :
    (standardQuotientπ P i).hom = (standardKernel P i).mkQ := by
  exact Module.traceQuotientπ_hom _ _

/-- The standard kernel is the kernel of the standard-quotient projection. -/
@[simp↓]
theorem ker_standardQuotientπ :
    LinearMap.ker (standardQuotientπ P i).hom = standardKernel P i := by
  rw [standardQuotientπ_hom, Submodule.ker_mkQ]

instance : Epi (standardQuotientπ P i) := by
  exact inferInstanceAs (Epi (Module.traceQuotientπ (fun j : {j // ¬j ≤ i} ↦ P j) (P i)))

/-- The standard projection commutes with maps induced by the excluded family. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_traceQuotientMap {N : ModuleCat.{v} R} (g : P i ⟶ N) :
    standardQuotientπ P i ≫ Module.traceQuotientMap (fun j : {j // ¬j ≤ i} ↦ P j) g =
      g ≫ Module.traceQuotientπ (fun j : {j // ¬j ≤ i} ↦ P j) N := by
  rw [← traceQuotientπ_eq_standardQuotientπ, Module.traceQuotientπ_map]

/-- If every map from an excluded module to `P i` vanishes, the trace comparison inverts the
standard projection. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_traceQuotientIso_hom
    (h : ∀ j : {j // ¬j ≤ i}, ∀ f : P j ⟶ P i, f = 0) :
    standardQuotientπ P i ≫
      (Module.traceQuotientIso (fun j : {j // ¬j ≤ i} ↦ P j) (P i) h).hom = 𝟙 (P i) := by
  rw [← traceQuotientπ_eq_standardQuotientπ, Module.traceQuotientπ_traceQuotientIso_hom]

/-- A map kills the standard kernel exactly when it kills every map from an excluded label. -/
theorem standardKernel_le_ker_iff {N : ModuleCat.{v} R} (g : P i ⟶ N) :
    standardKernel P i ≤ LinearMap.ker g.hom ↔
      ∀ j, ¬j ≤ i → ∀ f : P j ⟶ P i, f ≫ g = 0 := by
  simpa only [standardKernel_def, Subtype.forall] using
    Module.traceFamily_le_ker_iff_comp_eq_zero (fun j : {j // ¬j ≤ i} ↦ P j) (P i) N g

/-- Every map into a target receiving no maps from excluded labels descends to the standard
quotient. -/
noncomputable def standardQuotientLift (N : ModuleCat.{v} R)
    (hN : ∀ j, ¬j ≤ i → ∀ f : P j ⟶ N, f = 0) (g : P i ⟶ N) :
    standardQuotient P i ⟶ N :=
  Module.traceQuotientLift (fun j : {j // ¬j ≤ i} ↦ P j) (P i) N
    (fun j ↦ hN j j.property) g

/-- The trace quotient lift for the excluded labels is the standard quotient lift. -/
@[simp]
theorem traceQuotientLift_eq_standardQuotientLift (N : ModuleCat.{v} R)
    (hN : ∀ j : {j // ¬j ≤ i}, ∀ f : P j ⟶ N, f = 0) (g : P i ⟶ N) :
    Module.traceQuotientLift (fun j : {j // ¬j ≤ i} ↦ P j) (P i) N hN g =
      standardQuotientLift P i N (fun j hj ↦ hN ⟨j, hj⟩) g :=
  (rfl)

/-- The underlying map of the standard quotient lift is the native quotient lift. -/
@[simp]
theorem standardQuotientLift_hom (N : ModuleCat.{v} R)
    (hN : ∀ j, ¬j ≤ i → ∀ f : P j ⟶ N, f = 0) (g : P i ⟶ N) :
    (standardQuotientLift P i N hN g).hom =
      (standardKernel P i).liftQ g.hom
        ((standardKernel_le_ker_iff P i g).2 fun j hji f ↦ hN j hji (f ≫ g)) := by
  exact Module.traceQuotientLift_hom (fun j : {j // ¬j ≤ i} ↦ P j) (P i) N
    (fun j ↦ hN j j.property) g

/-- The descended map recovers the original map on precomposition with the projection. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_lift (N : ModuleCat.{v} R)
    (hN : ∀ j, ¬j ≤ i → ∀ f : P j ⟶ N, f = 0) (g : P i ⟶ N) :
    standardQuotientπ P i ≫ standardQuotientLift P i N hN g = g := by
  exact Module.traceQuotientπ_lift _ _ _ _ g

/-- Maps into a target receiving no maps from excluded labels have unique descended maps. -/
theorem existsUnique_standardQuotientπ_comp_eq (N : ModuleCat.{v} R)
    (hN : ∀ j, ¬j ≤ i → ∀ f : P j ⟶ N, f = 0) (g : P i ⟶ N) :
    ∃! f : standardQuotient P i ⟶ N, standardQuotientπ P i ≫ f = g :=
  Module.existsUnique_traceQuotientπ_comp_eq (fun j : {j // ¬j ≤ i} ↦ P j) (P i) N
    (fun j ↦ hN j j.property) g

/-- Precomposition with the quotient projection identifies maps out of the standard quotient
with maps out of `P i`, when the target receives no maps from the excluded labels. -/
noncomputable def standardQuotientHomEquiv (N : ModuleCat.{v} R)
    (hN : ∀ j, ¬j ≤ i → ∀ f : P j ⟶ N, f = 0) :
    (standardQuotient P i ⟶ N) ≃+ (P i ⟶ N) :=
  Module.traceQuotientHomEquiv (fun j : {j // ¬j ≤ i} ↦ P j) (P i) N
    (fun j ↦ hN j j.property)

/-- The trace quotient Hom equivalence for the excluded labels is the standard one. -/
@[simp]
theorem traceQuotientHomEquiv_eq_standardQuotientHomEquiv (N : ModuleCat.{v} R)
    (hN : ∀ j : {j // ¬j ≤ i}, ∀ f : P j ⟶ N, f = 0) :
    Module.traceQuotientHomEquiv (fun j : {j // ¬j ≤ i} ↦ P j) (P i) N hN =
      standardQuotientHomEquiv P i N (fun j hj ↦ hN ⟨j, hj⟩) :=
  (rfl)

/-- The forward map of the universal property is precomposition with the projection. -/
@[simp]
theorem standardQuotientHomEquiv_apply (N : ModuleCat.{v} R)
    (hN : ∀ j, ¬j ≤ i → ∀ f : P j ⟶ N, f = 0)
    (f : standardQuotient P i ⟶ N) :
    standardQuotientHomEquiv P i N hN f = standardQuotientπ P i ≫ f := by
  exact Module.traceQuotientHomEquiv_apply _ _ _ _ f

/-- The inverse universal map sends a morphism to its lift from the standard quotient. -/
@[simp]
theorem standardQuotientHomEquiv_symm_apply (N : ModuleCat.{v} R)
    (hN : ∀ j, ¬j ≤ i → ∀ f : P j ⟶ N, f = 0) (g : P i ⟶ N) :
    (standardQuotientHomEquiv P i N hN).symm g = standardQuotientLift P i N hN g := by
  exact Module.traceQuotientHomEquiv_symm_apply _ _ _ _ g

/-- A map from an excluded module to the standard quotient vanishes if it factors
through a projective module. The excluded module itself need not be projective. -/
theorem comp_standardQuotient_eq_zero {i j : I} (hji : ¬ j ≤ i)
    {M : ModuleCat.{v} R} [Projective M] (f : P j ⟶ M) (g : M ⟶ standardQuotient P i) :
    f ≫ g = 0 :=
  Module.comp_eq_zero_of_traceFamily_le_ker (fun j : {j // ¬j ≤ i} ↦ P j)
    (standardQuotientπ P i) (ker_standardQuotientπ P i).ge ⟨j, hji⟩ f g

/-- An excluded projective module has no nonzero map to the standard quotient. Projectivity
is required only of this excluded source, not of `P i` or the rest of the family. -/
theorem hom_standardQuotient_eq_zero (j : I) (hji : ¬j ≤ i)
    [Projective (P j)] (f : P j ⟶ standardQuotient P i) : f = 0 :=
  Module.hom_traceQuotient_eq_zero (fun j : {j // ¬j ≤ i} ↦ P j) (P i) ⟨j, hji⟩ f

/-- A nonzero map between standard quotients forces the source label to be at most the target
label when the module at the source label is projective. -/
theorem le_of_standardQuotient_hom_ne_zero (P : I → ModuleCat.{v} R) {i j : I}
    [Projective (P i)]
    {f : standardQuotient P i ⟶ standardQuotient P j} (hf : f ≠ 0) : i ≤ j := by
  by_contra hij
  exact hf ((Limits.comp_eq_zero_iff_of_epi (standardQuotientπ P i)).1
    (hom_standardQuotient_eq_zero P j i hij (standardQuotientπ P i ≫ f)))

end

section

variable [Preorder I] (P : I → ModuleCat.{v} R) {i j : I} [Projective (P i)]

/-- Outside the strict upper set of `i`, every map to the standard at `j` kills the
standard kernel at `i`. For incomparable labels the map itself vanishes. -/
theorem standardKernel_le_ker_of_not_lt (hij : ¬ i < j)
    (g : P i ⟶ standardQuotient P j) :
    standardKernel P i ≤ LinearMap.ker g.hom := by
  rw [standardKernel_le_ker_iff]
  intro k hk f
  by_cases h : i ≤ j
  · have hji : j ≤ i := of_not_not fun hn ↦ hij (lt_of_le_not_ge h hn)
    exact comp_standardQuotient_eq_zero P (fun hkj ↦ hk (hkj.trans hji)) f g
  · rw [hom_standardQuotient_eq_zero P j i h g, Limits.comp_zero]

end

variable [LE I] (P : I → ModuleCat.{v} R) (i : I)

/-- A surjective map whose kernel is the standard kernel presents the standard quotient. -/
noncomputable def standardQuotientIsoOfKerEq {N : ModuleCat.{v} R} (g : P i ⟶ N) [Epi g]
    (hg : LinearMap.ker g.hom = standardKernel P i) : standardQuotient P i ≅ N :=
  ((Submodule.quotEquivOfEq _ _ hg.symm).trans
    (g.hom.quotKerEquivOfSurjective ((ModuleCat.epi_iff_surjective g).1 inferInstance))).toModuleIso

/-- The recognition isomorphism is induced by the given surjection. -/
@[simp]
theorem standardQuotientIsoOfKerEq_hom {N : ModuleCat.{v} R} (g : P i ⟶ N) [Epi g]
    (hg : LinearMap.ker g.hom = standardKernel P i) :
    (standardQuotientIsoOfKerEq P i g hg).hom.hom = (standardKernel P i).liftQ g.hom hg.ge := by
  apply Submodule.quot_hom_ext
  intro x
  simp only [standardQuotientIsoOfKerEq, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, Submodule.liftQ_apply]

/-- The quotient recognition isomorphism commutes with the given surjection. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_standardQuotientIsoOfKerEq_hom {N : ModuleCat.{v} R}
    (g : P i ⟶ N) [Epi g] (hg : LinearMap.ker g.hom = standardKernel P i) :
    standardQuotientπ P i ≫ (standardQuotientIsoOfKerEq P i g hg).hom = g := by
  ext x
  simp

/-- For a projective at `i`, an embedding of another standard quotient into the one
at `i` forces reverse inclusion of their defining kernels in `P i`. -/
theorem standardKernel_le_of_mono_standardQuotient (s : I → I → Prop) [Projective (P i)]
    (e : @standardQuotient R _ I ⟨s⟩ P i ⟶ standardQuotient P i) [Mono e] :
    standardKernel P i ≤ @standardKernel R _ I ⟨s⟩ P i := by
  rw [← @ker_standardQuotientπ R _ I ⟨s⟩, standardKernel_le_ker_iff]
  intro j hj g
  apply Limits.zero_of_comp_mono e
  rw [Category.assoc]
  exact comp_standardQuotient_eq_zero P hj g (@standardQuotientπ R _ I ⟨s⟩ P i ≫ e)

/-- Two standard quotients of the same projective are isomorphic exactly when their
kernels coincide. The isomorphism need not respect the projections. -/
theorem nonempty_iso_standardQuotient_iff_standardKernel_eq (P : I → ModuleCat.{v} R)
    (s : I → I → Prop) (i : I) [Projective (P i)] :
    Nonempty (standardQuotient P i ≅ @standardQuotient R _ I ⟨s⟩ P i) ↔
      standardKernel P i = @standardKernel R _ I ⟨s⟩ P i := by
  constructor
  · rintro ⟨e⟩
    exact le_antisymm (standardKernel_le_of_mono_standardQuotient P i s e.inv)
      (@standardKernel_le_of_mono_standardQuotient R _ I ⟨s⟩ P i (· ≤ ·) _ e.hom _)
  · intro h
    exact ⟨standardQuotientIsoOfKerEq P i (@standardQuotientπ R _ I ⟨s⟩ P i)
      ((@ker_standardQuotientπ R _ I ⟨s⟩ P i).trans h.symm)⟩

variable {P i}

/-- Isomorphisms of the chosen modules carry the standard kernels onto each other. -/
theorem map_standardKernel {P' : I → ModuleCat.{v} R} (e : ∀ j, P j ≅ P' j) (i : I) :
    (standardKernel P i).map (e i).hom.hom = standardKernel P' i := by
  rw [standardKernel_def, standardKernel_def, ← Iso.toLinearMap_toLinearEquiv,
    Module.map_traceFamily_linearEquiv]
  exact Module.traceFamily_congr R _ _ (fun j : {j // ¬j ≤ i} ↦ (e j).toLinearEquiv)

/-- Pointwise isomorphisms of a family induce isomorphisms of its standard quotients. -/
noncomputable def standardQuotientIso {P' : I → ModuleCat.{v} R}
    (e : ∀ j, P j ≅ P' j) (i : I) : standardQuotient P i ≅ standardQuotient P' i :=
  (Submodule.Quotient.equiv _ _ (e i).toLinearEquiv (map_standardKernel e i)).toModuleIso

/-- The standard quotient isomorphism is induced by the given map at the label. -/
@[simp]
theorem standardQuotientIso_hom {P' : I → ModuleCat.{v} R}
    (e : ∀ j, P j ≅ P' j) (i : I) :
    (standardQuotientIso e i).hom.hom = (standardKernel P i).mapQ (standardKernel P' i)
      (e i).hom.hom (Submodule.map_le_iff_le_comap.1 (map_standardKernel e i).le) := by
  apply LinearMap.ext
  intro x
  simpa only [standardQuotientIso, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, Iso.toLinearMap_toLinearEquiv] using
    Submodule.Quotient.equiv_apply _ _ (e i).toLinearEquiv (map_standardKernel e i) x

/-- The standard quotient comparison is induced by the selected isomorphism at the label. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_standardQuotientIso_hom {P' : I → ModuleCat.{v} R}
    (e : ∀ j, P j ≅ P' j) (i : I) :
    standardQuotientπ P i ≫ (standardQuotientIso e i).hom =
      (e i).hom ≫ standardQuotientπ P' i := by
  ext x
  simp

variable {J : Type w'} [LE J]

/-- A surjective relabelling preserving comparison with the chosen label does not change the
standard kernel. An order isomorphism supplies these hypotheses, but repeated labels are allowed. -/
theorem standardKernel_comp_of_surjective (e : J → I) (he : Function.Surjective e)
    (P : I → ModuleCat.{v} R) (i : J) (hi : ∀ j, e j ≤ e i ↔ j ≤ i) :
    standardKernel (P ∘ e) i = standardKernel P (e i) := by
  let e' : {j : J // ¬j ≤ i} → {j : I // ¬j ≤ e i} :=
    fun j ↦ ⟨e j, fun h ↦ j.property ((hi j).1 h)⟩
  have he' : Function.Surjective e' := by
    rintro ⟨j, hj⟩
    obtain ⟨k, rfl⟩ := he j
    exact ⟨⟨k, fun h ↦ hj ((hi k).2 h)⟩, rfl⟩
  simpa only [standardKernel_def, Function.comp_def, e'] using
    Module.traceFamily_comp_of_surjective R
      (fun j : {j : I // ¬j ≤ e i} ↦ ↥(P j)) (P (e i)) e' he'

/-- A surjective relabelling preserving comparison with the chosen label preserves its standard
quotient. In particular, the construction is invariant under order isomorphisms. -/
noncomputable def standardQuotientReindexIso (e : J → I) (he : Function.Surjective e)
    (P : I → ModuleCat.{v} R) (i : J) (hi : ∀ j, e j ≤ e i ↔ j ≤ i) :
    standardQuotient (P ∘ e) i ≅ standardQuotient P (e i) :=
  (Submodule.quotEquivOfEq _ _ (standardKernel_comp_of_surjective e he P i hi)).toModuleIso

/-- The reindexing comparison is induced by equality of the standard kernels. -/
@[simp]
theorem standardQuotientReindexIso_hom (e : J → I) (he : Function.Surjective e)
    (P : I → ModuleCat.{v} R) (i : J) (hi : ∀ j, e j ≤ e i ↔ j ≤ i) :
    (standardQuotientReindexIso e he P i hi).hom.hom =
      (Submodule.quotEquivOfEq _ _
        (standardKernel_comp_of_surjective e he P i hi)).toLinearMap := by
  rw [standardQuotientReindexIso, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]

/-- The reindexing comparison commutes with the quotient projection. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_standardQuotientReindexIso_hom (e : J → I)
    (he : Function.Surjective e) (P : I → ModuleCat.{v} R) (i : J)
    (hi : ∀ j, e j ≤ e i ↔ j ≤ i) :
    standardQuotientπ (P ∘ e) i ≫ (standardQuotientReindexIso e he P i hi).hom =
      standardQuotientπ P (e i) := by
  ext x
  simp

end TauCeti.StratifiedAlgebras
