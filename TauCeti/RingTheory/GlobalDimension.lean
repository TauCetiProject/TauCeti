/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
public import TauCeti.CategoryTheory.Abelian.GlobalDimension
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Algebra.Module.PseudoCoherent.FaithfullyFlat
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Universe
import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
import TauCeti.RingTheory.FractionalIdeal.Projective
import TauCeti.RingTheory.Regular.ProjectiveDimension
import TauCeti.RingTheory.SimpleModule.InjectiveProjective

/-!
# The global dimension of a ring

The (left) global dimension of a ring `R` is the supremum of the projective dimensions of all
`R`-modules (Stacks, Definition 10.109.10 (00O6)). It is the invariant through which Serre's
theorem characterizes regular local rings: a Noetherian local ring is regular iff its global
dimension is finite, and then it equals the Krull dimension.

## Main definitions

* `TauCeti.globalDimension R`: the supremum of `CategoryTheory.projectiveDimension M` over all
  `M : ModuleCat.{v} R`, via `CategoryTheory.Abelian.globalDimension`. It is `⊥` exactly for
  the zero ring.

## Main results

* `ModuleCat.hasProjectiveDimensionLE_of_quotients`: if the cyclic modules `R ⧸ I`, for all left
  ideals `I`, have projective dimension at most `n` in a module universe `v` in which `R` is small,
  then so does every `R`-module in that universe. This specializes
  `TauCeti.ModCat.globalDimension_le_iff_cyclic` to the one-object category of the opposite ring.
* `TauCeti.globalDimension_le_tfae`: it suffices to bound the projective dimensions of the finite
  modules, or only of the cyclic modules `R ⧸ I` (Stacks, Lemma 10.109.12 (065T)).
* `TauCeti.globalDimension_eq_iSup_cyclic`, `TauCeti.globalDimension_eq_iSup_finite`:
  **Auslander's theorem**, the global dimension is the supremum of the projective dimensions of
  the cyclic modules `R ⧸ I`, and also of the finite modules.
* `Submonoid.globalDimension_localization_le`: localization does not increase the global dimension
  (Stacks, Lemma 10.109.13 (00O8)).
* `TauCeti.globalDimension_le_of_faithfullyFlat`: a noetherian ring has global dimension at most
  that of any faithfully flat algebra over it.
* `TauCeti.globalDimension_eq_zero_iff`: a ring has global dimension zero exactly when it is a
  nonzero semisimple ring, for instance a field.
* `TauCeti.globalDimension_eq_one_iff_not_isSemisimpleRing`: a ring of global dimension at most
  one has global dimension one exactly when it is not semisimple.
* `TauCeti.globalDimension_eq_globalDimension`: the global dimension does not depend on the
  universe of the modules.
* `TauCeti.globalDimension_le_succ_iff_forall_hasProjectiveDimensionLE`: a ring has global
  dimension at most `n + 1` exactly when its left ideals have projective dimension at most `n`, and
  `Submodule.hasProjectiveDimensionLE_of_globalDimension_le`: then every submodule of a projective
  module has projective dimension at most `n`.
* `TauCeti.globalDimension_le_one_iff_forall_projective`: a ring has global dimension at most one
  exactly when its left ideals are projective modules, and
  `Submodule.projective_of_globalDimension_le_one`: then every submodule of a projective module is
  projective.
* `TauCeti.globalDimension_le_one_of_isDedekindDomain`,
  `TauCeti.globalDimension_eq_one_of_isDedekindDomain`: a Dedekind domain has global dimension at
  most one, and exactly one when it is not a field, for instance `ℤ` or the ring of integers of a
  number field.
* `TauCeti.Module.IsFPD.of_globalDimension_le`: over a coherent ring of global dimension at most
  `d`, every finitely presented module has a resolution of length at most `d` by finitely
  generated projective modules.

## Implementation notes

The definition follows the supremum form of Nailin Guan's Mathlib pull request
[mathlib4#29558](https://github.com/leanprover-community/mathlib4/pull/29558), including its
universe parameter `v` for the category of modules.

## References

* [Stacks Project, Section 10.109](https://stacks.math.columbia.edu/tag/00O6), Projective
  dimension: Definition 10.109.10 (00O6) and Lemmas 10.109.12 (065T) and 10.109.13 (00O8).
* M. Auslander, *On the dimension of modules and algebras III. Global dimension*, Nagoya Math. J.
  9 (1955), 67–77, Theorem 1.
-/

public section

universe v v' u

open CategoryTheory

namespace TauCeti

section Ring

variable (R : Type u) [Ring R]

/-- The **global dimension** of a ring `R`: the supremum of the projective dimensions of all
`R`-modules in `ModuleCat.{v} R`. Stacks, Definition 10.109.10 (00O6). -/
@[stacks 00O6]
noncomputable abbrev globalDimension : WithBot ℕ∞ :=
  Abelian.globalDimension (ModuleCat.{v} R)

/-- Only the zero ring has global dimension `⊥`. -/
@[simp]
theorem globalDimension_eq_bot_iff [Small.{v} R] :
    globalDimension.{v} R = ⊥ ↔ Subsingleton R := by
  simp only [Abelian.globalDimension_eq_bot_iff,
    ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h ↦ (equivShrink.{v} R).subsingleton_congr.mpr (h (ModuleCat.of R (Shrink.{v} R))),
    fun _ M ↦ Module.subsingleton R M⟩

/-- **Auslander's theorem: the global dimension is the supremum over cyclic modules.** The global
dimension of `R` is the supremum of the projective dimensions of the cyclic modules `R ⧸ I`, for
`I` a left ideal. M. Auslander, *On the dimension of modules and algebras III*, Theorem 1. -/
theorem globalDimension_eq_iSup_cyclic [Small.{v} R] :
    globalDimension.{v} R =
      ⨆ I : Ideal R, projectiveDimension (ModuleCat.of R (Shrink.{v} (R ⧸ I))) := by
  refine le_antisymm ?_ (iSup_le fun I ↦ Abelian.projectiveDimension_le_globalDimension _)
  let S := Shrink.{v} R
  let E : ModuleCat.{v} S ≌ ModuleCat.{v} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv (Shrink.ringEquiv.{v} R).symm
  let F := moduleCatEquivModCat.{v} S
  unfold globalDimension
  rw [← E.globalDimension_eq, globalDimension_moduleCat_eq_singleObj,
    ModCat.globalDimension_eq_iSup_cyclic]
  refine iSup₂_le fun X I ↦ ?_
  obtain rfl : X = SingleObj.star Sᵐᵒᵖ := Subsingleton.elim _ _
  -- Transport the quotient map of the representable to a surjection from the regular module.
  let q : ModuleCat.of S S ⟶ F.inverse.obj (Limits.cokernel I.arrow) :=
    F.unitIso.hom.app _ ≫ F.inverse.map
      ((moduleCatEquivModCatSelfIso S).hom ≫ Limits.cokernel.π I.arrow)
  have : Epi q := by dsimp [q]; infer_instance
  obtain ⟨J, ⟨j⟩⟩ := (Shrink.ringEquiv.{v} R).symm.toRingHom
    |>.exists_restrictScalars_linearEquiv_quotient (Shrink.ringEquiv.{v} R).symm.surjective
      q.hom ((ModuleCat.epi_iff_surjective q).mp this)
  have e : ModuleCat.of R (Shrink.{v} (R ⧸ J)) ≅
      E.functor.obj (F.inverse.obj (Limits.cokernel I.arrow)) := by
    dsimp only [E, ModuleCat.restrictScalarsEquivalenceOfRingEquiv_functor]
    exact ((Shrink.linearEquiv.{v} R (R ⧸ J)).trans j).toModuleIso
  calc
    projectiveDimension (Limits.cokernel I.arrow) =
        projectiveDimension (F.inverse.obj (Limits.cokernel I.arrow)) :=
      (F.symm.projectiveDimension_functor_obj _).symm
    _ = projectiveDimension (E.functor.obj (F.inverse.obj (Limits.cokernel I.arrow))) :=
      (E.projectiveDimension_functor_obj _).symm
    _ = projectiveDimension (ModuleCat.of R (Shrink.{v} (R ⧸ J))) :=
      (projectiveDimension_eq_of_iso e).symm
    _ ≤ _ := le_iSup (fun I : Ideal R ↦ projectiveDimension
      (ModuleCat.of R (Shrink.{v} (R ⧸ I)))) J

variable {R} in
/-- **Global dimension is detected by cyclic modules.** Let `v` be a module universe in which `R`
is small. If for every left ideal `I` the cyclic module `R ⧸ I` has projective dimension at most
`n`, then every `R`-module in `ModuleCat.{v} R` has projective dimension at most `n`. This
specializes `TauCeti.ModCat.globalDimension_le_iff_cyclic` to the one-object category of the
opposite ring. Stacks, Lemma 10.109.12 (065T). -/
theorem _root_.ModuleCat.hasProjectiveDimensionLE_of_quotients [Small.{v} R] (n : ℕ)
    (h : ∀ I : Ideal R, HasProjectiveDimensionLE (ModuleCat.of R (Shrink.{v} (R ⧸ I))) n)
    (M : ModuleCat.{v} R) : HasProjectiveDimensionLE M n := by
  refine (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ n).mp ?_ M
  calc
    globalDimension.{v} R =
        ⨆ I : Ideal R, projectiveDimension (ModuleCat.of R (Shrink.{v} (R ⧸ I))) :=
      globalDimension_eq_iSup_cyclic R
    _ ≤ n := iSup_le fun I ↦ (projectiveDimension_le_iff _ n).2 (h I)

/-- **The global dimension is detected on finite and on cyclic modules.** For a natural number
`n`, the following are equivalent: the global dimension of `R` is at most `n`; every finite
`R`-module has projective dimension at most `n`; every cyclic module `R ⧸ I` has projective
dimension at most `n`. Stacks, Lemma 10.109.12 (065T). -/
@[stacks 065T]
theorem globalDimension_le_tfae [Small.{v} R] (n : ℕ) :
    [globalDimension.{v} R ≤ n,
      ∀ M : ModuleCat.{v} R, Module.Finite R M → HasProjectiveDimensionLE M n,
      ∀ I : Ideal R, HasProjectiveDimensionLE (ModuleCat.of R (Shrink.{v} (R ⧸ I))) n].TFAE := by
  tfae_have 1 → 2 := fun h M _ ↦
    (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE (ModuleCat R) n).mp h M
  tfae_have 2 → 3 := fun h I ↦
    h _ (Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ I)).symm)
  tfae_have 3 → 1 := fun h ↦
    (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE (ModuleCat R) n).mpr
      (ModuleCat.hasProjectiveDimensionLE_of_quotients n h)
  tfae_finish

/-- **The global dimension is the supremum over finite modules.** The global dimension of `R` is
the supremum of the projective dimensions of the finite `R`-modules: this supremum lies between the
one over the cyclic modules (`TauCeti.globalDimension_eq_iSup_cyclic`) and the one over all
modules. -/
theorem globalDimension_eq_iSup_finite [Small.{v} R] :
    globalDimension.{v} R =
      ⨆ (M : ModuleCat.{v} R) (_ : Module.Finite R M), projectiveDimension M := by
  refine le_antisymm ?_ (iSup₂_le fun M _ ↦ Abelian.projectiveDimension_le_globalDimension M)
  rw [globalDimension_eq_iSup_cyclic]
  exact iSup_le fun I ↦ le_iSup₂_of_le (ModuleCat.of R (Shrink.{v} (R ⧸ I)))
    (Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ I)).symm) le_rfl

/-- A nonzero semisimple ring, for instance a field or a division ring, has global dimension
zero: every module over it is projective. -/
theorem globalDimension_eq_zero_of_isSemisimpleRing [IsSemisimpleRing R] [Nontrivial R]
    [Small.{v} R] : globalDimension.{v} R = 0 := by
  refine le_antisymm ((Abelian.globalDimension_le_iff _ _).2 fun M ↦ ?_) ?_
  · have := Module.projective_of_isSemisimpleRing R M
    exact Projective.projectiveDimension_le_zero M
  · have hR : ¬ Limits.IsZero (ModuleCat.of R (Shrink.{v} R)) := by
      rw [ModuleCat.isZero_iff_subsingleton, ← (equivShrink.{v} R).subsingleton_congr]
      exact not_subsingleton R
    exact ((projectiveDimension_ge_zero_iff _).mpr hR).trans
      (Abelian.projectiveDimension_le_globalDimension _)

/-- **The global dimension does not depend on the universe of the modules**, as long as the ring
is small in both universes. -/
theorem globalDimension_eq_globalDimension [Small.{v} R] [Small.{v'} R] :
    globalDimension.{v} R = globalDimension.{v'} R := by
  calc
    _ = Abelian.globalDimension (ModCat.{v} (SingleObj Rᵐᵒᵖ)) :=
      globalDimension_moduleCat_eq_singleObj R
    _ = Abelian.globalDimension (ModCat.{v'} (SingleObj Rᵐᵒᵖ)) :=
      ModCat.globalDimension_eq_globalDimension _
    _ = _ := (globalDimension_moduleCat_eq_singleObj R).symm

/-- **A ring has global dimension zero exactly when it is a nonzero semisimple ring.** If every
module is projective, then so is every cyclic module `R ⧸ I`, which makes `R` semisimple
(`TauCeti.isSemisimpleRing_of_forall_isMaximal_projective_quotient`). -/
theorem globalDimension_eq_zero_iff [Small.{v} R] :
    globalDimension.{v} R = 0 ↔ IsSemisimpleRing R ∧ Nontrivial R := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ globalDimension_eq_zero_of_isSemisimpleRing R⟩
  · rw [globalDimension_eq_globalDimension.{v, u}] at h
    have h₀ := ((globalDimension_le_tfae.{u} R 0).out 1 3).mp h.le
    refine isSemisimpleRing_of_forall_isMaximal_projective_quotient fun I _ ↦ ?_
    have := (projective_iff_hasProjectiveDimensionLE_zero _).mpr (h₀ I)
    have := ModuleCat.projective_of_module_projective (ModuleCat.of R (Shrink.{u} (R ⧸ I)))
    exact .of_equiv (Shrink.linearEquiv.{u} R (R ⧸ I))
  · by_contra hR
    rw [not_nontrivial_iff_subsingleton, ← globalDimension_eq_bot_iff.{v}] at hR
    exact WithBot.bot_ne_zero (hR.symm.trans h)

/-- **A left hereditary ring has global dimension one exactly when it is not semisimple.** If `R`
has global dimension at most `1`, the only other values are `⊥`, for the zero ring
(`TauCeti.globalDimension_eq_bot_iff`), and `0`, for nonzero semisimple rings
(`TauCeti.globalDimension_eq_zero_iff`), so the global dimension is at most `0` exactly when `R`
is semisimple. -/
theorem globalDimension_eq_one_iff_not_isSemisimpleRing [Small.{v} R]
    (h : globalDimension.{v} R ≤ 1) :
    globalDimension.{v} R = 1 ↔ ¬ IsSemisimpleRing R := by
  have h₀ : globalDimension.{v} R ≤ 0 ↔ IsSemisimpleRing R := by
    rw [le_iff_lt_or_eq, WithBot.lt_zero_iff_eq_bot, globalDimension_eq_bot_iff,
      globalDimension_eq_zero_iff]
    exact ⟨Or.rec (fun _ ↦ inferInstance) And.left, fun _ ↦
      (subsingleton_or_nontrivial R).imp_right (⟨‹_›, ·⟩)⟩
  exact ⟨fun h₁ hR ↦ zero_lt_one.not_ge (h₁ ▸ h₀.2 hR), fun hR ↦
    h.antisymm ((WithBot.one_le_iff_pos _).2 (not_le.1 (hR ∘ h₀.1)))⟩

variable {R} in
/-- **Submodules of projective modules lose one dimension.** If the global dimension of `R` is at
most `n + 1`, then every submodule `N` of a projective `R`-module `P` has projective dimension at
most `n`: the quotient `P ⧸ N` has projective dimension at most `n + 1`. -/
theorem _root_.Submodule.hasProjectiveDimensionLE_of_globalDimension_le {n : ℕ}
    (h : globalDimension.{v} R ≤ (n + 1 : ℕ)) {P : Type v} [AddCommGroup P] [Module R P]
    [Module.Projective R P] (N : Submodule R P) :
    HasProjectiveDimensionLE (ModuleCat.of R N) n := by
  have hq := (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ (n + 1)).mp h
    (ModuleCat.of R (P ⧸ N))
  rwa [N.mkQ.hasProjectiveDimensionLE_succ_iff_ker N.mkQ_surjective, N.ker_mkQ] at hq

/-- **The global dimension is at most `n + 1` exactly when the left ideals have projective
dimension at most `n`**: the cyclic module `R ⧸ I` has projective dimension at most `n + 1`
exactly when the kernel `I` of the quotient map `R → R ⧸ I` has projective dimension at most
`n`. -/
theorem globalDimension_le_succ_iff_forall_hasProjectiveDimensionLE [Small.{v} R] (n : ℕ) :
    globalDimension.{v} R ≤ (n + 1 : ℕ) ↔
      ∀ I : Ideal R, HasProjectiveDimensionLE (ModuleCat.of R I) n := by
  rw [globalDimension_eq_globalDimension.{v, u}]
  refine ⟨fun h I ↦ I.hasProjectiveDimensionLE_of_globalDimension_le h, fun h ↦ ?_⟩
  refine ((globalDimension_le_tfae.{u} R (n + 1)).out 1 3).mpr fun (I : Ideal R) ↦ ?_
  have hq : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) (n + 1) := by
    rw [I.mkQ.hasProjectiveDimensionLE_succ_iff_ker I.mkQ_surjective, I.ker_mkQ]
    exact h I
  exact hasProjectiveDimensionLT_of_iso (Shrink.linearEquiv.{u} R (R ⧸ I)).toModuleIso.symm _

/-- **A ring has global dimension at most one exactly when its left ideals are projective**, that
is, when it is left hereditary. This is the case `n = 0` of
`TauCeti.globalDimension_le_succ_iff_forall_hasProjectiveDimensionLE`. -/
theorem globalDimension_le_one_iff_forall_projective [Small.{v} R] :
    globalDimension.{v} R ≤ 1 ↔ ∀ I : Ideal R, Module.Projective R I := by
  refine (globalDimension_le_succ_iff_forall_hasProjectiveDimensionLE R 0).trans
    (forall_congr' fun I ↦ ?_)
  rw [← projective_iff_hasProjectiveDimensionLE_zero]
  exact ⟨fun _ ↦ ModuleCat.projective_of_module_projective (ModuleCat.of R I),
    fun _ ↦ inferInstance⟩

variable {R} in
/-- **Submodules of projective modules over a ring of global dimension at most one are
projective.** This is the case `n = 0` of
`Submodule.hasProjectiveDimensionLE_of_globalDimension_le`. -/
theorem _root_.Submodule.projective_of_globalDimension_le_one [Small.{v} R]
    (h : globalDimension.{v} R ≤ 1) {P : Type v} [AddCommGroup P] [Module R P]
    [Module.Projective R P] (N : Submodule R P) :
    Module.Projective R N := by
  have := (projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of R N)).mpr
    (N.hasProjectiveDimensionLE_of_globalDimension_le (n := 0) (by exact_mod_cast h))
  exact ModuleCat.projective_of_module_projective (ModuleCat.of R N)

variable {R} in
/-- **Finite projective resolutions over a coherent ring of bounded global dimension.** If `R` is
a coherent ring of global dimension at most `d`, every finitely presented `R`-module has a
resolution `0 → P_d → ⋯ → P₀ → M → 0` by finitely generated projective modules. -/
theorem Module.IsFPD.of_globalDimension_le [IsCoherentRing R] [Small.{v} R] {d : ℕ}
    (hR : globalDimension.{v} R ≤ d) (M : Type v') [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] : Module.IsFPD R M d := by
  rw [globalDimension_eq_globalDimension.{v, u}] at hR
  have : Small.{u} M := Module.Finite.small.{u} R M
  let e := Shrink.linearEquiv.{u} R M
  have : Module.FinitePresentation R (Shrink.{u} M) := .of_equiv e.symm
  exact (isFPD_iff_hasProjectiveDimensionLE_of_isCoherentRing.mpr
    ((Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ d).mp hR
      (ModuleCat.of R (Shrink.{u} M)))).of_equiv e

end Ring

section CommRing

variable {R : Type u} [CommRing R]

/-- **Localization does not increase the global dimension.** For a submonoid `S` of `R`, the
global dimension of `S⁻¹R` is at most that of `R`. Stacks, Lemma 10.109.13 (00O8). -/
@[stacks 00O8]
theorem _root_.Submonoid.globalDimension_localization_le [Small.{v} R] (S : Submonoid R) :
    globalDimension.{v} (Localization S) ≤ globalDimension.{v} R := by
  refine (Abelian.globalDimension_le_iff _ _).2 fun N ↦ ?_
  let : Module R N := Module.compHom N (algebraMap R (Localization S))
  have : IsScalarTower R (Localization S) N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have := isLocalizedModule_id S N (Localization S)
  let M : ModuleCat.{v} R := ModuleCat.of R N
  let e : M.localizedModule S ≅ N := LinearEquiv.toModuleIso
    ((IsLocalizedModule.linearEquiv S (M.localizedModuleMkLinearMap S)
      (LinearMap.id : N →ₗ[R] N)).extendScalarsOfIsLocalization S (Localization S))
  rw [← projectiveDimension_eq_of_iso e]
  exact (ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule S M).trans
    (Abelian.projectiveDimension_le_globalDimension M)

/-- **Global dimension descends along faithfully flat algebras.** A noetherian ring `R` has global
dimension at most that of any faithfully flat `R`-algebra `S`: the projective dimension of a
finite `R`-module equals that of its base change to `S`
(`ModuleCat.hasProjectiveDimensionLE_baseChange_iff`), and finite modules detect the global
dimension. -/
theorem globalDimension_le_of_faithfullyFlat {S : Type u} [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [Module.FaithfullyFlat R S] :
    globalDimension.{u} R ≤ globalDimension.{u} S := by
  induction h : globalDimension.{u} S using WithBot.recBotCoe with
  | bot =>
    -- `S` is zero, and `R` embeds into `S`.
    have : Subsingleton S := (globalDimension_eq_bot_iff S).mp h
    have : Subsingleton R := (FaithfulSMul.algebraMap_injective R S).subsingleton
    exact ((globalDimension_eq_bot_iff R).mpr this).le
  | coe d =>
    induction d with
    | top => exact le_top
    | coe n =>
      refine ((globalDimension_le_tfae.{u} R n).out 2 1).mp ?_
      intro M _
      exact (ModuleCat.hasProjectiveDimensionLE_baseChange_iff .of_isNoetherianRing).mp
        ((Abelian.globalDimension_le_iff_hasProjectiveDimensionLE (ModuleCat S) n).mp h.le _)

/-- **A Dedekind domain has global dimension at most one**, its ideals being projective modules
(`Ideal.projective`). -/
theorem globalDimension_le_one_of_isDedekindDomain [IsDedekindDomain R] [Small.{v} R] :
    globalDimension.{v} R ≤ 1 :=
  (globalDimension_le_one_iff_forall_projective R).mpr fun _ ↦ inferInstance

/-- **A Dedekind domain that is not a field has global dimension one**, for instance `ℤ`, a
principal ideal domain that is not a field, or the ring of integers of a number field. A cyclic
module `R ⧸ (a)` with `a` a nonzero nonunit has projective dimension exactly one
(`ModuleCat.projectiveDimension_quotient_span_singleton_eq_one`). -/
theorem globalDimension_eq_one_of_isDedekindDomain [IsDedekindDomain R] [Small.{v} R]
    (hR : ¬ IsField R) : globalDimension.{v} R = 1 := by
  refine le_antisymm globalDimension_le_one_of_isDedekindDomain ?_
  obtain ⟨I, hbot, htop⟩ := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.mp hR
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot.ne'
  have ha' : ¬ IsUnit a := fun h ↦ htop.ne (I.eq_top_of_isUnit_mem ha h)
  exact (ModuleCat.projectiveDimension_quotient_span_singleton_eq_one
    (mem_nonZeroDivisors_of_ne_zero ha0) ha').symm.le.trans
    (Abelian.projectiveDimension_le_globalDimension _)

end CommRing

end TauCeti
