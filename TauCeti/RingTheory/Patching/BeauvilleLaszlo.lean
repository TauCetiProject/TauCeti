/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.FiniteProjective.Basic
public import TauCeti.RingTheory.Patching.Glueable
public import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.LinearCombination

/-!
# The Beauville–Laszlo theorem

Let `(R → R', f)` be a glueing pair (`TauCeti.GlueingPair`), let `R_f` be a localization of `R`
away from `f` and `R'_f` one of `R'` away from the image `f'` of `f`. A patching datum `D` over
the square `R → R'`, `R_f → R'_f` is an `R'`-module `M'`, an `R_f`-module `M₁` and an
isomorphism `α : R'_f ⊗[R'] M' ≃ R'_f ⊗[R_f] M₁`. Its module of sections is
`M = {(x, y) | α (1 ⊗ x) = 1 ⊗ y}`. This file proves that every patching datum is *effective*:
`M` is glueable (`TauCeti.IsGlueable`), the comparison maps `R' ⊗[R] M → M'` and
`R_f ⊗[R] M → M₁` are bijective, and the difference map `M' × M₁ → R'_f ⊗[R_f] M₁` is surjective
(Stacks, Tag 0BP2). Equivalently, the counit `Can (sections D) ⟶ D` of the adjunction
`Can ⊣ sections` is an isomorphism. Together with the recovery of glueable modules from their
canonical data (`TauCeti.ExactSquare.isGlueable_iff_bijective_canUnit`), this is the
Beauville–Laszlo theorem: `Can` is an equivalence from glueable `R`-modules to patching data over
the square, with quasi-inverse the module of sections (`TauCeti.GlueingPair.glueablePatchingEquiv`).
No flatness of `R → R'` and no noetherian hypothesis are needed, so it applies to the `f`-adic
completion of any ring in which `f` is a nonzerodivisor (`IsRegular.glueingPair_adicCompletion`).

Some of these statements hold more generally. The second comparison map is bijective, and the
sections are glueable, for every patching datum over a square `R → R'`, `R_f → R'_f`, glueing
pair or not. Surjectivity of the first comparison map and of the difference map only needs `R`
to be dense in `R'` modulo every power of `f`.

In particular the hypothesis `TauCeti.UniversalPatching` of Kedlaya–Liu, Lemma 1.3.9 holds for
the square of a glueing pair, and the two corner spectra cover `Spec R`. So the sections of a
patching datum with finite projective pieces are finite projective over `R`: finite projective
modules glue along a glueing pair.

## Main definitions

* `TauCeti.PatchingData.glueableCanFunctor`, `TauCeti.PatchingData.glueableSectionsFunctor`: the
  canonical datum and the sections, as functors between glueable modules and patching data.
* `TauCeti.PatchingData.glueableCanAdjunction`: the adjunction `Can ⊣ sections` restricted to
  glueable modules.
* `TauCeti.GlueingPair.glueablePatchingEquiv`: for a glueing pair, the equivalence between
  glueable `R`-modules and patching data.

## Main results

* `TauCeti.PatchingData.surjective_compareLeft`, `TauCeti.PatchingData.surjective_transition_sub`:
  if `R` is dense in `R'` modulo every power of `f`, the first comparison map and the difference
  map `(x, y) ↦ α (1 ⊗ x) - 1 ⊗ y` are surjective.
* `TauCeti.PatchingData.bijective_compareRight`: the second comparison map
  `R_f ⊗[R] M → M₁` is bijective.
* `TauCeti.PatchingData.isGlueable_sections`: the sections are glueable.
* `TauCeti.GlueingPair.bijective_compareLeft`: for a glueing pair, the first comparison map
  `R' ⊗[R] M → M'` is bijective (Stacks, Tag 0BP2).
* `TauCeti.GlueingPair.isIso_compareHom`, `TauCeti.GlueingPair.isIso_counit`: for a glueing pair,
  every patching datum is isomorphic to the canonical datum of its sections.
* `TauCeti.GlueingPair.universalPatching`, `TauCeti.GlueingPair.coversMaximal`: the square of a
  glueing pair satisfies the hypotheses of Kedlaya–Liu, Lemma 1.3.9.
* `TauCeti.GlueingPair.finite_sections`, `TauCeti.GlueingPair.projective_sections`: the sections
  of a patching datum with finite projective pieces are finite projective.
* `TauCeti.ExactSquare.essImage_sectionsFunctor`: over an exact square `R → R'`, `R_f → L`, the
  modules isomorphic to the sections of a patching datum are exactly the glueable modules.

## Implementation notes

Write `f'ᵏ` also for the image of `fᵏ` in the overlap. Each `y ∈ M₁` has a multiple `fᵏ y` that
is the second coordinate of a section, since `α⁻¹ (1 ⊗ y)` has a numerator in `M'`. This gives
bijectivity of the second comparison map: the projection `M → M₁` is a localization away from
`f`. For the first comparison map, write an element of the overlap as `r' ⊗ y` and `r'` as
`a + f'ᵏ b` with `a ∈ R`. Then `r' ⊗ y` is `1 ⊗ a y` plus `b` times the image of a section, which
gives surjectivity. For injectivity, the kernel of the first comparison map lies in the
`f`-power torsion of `R' ⊗[R] M`, because the second comparison map is injective. Over the exact
square of a glueing pair, that torsion comes from the `f`-power torsion of `M`
(`TauCeti.ExactSquare.surjOn_torsion'`), on which the first projection is injective.

## References

* [The Stacks Project, Tag 0BNI](https://stacks.math.columbia.edu/tag/0BNI), the section on the
  Beauville–Laszlo theorem, in particular Tag 0BP2 and its proof.
* A. Beauville, Y. Laszlo, *Un lemme de descente*, C. R. Acad. Sci. Paris Sér. I Math. 320
  (1995), 335–340.
* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 1.3.9 ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).
-/

public section

universe u

open CategoryTheory TensorProduct

namespace TauCeti

variable {R R' R₂ L : Type u} [CommRing R] [CommRing R'] [CommRing R₂] [CommRing L]
  [Algebra R R'] [Algebra R R₂] [Algebra R L] [Algebra R' L] [Algebra R₂ L]
  [IsScalarTower R R' L] [IsScalarTower R R₂ L] {f : R} [IsLocalization.Away f R₂]

namespace PatchingData

variable (D : PatchingData R R' R₂ L)

/-- An `f`-power torsion section with vanishing first coordinate vanishes: its second coordinate
is `f`-power torsion in a module over `R_f`. -/
private theorem eq_zero_of_mem_torsion' {s : D.sections}
    (hs : s ∈ Submodule.torsion' R D.sections (Submonoid.powers f))
    (h₁ : (s : D.left × D.right).1 = 0) : s = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hs
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := R₂) f).pow n
  refine D.sections_ext h₁ ((hu.smul_eq_zero (M := D.right)).mp ?_)
  rw [← map_pow, algebraMap_smul]
  simpa [Submonoid.smul_def] using congr(($hn : D.left × D.right).2)

/-- **The sections are glueable.** For every patching datum over a square `R → R'`, `R_f → L`,
the module of sections is glueable for `(R → R', f)`. -/
theorem isGlueable_sections : IsGlueable R' f D.sections :=
  isGlueable_iff.mpr fun s hs h0 ↦
    D.eq_zero_of_mem_torsion' hs (by simpa using congr(D.compareLeft $h0))

omit [IsScalarTower R R' L] [IsLocalization.Away f R₂] in
/-- A scalar from `R` moves from the overlap to the second piece. -/
private theorem mul_algebraMap_tmul (l : L) (c : R) (y : D.right) :
    (l * algebraMap R L c) ⊗ₜ[R₂] y = l ⊗ₜ (c • y) := by
  simp [IsScalarTower.algebraMap_apply R R₂ L, mul_comm _ (algebraMap R₂ L _), ← Algebra.smul_def,
    smul_tmul]

omit [IsScalarTower R R' L] [IsLocalization.Away f R₂] in
private theorem algebraMap_tmul (c : R) (y : D.right) :
    algebraMap R L c ⊗ₜ[R₂] y = 1 ⊗ₜ (c • y) := by
  rw [← D.mul_algebraMap_tmul, one_mul]

omit [Algebra R L] [IsScalarTower R R' L] [IsScalarTower R R₂ L] [IsLocalization.Away f R₂] in
/-- A scalar from `R'` moves from the first piece into the overlap. -/
private theorem transition_tmul_smul (b : R') (x : D.left) :
    D.transition (1 ⊗ₜ (b • x)) = algebraMap R' L b • D.transition (1 ⊗ₜ x) := by
  simp [← map_smul, smul_tmul']

variable [IsLocalization.Away (algebraMap R R' f) L]

omit [IsLocalization.Away f R₂] in
variable (f) in
/-- Every element `y` of the second piece becomes the second coordinate of a section after
multiplication by a power of `f`. -/
private theorem exists_mem_sections_pow_smul (y : D.right) :
    ∃ (k : ℕ) (x : D.left), (x, f ^ k • y) ∈ D.sections := by
  obtain ⟨k, x, hx⟩ := IsLocalizedModule.Away.surj
    (TensorProduct.mk R' L D.left 1) (algebraMap R R' f) (D.transition.symm (1 ⊗ₜ y))
  refine ⟨k, x, (D.mem_sections_iff _).mpr ?_⟩
  -- Apply `α` to `hx : f'ᵏ • α⁻¹ (1 ⊗ y) = 1 ⊗ x`.
  calc D.transition (1 ⊗ₜ x)
      = D.transition (algebraMap R' L (algebraMap R R' f ^ k) • D.transition.symm (1 ⊗ₜ y)) := by
        rw [algebraMap_smul, hx, TensorProduct.mk_apply]
    _ = algebraMap R L (f ^ k) ⊗ₜ y := by
        simp [smul_tmul', IsScalarTower.algebraMap_apply R R' L]
    _ = 1 ⊗ₜ (f ^ k • y) := D.algebraMap_tmul _ _

/-- If `R` is dense in `R'` modulo every power of `f`, every element of the overlap is
`α (1 ⊗ x) + 1 ⊗ y` with `x` in the image of the first comparison map. -/
private theorem exists_eq_transition_compareLeft_add
    (hs : ∀ (n : ℕ) (y : R'), ∃ x : R, y - algebraMap R R' x ∈ Ideal.span {algebraMap R R' f ^ n})
    (t : L ⊗[R₂] D.right) :
    ∃ (a : R' ⊗[R] D.sections) (y : D.right),
      t = D.transition (1 ⊗ₜ D.compareLeft a) + 1 ⊗ₜ y := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨a₁, y₁, rfl⟩ := h₁
    obtain ⟨a₂, y₂, rfl⟩ := h₂
    exact ⟨a₁ + a₂, y₁ + y₂, by simp only [map_add, tmul_add]; abel⟩
  | tmul l y =>
    -- Write `l = r' / f'ⁿ` and move `f⁻ⁿ` to the second piece.
    obtain ⟨n, r', hr⟩ := IsLocalization.Away.surj (S := L) (x := algebraMap R R' f) l
    obtain ⟨k, x, hx⟩ := D.exists_mem_sections_pow_smul f
      ((IsLocalization.Away.invSelf (S := R₂) f ^ n) • y)
    -- Split `r' = a + f'ᵏ b` with `a ∈ R`.
    obtain ⟨a, ha⟩ := hs k r'
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha
    set u := IsLocalization.Away.invSelf (S := R₂) f
    have hf : algebraMap R' L (algebraMap R R' f) = algebraMap R L f :=
      (IsScalarTower.algebraMap_apply R R' L f).symm
    have hy : y = f ^ n • u ^ n • y := by
      simp [u, ← algebraMap_smul R₂ (f ^ n), smul_smul, ← mul_pow]
    have hbL := congr(algebraMap R' L $hb)
    simp only [map_mul, map_sub, map_pow, hf, ← IsScalarTower.algebraMap_apply] at hr hbL
    -- Both sides are `r' ⊗ f⁻ⁿ y`.
    refine ⟨b ⊗ₜ ⟨_, hx⟩, a • u ^ n • y, ?_⟩
    calc l ⊗ₜ y = (l * algebraMap R L f ^ n) ⊗ₜ[R₂] (u ^ n • y) := by
          rw [← map_pow, D.mul_algebraMap_tmul, ← hy]
      _ = (algebraMap R' L b * algebraMap R L f ^ k + algebraMap R L a) ⊗ₜ (u ^ n • y) := by
          congr 1
          linear_combination hr - hbL
      _ = algebraMap R' L b ⊗ₜ (f ^ k • u ^ n • y) + 1 ⊗ₜ (a • u ^ n • y) := by
          rw [add_tmul, ← map_pow, D.mul_algebraMap_tmul, D.algebraMap_tmul]
      _ = _ := by
          simp only [compareLeft_tmul, transition_tmul_smul, (D.mem_sections_iff _).mp hx,
            smul_tmul', smul_eq_mul, mul_one]

/-- If `R` is dense in `R'` modulo every power of `f`, the first comparison map
`R' ⊗[R] sections D → M'` is surjective. -/
theorem surjective_compareLeft
    (hs : ∀ (n : ℕ) (y : R'), ∃ x : R, y - algebraMap R R' x ∈ Ideal.span {algebraMap R R' f ^ n}) :
    Function.Surjective D.compareLeft := by
  intro x
  obtain ⟨a, y, hay⟩ := D.exists_eq_transition_compareLeft_add hs (D.transition (1 ⊗ₜ x))
  have hmem : (x - D.compareLeft a, y) ∈ D.sections := by
    rw [mem_sections_iff, tmul_sub, map_sub, hay, add_sub_cancel_left]
  exact ⟨a + 1 ⊗ₜ ⟨_, hmem⟩, by simp⟩

/-- If `R` is dense in `R'` modulo every power of `f`, the difference map
`(x, y) ↦ α (1 ⊗ x) - 1 ⊗ y` to the overlap is surjective: the sequence
`0 → sections D → M' × M₁ → R'_f ⊗[R_f] M₁ → 0` is exact on the right. -/
theorem surjective_transition_sub
    (hs : ∀ (n : ℕ) (y : R'), ∃ x : R, y - algebraMap R R' x ∈ Ideal.span {algebraMap R R' f ^ n}) :
    Function.Surjective fun x : D.left × D.right ↦ D.transition (1 ⊗ₜ x.1) - 1 ⊗ₜ x.2 := by
  intro t
  obtain ⟨a, y, rfl⟩ := D.exists_eq_transition_compareLeft_add hs t
  exact ⟨(D.compareLeft a, -y), by simp [tmul_neg]⟩

variable (f) in
/-- The second projection `sections D → M₁` is a localization away from `f`. -/
private theorem isLocalizedModule_snd :
    IsLocalizedModule.Away f (LinearMap.snd R D.left D.right ∘ₗ D.sections.subtype) := by
  have := isLocalizedModule_id (Submonoid.powers f) D.right R₂
  refine .mk_of_addCommGroup (IsLocalizedModule.Away.isUnit_algebraMap LinearMap.id f)
    (fun y ↦ ?_) fun s hs ↦ ?_
  · obtain ⟨k, x, hx⟩ := D.exists_mem_sections_pow_smul f y
    exact ⟨k, ⟨_, hx⟩, rfl⟩
  · -- The first coordinate of `s` maps to zero in `R'_f ⊗[R'] M'`, so it is `f`-power torsion.
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.snd_apply] at hs
    have h0 : TensorProduct.mk R' L D.left 1 (s : D.left × D.right).1 =
        TensorProduct.mk R' L D.left 1 0 := by
      have := (D.mem_sections_iff _).mp s.property
      rw [hs, tmul_zero] at this
      simpa using this
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq (algebraMap R R' f) h0
    refine ⟨n, D.sections_ext ?_ ?_⟩
    · simpa [← map_pow] using hn
    · simp [hs]

include f in
variable (f) in
/-- The second comparison map `R_f ⊗[R] sections D → M₁` of a patching datum over a square
`R → R'`, `R_f → R'_f` is bijective. -/
theorem bijective_compareRight : Function.Bijective D.compareRight := by
  have := D.isLocalizedModule_snd f
  have hb := (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) R₂ _).mp this
  convert hb.equiv.bijective
  ext t
  induction t using TensorProduct.inductionOn with
  | tmul b s => simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end PatchingData

namespace GlueingPair

variable (h : GlueingPair R' f)
include h

omit [Algebra R L] [Algebra R' L] [Algebra R₂ L] [IsScalarTower R R' L] [IsScalarTower R R₂ L] in
/-- The corner spectra of the square of a glueing pair cover the maximal ideals of `R`: every
prime of `R` comes from `R'` or from `R_f` (Stacks, Tag 0BNM). -/
theorem coversMaximal : ExactSquare.CoversMaximal R R' R₂ :=
  ExactSquare.coversMaximal_iff.mpr fun m hm ↦ by
    have := hm.isPrime
    exact h.exists_isPrime_comap_eq m

variable [IsLocalization.Away (algebraMap R R' f) L]

/-- **The Beauville–Laszlo theorem** (Stacks, Tag 0BP2). For a glueing pair
`(R → R', f)`, the first comparison map `R' ⊗[R] sections D → M'` of every patching datum over the
square `R → R'`, `R_f → R'_f` is bijective. The second comparison map is bijective as well
(`TauCeti.PatchingData.bijective_compareRight`), so every patching datum is the canonical datum of
its sections. -/
theorem bijective_compareLeft (D : PatchingData R R' R₂ L) : Function.Bijective D.compareLeft := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_,
    D.surjective_compareLeft h.quotient_surjective⟩
  -- Since the second comparison map is injective, `1 ⊗ t` vanishes in `R'_f ⊗[R'] (R' ⊗[R] M)`.
  have hinj : Function.Injective (D.compareRight.baseChange L) :=
    ((LinearEquiv.ofBijective _ (D.bijective_compareRight f)).baseChange R₂ L _ _).injective
  have hc := D.compareHom.comm t
  simp only [PatchingData.compareHom_left, PatchingData.compareHom_right, ht, tmul_zero,
    map_zero] at hc
  have h1 : TensorProduct.mk R' L _ 1 t = TensorProduct.mk R' L _ 1 0 := by
    simpa using (map_eq_zero_iff _ hinj).mp hc.symm
  -- So `t` is `f`-power torsion, hence `1 ⊗ m` for an `f`-power torsion section `m`.
  obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq (algebraMap R R' f) h1
  have ht' : t ∈ Submodule.torsion' R (R' ⊗[R] D.sections) (Submonoid.powers f) :=
    ⟨⟨f ^ n, n, rfl⟩, by simpa [Submonoid.smul_def, ← map_pow] using hn⟩
  obtain ⟨m, hm, rfl⟩ := (h.exactSquare R₂ L).surjOn_torsion' D.sections ht'
  rw [D.eq_zero_of_mem_torsion' hm (by simpa using ht), map_zero]

/-- For a glueing pair, every patching datum `D` over the square `R → R'`, `R_f → R'_f` is
isomorphic to the canonical datum of its sections, through the comparison morphism
`Can (sections D) ⟶ D`. -/
theorem isIso_compareHom (D : PatchingData R R' R₂ L) : IsIso D.compareHom :=
  PatchingData.isIso_of_bijective _
    (by rw [PatchingData.compareHom_left]; exact h.bijective_compareLeft D)
    (by rw [PatchingData.compareHom_right]; exact D.bijective_compareRight f)

/-- For a glueing pair, the counit of the adjunction `Can ⊣ sections` is an isomorphism: the
sections functor from patching data over the square `R → R'`, `R_f → R'_f` to `R`-modules is
fully faithful, and every patching datum is in the essential image of `Can`. -/
theorem isIso_counit : IsIso (PatchingData.canAdjunction R R' R₂ L).counit := by
  have (D : PatchingData R R' R₂ L) :
      IsIso ((PatchingData.canAdjunction R R' R₂ L).counit.app D) := by
    rw [PatchingData.canAdjunction_counit_app]
    exact h.isIso_compareHom D
  exact NatIso.isIso_of_isIso_app _

/-- The square `R → R'`, `R_f → R'_f` of a glueing pair satisfies the surjectivity hypothesis
`TauCeti.UniversalPatching` of Kedlaya–Liu, Lemma 1.3.9. -/
theorem universalPatching : UniversalPatching R R' R₂ L :=
  universalPatching_iff.mpr fun D _ _ _ _ ↦ D.surjective_compareLeft h.quotient_surjective

variable (D : PatchingData R R' R₂ L) [Module.Finite R' D.left] [Module.Projective R' D.left]
  [Module.Finite R₂ D.right] [Module.Projective R₂ D.right]

/-- For a glueing pair, the sections of a patching datum with finite projective pieces are a
finitely generated `R`-module. -/
theorem finite_sections : Module.Finite R D.sections :=
  (h.exactSquare R₂ L).finite_sections h.universalPatching

/-- For a glueing pair, the sections of a patching datum with finite projective pieces are a
projective `R`-module. Together with `TauCeti.GlueingPair.finite_sections` and the bijectivity of
the comparison maps, this says that finite projective modules glue along a glueing pair. -/
theorem projective_sections : Module.Projective R D.sections :=
  (h.exactSquare R₂ L).projective_sections h.universalPatching h.coversMaximal D

end GlueingPair

/-! ### Glueable modules and patching data -/

namespace PatchingData

variable (R R' R₂ L f)

/-- The functor from glueable `R`-modules to patching data over the square `R → R'`, `R_f → L`
that sends a module to its canonical datum `(R' ⊗[R] M, R_f ⊗[R] M, can)`. -/
-- Exposed: the statements about the restricted adjunction type-check only if this functor unfolds.
@[expose, simps! obj map]
def glueableCanFunctor : (glueableModules R' f).FullSubcategory ⥤ PatchingData R R' R₂ L :=
  (glueableModules R' f).ι ⋙ canFunctor R R' R₂ L

/-- The functor from patching data over the square `R → R'`, `R_f → L` to glueable `R`-modules
that sends a patching datum to its module of sections, which is glueable by
`TauCeti.PatchingData.isGlueable_sections`. -/
-- Exposed: the statements about the restricted adjunction type-check only if this functor unfolds.
@[expose, simps! obj_obj map_hom]
def glueableSectionsFunctor : PatchingData R R' R₂ L ⥤ (glueableModules R' f).FullSubcategory :=
  (glueableModules R' f).lift (sectionsFunctor R R' R₂ L) fun D ↦
    glueableModules_iff.mpr D.isGlueable_sections

/-- The adjunction `Can ⊣ sections`, restricted to glueable modules. -/
noncomputable def glueableCanAdjunction :
    glueableCanFunctor R R' R₂ L f ⊣ glueableSectionsFunctor R R' R₂ L f :=
  (canAdjunction R R' R₂ L).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

variable {R R' R₂ L f}

/-- The unit of the restricted adjunction is `m ↦ (1 ⊗ m, 1 ⊗ m)`. -/
@[simp]
theorem glueableCanAdjunction_unit_app_hom (M : (glueableModules R' f).FullSubcategory) :
    ((glueableCanAdjunction R R' R₂ L f).unit.app M).hom =
      ModuleCat.ofHom (canUnit R R' R₂ L M.obj) := by
  refine ((canAdjunction R R' R₂ L).map_restrictFullyFaithful_unit_app
    (glueableModules R' f).fullyFaithfulι (Functor.FullyFaithful.id _)
    (L := glueableCanFunctor R R' R₂ L f) (R := glueableSectionsFunctor R R' R₂ L f)
    (Iso.refl _) (Iso.refl _) M).trans ?_
  simp only [Iso.refl_hom, NatTrans.id_app]
  -- `erw`: the identity is typed through the restricted functors, which `rw` does not unfold.
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact canAdjunction_unit_app _

/-- The counit of the restricted adjunction is the comparison morphism of a patching datum. -/
@[simp]
theorem glueableCanAdjunction_counit_app (D : PatchingData R R' R₂ L) :
    (glueableCanAdjunction R R' R₂ L f).counit.app D = D.compareHom := by
  refine ((canAdjunction R R' R₂ L).map_restrictFullyFaithful_counit_app
    (glueableModules R' f).fullyFaithfulι (Functor.FullyFaithful.id _)
    (L := glueableCanFunctor R R' R₂ L f) (R := glueableSectionsFunctor R R' R₂ L f)
    (Iso.refl _) (Iso.refl _) D).trans ?_
  simp only [Iso.refl_inv, NatTrans.id_app]
  -- `erw`: the identity is typed through the restricted functors, which `rw` does not unfold.
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact canAdjunction_counit_app _

end PatchingData

open PatchingData in
/-- Over an exact square `R → R'`, `R_f → L`, an `R`-module is glueable for `(R → R', f)` exactly
when it is isomorphic to the module of sections of a patching datum: the sections are always
glueable, and a glueable module is the module of sections of its canonical datum. -/
theorem ExactSquare.essImage_sectionsFunctor (h : ExactSquare R R' R₂ L) :
    (sectionsFunctor R R' R₂ L).essImage = glueableModules R' f := by
  ext M
  refine ⟨fun ⟨D, ⟨e⟩⟩ ↦ (glueableModules R' f).prop_of_iso e
    (glueableModules_iff.mpr D.isGlueable_sections), fun hM ↦ ⟨can R R' R₂ L M, ⟨?_⟩⟩⟩
  exact (LinearEquiv.ofBijective _
    ((h.isGlueable_iff_bijective_canUnit R₂ L M).mp (glueableModules_iff.mp hM))).toModuleIso.symm

namespace GlueingPair

open PatchingData

variable (h : GlueingPair R' f) [IsLocalization.Away (algebraMap R R' f) L]
include h

variable (R₂ L) in
/-- **The Beauville–Laszlo theorem** (Stacks, Tag 0BP2), as an equivalence of categories. For a
glueing pair `(R → R', f)`, the canonical datum `M ↦ (R' ⊗[R] M, R_f ⊗[R] M, can)` is an
equivalence from `R`-modules glueable for `(R → R', f)` to patching data over the square
`R → R'`, `R_f → R'_f`, with quasi-inverse the module of sections. -/
-- Exposed: the statements about the unit and counit type-check only if the functors unfold.
@[expose]
noncomputable def glueablePatchingEquiv :
    (glueableModules R' f).FullSubcategory ≌ PatchingData R R' R₂ L :=
  haveI (M : (glueableModules R' f).FullSubcategory) :
      IsIso ((glueableCanAdjunction R R' R₂ L f).unit.app M) := by
    rw [← isIso_iff_of_reflects_iso _ (glueableModules R' f).ι, ObjectProperty.ι_map,
      glueableCanAdjunction_unit_app_hom]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (((h.exactSquare R₂ L).isGlueable_iff_bijective_canUnit R₂ L M.obj).mp
        (glueableModules_iff.mp M.property))
  haveI (D : PatchingData R R' R₂ L) :
      IsIso ((glueableCanAdjunction R R' R₂ L f).counit.app D) := by
    rw [glueableCanAdjunction_counit_app]
    exact h.isIso_compareHom D
  (glueableCanAdjunction R R' R₂ L f).toEquivalence

/-- The equivalence sends a glueable module to its canonical patching datum. -/
@[simp]
theorem glueablePatchingEquiv_functor_obj (M : (glueableModules R' f).FullSubcategory) :
    (h.glueablePatchingEquiv R₂ L).functor.obj M = can R R' R₂ L M.obj :=
  (rfl)

/-- The equivalence sends a linear map to the morphism of canonical data that it induces. -/
@[simp]
theorem glueablePatchingEquiv_functor_map {M N : (glueableModules R' f).FullSubcategory}
    (g : M ⟶ N) : (h.glueablePatchingEquiv R₂ L).functor.map g = canMap R' R₂ L g.hom.hom :=
  (rfl)

/-- The quasi-inverse sends a patching datum to its module of sections. -/
@[simp]
theorem glueablePatchingEquiv_inverse_obj_obj (D : PatchingData R R' R₂ L) :
    ((h.glueablePatchingEquiv R₂ L).inverse.obj D).obj = ModuleCat.of R D.sections :=
  (rfl)

/-- The quasi-inverse sends a morphism of patching data to the induced map of sections. -/
@[simp]
theorem glueablePatchingEquiv_inverse_map_hom {D E : PatchingData R R' R₂ L} (g : D ⟶ E) :
    ((h.glueablePatchingEquiv R₂ L).inverse.map g).hom = ModuleCat.ofHom (sectionsMap g) :=
  (rfl)

/-- The unit of the equivalence is `m ↦ (1 ⊗ m, 1 ⊗ m)`. -/
@[simp]
theorem glueablePatchingEquiv_unitIso_hom_app_hom (M : (glueableModules R' f).FullSubcategory) :
    ((h.glueablePatchingEquiv R₂ L).unitIso.hom.app M).hom =
      ModuleCat.ofHom (canUnit R R' R₂ L M.obj) :=
  glueableCanAdjunction_unit_app_hom M

/-- The counit of the equivalence is the comparison morphism of a patching datum. -/
@[simp]
theorem glueablePatchingEquiv_counitIso_hom_app (D : PatchingData R R' R₂ L) :
    (h.glueablePatchingEquiv R₂ L).counitIso.hom.app D = D.compareHom :=
  glueableCanAdjunction_counit_app D

end GlueingPair

end TauCeti
