/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.FiniteProjective
public import TauCeti.RingTheory.Patching.Glueable
import Mathlib.Algebra.Module.LocalizedModule.Away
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
(Stacks, Theorem 15.92.16). Equivalently, the counit `Can (sections D) ⟶ D` of the adjunction
`Can ⊣ sections` is an isomorphism. Together with the recovery of glueable modules from their
canonical data (`TauCeti.ExactSquare.isGlueable_iff_bijective_canUnit`) and the descent of
morphisms (`TauCeti.ExactSquare.canHomEquiv`), this is the Beauville–Laszlo theorem: extension of
scalars identifies glueable `R`-modules with patching data over the square. No flatness of
`R → R'` and no noetherian hypothesis are needed, so it applies to the `f`-adic completion of any
ring in which `f` is a nonzerodivisor (`IsRegular.glueingPair_adicCompletion`).

Some of these statements hold more generally. The second comparison map is bijective, and the
sections are glueable, for every patching datum over a square `R → R'`, `R_f → R'_f`, glueing
pair or not. Surjectivity of the first comparison map and of the difference map only needs `R`
to be dense in `R'` modulo every power of `f`.

In particular the hypothesis `TauCeti.UniversalPatching` of Kedlaya–Liu, Lemma 1.3.9 holds for
the square of a glueing pair, and the two corner spectra cover `Spec R`. So the sections of a
patching datum with finite projective pieces are finite projective over `R`: finite projective
modules glue along a glueing pair.

## Main results

* `TauCeti.PatchingData.surjective_compareLeft`, `TauCeti.PatchingData.surjective_transition_sub`:
  if `R` is dense in `R'` modulo every power of `f`, the first comparison map and the difference
  map `(x, y) ↦ α (1 ⊗ x) - 1 ⊗ y` are surjective.
* `TauCeti.PatchingData.bijective_compareRight`: the second comparison map
  `R_f ⊗[R] M → M₁` is bijective.
* `TauCeti.PatchingData.isGlueable_sections`: the sections are glueable.
* `TauCeti.GlueingPair.bijective_compareLeft`: for a glueing pair, the first comparison map
  `R' ⊗[R] M → M'` is bijective (Stacks, Theorem 15.92.16).
* `TauCeti.GlueingPair.isIso_compareHom`, `TauCeti.GlueingPair.isIso_counit`: for a glueing pair,
  every patching datum is isomorphic to the canonical datum of its sections.
* `TauCeti.GlueingPair.universalPatching`, `TauCeti.GlueingPair.coversMaximal`: the square of a
  glueing pair satisfies the hypotheses of Kedlaya–Liu, Lemma 1.3.9.
* `TauCeti.GlueingPair.finite_sections`, `TauCeti.GlueingPair.projective_sections`: the sections
  of a patching datum with finite projective pieces are finite projective.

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

* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI), Theorem 15.92.16
  (Tag 0BP2) and its proof.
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
  rw [IsScalarTower.algebraMap_apply R R₂ L, mul_comm, ← Algebra.smul_def, smul_tmul,
    algebraMap_smul]

omit [IsScalarTower R R' L] [IsLocalization.Away f R₂] in
private theorem algebraMap_tmul (c : R) (y : D.right) :
    algebraMap R L c ⊗ₜ[R₂] y = 1 ⊗ₜ (c • y) := by
  rw [← D.mul_algebraMap_tmul, one_mul]

omit [Algebra R L] [IsScalarTower R R' L] [IsScalarTower R R₂ L] [IsLocalization.Away f R₂] in
/-- A scalar from `R'` moves from the first piece into the overlap. -/
private theorem transition_tmul_smul (b : R') (x : D.left) :
    D.transition (1 ⊗ₜ (b • x)) = algebraMap R' L b • D.transition (1 ⊗ₜ x) := by
  rw [← smul_tmul, Algebra.smul_def, mul_one, ← map_smul, smul_tmul', smul_eq_mul, mul_one]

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
      rw [← algebraMap_smul R₂, smul_smul, map_pow, ← mul_pow,
        IsLocalization.Away.mul_invSelf, one_pow, one_smul]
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
          rw [compareLeft_tmul, transition_tmul_smul, (D.mem_sections_iff _).mp hx, smul_tmul',
            smul_eq_mul, mul_one]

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
prime of `R` comes from `R'` or from `R_f` (Stacks, Lemma 15.92.3). -/
theorem coversMaximal : ExactSquare.CoversMaximal R R' R₂ :=
  ExactSquare.coversMaximal_iff.mpr fun m hm ↦ by
    have := hm.isPrime
    exact h.exists_isPrime_comap_eq m

variable [IsLocalization.Away (algebraMap R R' f) L]

/-- **The Beauville–Laszlo theorem** (Stacks, Theorem 15.92.16). For a glueing pair
`(R → R', f)`, the first comparison map `R' ⊗[R] sections D → M'` of every patching datum over the
square `R → R'`, `R_f → R'_f` is bijective. The second comparison map is bijective as well
(`TauCeti.PatchingData.bijective_compareRight`), so every patching datum is the canonical datum of
its sections. -/
theorem bijective_compareLeft (D : PatchingData R R' R₂ L) : Function.Bijective D.compareLeft := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_,
    D.surjective_compareLeft h.quotient_surjective⟩
  -- Since the second comparison map is injective, `1 ⊗ t` vanishes in `R'_f ⊗[R'] (R' ⊗[R] M)`.
  have hc := D.compareHom.comm t
  rw [PatchingData.compareHom_left, ht, tmul_zero, map_zero,
    PatchingData.compareHom_right] at hc
  have hinj : Function.Injective (D.compareRight.baseChange L) := by
    let e := LinearEquiv.ofBijective _ (D.bijective_compareRight f)
    have he : D.compareRight.baseChange L = e.baseChange R₂ L _ _ := by
      ext
      simp [e]
    rw [he]
    exact (e.baseChange R₂ L _ _).injective
  have h1 : TensorProduct.mk R' L _ 1 t = TensorProduct.mk R' L _ 1 0 := by
    rw [map_zero, TensorProduct.mk_apply,
      ← LinearEquiv.map_eq_zero_iff (PatchingData.can R R' R₂ L _).transition]
    exact hinj (hc.symm.trans (map_zero _).symm)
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

end TauCeti
