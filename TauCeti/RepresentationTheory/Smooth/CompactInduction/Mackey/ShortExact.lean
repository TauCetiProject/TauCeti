/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey.Filtration
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey.Basic
public import TauCeti.RepresentationTheory.Smooth.Exact

/-!
# The Mackey filtration as a chain of short exact sequences

Let `H` be a closed subgroup of a locally profinite group `G`, let `Q` be a σ-compact subgroup, and
let `σ` be a smooth representation of `H`. If finitely many elements `s₀, …, s_{k-1}` represent
different double cosets in `Q \ G / H`, and if the union of the first `n` orbits of `Q` on `G ⧸ H`
is open for every `n`, then the restriction of `c-Ind_H^G σ` to `Q` has the Mackey filtration
`0 = F₀ ≤ F₁ ≤ … ≤ F_k`. Its graded pieces are the representations `c-Ind_{Q ∩ sᵢ H sᵢ⁻¹}^Q σᵢ`, for
`σᵢ(y) = σ(sᵢ⁻¹ y sᵢ)`.

This file restates the filtration in the category of smooth representations of `Q`, as short exact
sequences

`0 → Fᵢ → Fᵢ₊₁ → c-Ind_{Q ∩ sᵢ H sᵢ⁻¹}^Q σᵢ → 0`,

so that an exact functor, such as a Jacquet functor, can be applied to it.

## Main definitions

* `TauCeti.SmoothRep.cIndMackeyStep`: the steps `Fₙ`, as smooth representations of `Q`.
* `TauCeti.SmoothRep.cIndMackeyStepι`, `TauCeti.SmoothRep.cIndMackeyStepπ`: the two maps of the
  sequences.
* `TauCeti.SmoothRep.cIndMackeyStepIso`: if the `sᵢ` represent all double cosets, then the last step
  is the restriction of `c-Ind_H^G σ` to `Q`.

## Main results

* `TauCeti.SmoothRep.shortExact_cIndMackeyStep`: the sequences are exact.
* `TauCeti.SmoothRep.isZero_cIndMackeyStep_zero`: `F₀ = 0`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), §5.1–5.2.
-/

public section

open CategoryTheory Limits Representation Function

noncomputable section

universe u v w

namespace TauCeti.SmoothRep

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] {H : Subgroup G} {V : Type max v w} [AddCommGroup V] [Module A V]
  (σ : Representation A H V) [IsSmooth σ] (Q : Subgroup G) {k : ℕ} (s : Fin k → G)

/-- **The steps of the Mackey filtration**: the smooth representation of `Q` on the vectors of
`c-Ind_H^G σ` that are supported on the first `n` orbits of `Q` on `G ⧸ H`. -/
abbrev cIndMackeyStep (n : ℕ) : SmoothRep.{max v w} A Q :=
  have : IsSmooth (σ.compactInduction.toRepresentation.comp Q.subtype) :=
    .comp continuous_subtypeVal
  -- The instance is not found at the filtration itself, which unfolds to its submodule.
  have (S : Subrepresentation (σ.compactInduction.toRepresentation.comp Q.subtype)) :
    IsSmooth S.toRepresentation := inferInstance
  have := this (σ.compactInductionMackeyFiltration Q s n)
  .of (σ.compactInductionMackeyFiltration Q s n).toRepresentation

/-- The inclusion of a step of the Mackey filtration in the next one. -/
def cIndMackeyStepι (n : ℕ) :
    cIndMackeyStep.{u, v, w} σ Q s n ⟶ cIndMackeyStep.{u, v, w} σ Q s (n + 1) :=
  ObjectProperty.homMk <| Rep.ofHom
    ⟨Submodule.inclusion (σ.monotone_compactInductionMackeyFiltration Q s n.le_succ),
      -- On both steps, `Q` acts by right translation of the same functions.
      fun _ ↦ rfl⟩

omit [LocallyCompactSpace G] [IsSmooth σ] in
/-- The inclusion of a step of the Mackey filtration in the next one does not change the vector of
`c-Ind_H^G σ`. -/
@[simp]
theorem coe_cIndMackeyStepι_hom_hom_apply (n : ℕ) (f : (cIndMackeyStep.{u, v, w} σ Q s n).obj) :
    (((cIndMackeyStepι.{u, v, w} σ Q s n).hom.hom f).val :
      σ.compactInduction.toSubmodule) = f.val :=
  (rfl)

omit [LocallyCompactSpace G] [IsSmooth σ] in
/-- The Mackey filtration starts with `0`. -/
theorem isZero_cIndMackeyStep_zero :
    IsZero (cIndMackeyStep.{u, v, w} σ Q s 0) :=
  -- By definition, the submodule of the subrepresentation `⊥` is `⊥`.
  (IsZero.iff_id_eq_zero _).2 <| hom_ext_apply fun f ↦ Subtype.ext <|
    (Submodule.mem_bot A).1 <|
      (congrArg Subrepresentation.toSubmodule (compactInductionMackeyFiltration_zero σ Q s)).le
        f.property

variable {Q s} [SigmaCompactSpace Q] (hH : IsClosed (H : Set G))
  (hs : Injective fun i ↦ DoubleCoset.mk Q H (s i))
  (hopen : ∀ n, IsOpen (mackeyOrbitUnion H Q s n : Set (G ⧸ H)))

/-- **The restriction to one orbit**: the map from the `i + 1`-st step of the Mackey filtration to
the compact induction from `Q ∩ sᵢ H sᵢ⁻¹` to `Q` of the orbit representation `y ↦ σ(sᵢ⁻¹ y sᵢ)`. It
sends `f` to the function `q ↦ f (sᵢ⁻¹ q)`. -/
def cIndMackeyStepπ (i : Fin k) :
    cIndMackeyStep.{u, v, w} σ Q s (i + 1) ⟶
    (cIndFunctor.{u, v, w} A ((mackeySubgroup (s i) H Q).subgroupOf Q)).obj
      (.of (σ.mackeyRep Q (s i))) :=
  ObjectProperty.homMk <| Rep.ofHom <|
    (σ.compactInductionMackeyGradedEquiv hH hs hopen i).toIntertwiningMap.comp
      ((σ.compactInductionMackeyFiltration Q s i).comap
        (σ.compactInductionMackeyFiltration Q s (i + 1)).subtype).mkQ

/-- The restriction to the orbit of `sᵢ` sends `f` to the image of its class under the isomorphism
of the graded piece with the compact induction. -/
private theorem cIndMackeyStepπ_hom_hom_apply (i : Fin k)
    (f : (cIndMackeyStep.{u, v, w} σ Q s (i + 1)).obj) :
    (cIndMackeyStepπ.{u, v, w} σ hH hs hopen i).hom.hom f =
      σ.compactInductionMackeyGradedEquiv hH hs hopen i
        (((σ.compactInductionMackeyFiltration Q s i).comap
          (σ.compactInductionMackeyFiltration Q s (i + 1)).subtype).mkQ f) :=
  -- By definition, `cIndMackeyStepπ` is the composition of these two intertwining maps.
  rfl

/-- The restriction to the orbit of `sᵢ` sends `f` to the function `q ↦ f (sᵢ⁻¹ q)`. -/
theorem cIndMackeyStepπ_hom_hom_apply_val_val (i : Fin k)
    (f : (cIndMackeyStep.{u, v, w} σ Q s (i + 1)).obj) (q : Q) :
    ((cIndMackeyStepπ.{u, v, w} σ hH hs hopen i).hom.hom f).val.val q =
      f.val.val.val ((s i)⁻¹ * q) := by
  rw [cIndMackeyStepπ_hom_hom_apply, Subrepresentation.coe_mkQ, Submodule.mkQ_apply]
  exact σ.compactInductionMackeyGradedEquiv_mk_apply hH hs hopen i f q

/-- A vector of the `i + 1`-st step vanishes on the orbit of `sᵢ` if and only if it is in the `i`-th
step. -/
theorem exact_cIndMackeyStepι_cIndMackeyStepπ (i : Fin k) :
    Function.Exact (cIndMackeyStepι.{u, v, w} σ Q s i).hom.hom
      (cIndMackeyStepπ.{u, v, w} σ hH hs hopen i).hom.hom := fun f ↦ by
  rw [cIndMackeyStepπ_hom_hom_apply]
  refine (σ.compactInductionMackeyGradedEquiv hH hs hopen i).map_eq_zero_iff.trans <|
    (Subrepresentation.mkQ_comap_subtype_eq_zero_iff (W := σ.compactInduction.toSubmodule)
      (ρ := σ.compactInduction.toRepresentation.comp Q.subtype)
      (S := σ.compactInductionMackeyFiltration Q s i)
      (T := σ.compactInductionMackeyFiltration Q s (i + 1)) f).trans
        ⟨fun h ↦ ⟨⟨f.val, h⟩, Subtype.ext (coe_cIndMackeyStepι_hom_hom_apply σ Q s i _)⟩, ?_⟩
  rintro ⟨f, rfl⟩
  rw [coe_cIndMackeyStepι_hom_hom_apply]
  exact f.property

/-- The vectors of the `i`-th step vanish on the orbit of `sᵢ`. -/
@[reassoc (attr := simp)]
theorem cIndMackeyStepι_comp_π (i : Fin k) :
    cIndMackeyStepι.{u, v, w} σ Q s i ≫ cIndMackeyStepπ.{u, v, w} σ hH hs hopen i = 0 :=
  hom_ext_apply fun f ↦ (exact_cIndMackeyStepι_cIndMackeyStepπ σ hH hs hopen i _).2 ⟨f, rfl⟩

/-- **The short exact sequences of the Mackey filtration**: the sequence
`0 → Fᵢ → Fᵢ₊₁ → c-Ind_{Q ∩ sᵢ H sᵢ⁻¹}^Q σᵢ → 0` is exact. -/
theorem shortExact_cIndMackeyStep (i : Fin k) :
    (ShortComplex.mk _ _ (cIndMackeyStepι_comp_π.{u, v, w} σ hH hs hopen i)).ShortExact where
  exact := (exact_iff_function_exact _).2 (exact_cIndMackeyStepι_cIndMackeyStepπ σ hH hs hopen i)
  mono_f := (mono_iff_injective _).2 fun f g h ↦ Subtype.ext <| by
    rw [← coe_cIndMackeyStepι_hom_hom_apply, h, coe_cIndMackeyStepι_hom_hom_apply]
  epi_g := (epi_iff_surjective _).2 fun y ↦ by
    obtain ⟨x, rfl⟩ := (σ.compactInductionMackeyGradedEquiv hH hs hopen i).surjective y
    obtain ⟨f, rfl⟩ := Subrepresentation.mkQ_surjective _ x
    exact ⟨f, cIndMackeyStepπ_hom_hom_apply σ hH hs hopen i f⟩

/-- **The last step of the Mackey filtration**: if the `sᵢ` represent all double cosets, then it is
the restriction of `c-Ind_H^G σ` to `Q`. -/
def cIndMackeyStepIso (hs : Surjective fun i ↦ DoubleCoset.mk Q H (s i)) {n : ℕ} (hn : k ≤ n) :
    cIndMackeyStep.{u, v, w} σ Q s n ≅
      (resFunctor A (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G)).obj
        ((cIndFunctor.{u, v, w} A H).obj (.of σ)) :=
  mkIso ((LinearEquiv.ofEq _ _ (congrArg Subrepresentation.toSubmodule
    (compactInductionMackeyFiltration_eq_top (σ := σ) hs hn))).trans Submodule.topEquiv)
    -- On both sides, `Q` acts by right translation of the same functions.
    fun _ ↦ rfl

omit [LocallyCompactSpace G] [SigmaCompactSpace Q] in
/-- The isomorphism from the last step of the Mackey filtration does not change the vector of
`c-Ind_H^G σ`. -/
@[simp]
theorem cIndMackeyStepIso_hom_hom_hom_apply (hs : Surjective fun i ↦ DoubleCoset.mk Q H (s i))
    {n : ℕ} (hn : k ≤ n) (f : (cIndMackeyStep.{u, v, w} σ Q s n).obj) :
    (cIndMackeyStepIso.{u, v, w} σ hs hn).hom.hom.hom f = f.val :=
  (rfl)

omit [LocallyCompactSpace G] [SigmaCompactSpace Q] in
/-- The inverse of the isomorphism from the last step of the Mackey filtration does not change the
vector of `c-Ind_H^G σ`. -/
@[simp]
theorem coe_cIndMackeyStepIso_inv_hom_hom_apply (hs : Surjective fun i ↦ DoubleCoset.mk Q H (s i))
    {n : ℕ} (hn : k ≤ n) (f : ((resFunctor A (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G)).obj
      ((cIndFunctor.{u, v, w} A H).obj (.of σ))).obj) :
    ((cIndMackeyStepIso.{u, v, w} σ hs hn).inv.hom.hom f).val = f :=
  (rfl)

end TauCeti.SmoothRep
