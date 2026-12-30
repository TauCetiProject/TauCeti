/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Mackey.OrbitUnion
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey.Orbit
public import TauCeti.RepresentationTheory.Subrepresentation.Comap
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# The Mackey filtration of a compactly induced representation

Let `G` be a locally profinite group, `H` a closed and `Q` a σ-compact subgroup, for instance a
closed subgroup of a σ-compact `G`, and let `σ` be a smooth representation of `H`. Suppose that `Q`
has finitely many orbits on `G ⧸ H`, those of `s₀ H, …, sₖ₋₁ H`, numbered such that the union `Yₙ`
of the first `n` orbits is open for every `n`. The vectors of `c-Ind_H^G σ` supported in `Yₙ` form a
subrepresentation `Fₙ` of its restriction to `Q`, and

`0 = F₀ ⊆ F₁ ⊆ … ⊆ Fₖ = c-Ind_H^G σ`

is the **Mackey filtration**. Its graded pieces are compactly induced:

`Fᵢ₊₁ ⧸ Fᵢ ≅ c-Ind_{Q ∩ sᵢ H sᵢ⁻¹}^Q (y ↦ σ(sᵢ⁻¹ y sᵢ))`,

where the class of `f` goes to the function `q ↦ f (sᵢ⁻¹ q)`. With `xᵢ = sᵢ⁻¹` this is the form
`c-Ind_{Q ∩ xᵢ⁻¹ H xᵢ}^Q (xᵢ⁻¹ · σ)` of Bernstein and Zelevinsky. The filtration and the
isomorphisms are natural in `σ`.

If `Q` has finitely many orbits on `G ⧸ H` and they are all locally closed, then such a numbering
exists (`TauCeti.exists_isOpen_mackeyOrbitUnion`). For `Q` open the filtration splits, and the
restriction of `c-Ind_H^G σ` to `Q` is a direct sum (`Representation.compactInductionMackeyEquiv`).

## Main definitions

* `Representation.compactInductionMackeyFiltration`: the subrepresentations `Fₙ`.
* `Representation.compactInductionMackeyGradedEquiv`: the graded pieces.

## Main results

* `Representation.monotone_compactInductionMackeyFiltration`,
  `Representation.compactInductionMackeyFiltration_zero`,
  `Representation.compactInductionMackeyFiltration_eq_top`: the subrepresentations increase from `0`
  to the whole representation.
* `Representation.compactInductionMackeyGradedEquiv_mk_apply`: the isomorphisms on classes.
* `Representation.compactInductionMackeyGradedEquiv_compactInductionMap`: naturality in `σ`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §5.1–5.2, pp. 459–460.
-/

public section

noncomputable section

open Function Set

open TauCeti

namespace Representation

section Filtration

variable {A G V V' : Type*} [Semiring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid V'] [Module A V'] {H : Subgroup G}
  (σ : Representation A H V) {τ : Representation A H V'} (Q : Subgroup G) {k : ℕ} (s : Fin k → G)

/-- **The Mackey filtration**: the `n`-th step consists of the vectors of `c-Ind_H^G σ` supported in
the union of the orbits of `s₀ H, …, sₙ₋₁ H` under `Q`. It is a subrepresentation of the restriction
to `Q`. -/
abbrev compactInductionMackeyFiltration (n : ℕ) :
    Subrepresentation (σ.compactInduction.toRepresentation.comp Q.subtype) :=
  σ.compactInductionInSubrep (mackeyOrbitUnion H Q s n)

variable {σ Q s} {n : ℕ}

/-- A vector lies in the `n`-th step exactly when its support modulo `H` lies in the first `n`
orbits. -/
@[simp]
theorem mem_compactInductionMackeyFiltration_iff {f : σ.compactInduction.toSubmodule} :
    f ∈ σ.compactInductionMackeyFiltration Q s n ↔
      coindSupport f.val ⊆ (mackeyOrbitUnion H Q s n : Set (G ⧸ H)) :=
  mem_compactInductionIn_iff_coindSupport_subset

variable (σ Q s) in
theorem monotone_compactInductionMackeyFiltration :
    Monotone (σ.compactInductionMackeyFiltration Q s) := fun _ _ hmn ↦
  σ.compactInductionIn_mono (monotone_mackeyOrbitUnion H Q s hmn)

variable (σ Q s) in
@[simp]
theorem compactInductionMackeyFiltration_zero :
    σ.compactInductionMackeyFiltration Q s 0 = ⊥ :=
  Subrepresentation.toSubmodule_injective <|
    (congrArg σ.compactInductionIn (coe_mackeyOrbitUnion_zero H Q s)).trans <|
      σ.compactInductionIn_empty.trans Subrepresentation.toSubmodule_bot.symm

/-- If the `sᵢ` represent all double cosets, the filtration exhausts `c-Ind_H^G σ`. -/
theorem compactInductionMackeyFiltration_eq_top
    (hs : Surjective fun i ↦ DoubleCoset.mk Q H (s i)) (hn : k ≤ n) :
    σ.compactInductionMackeyFiltration Q s n = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ mem_compactInductionMackeyFiltration_iff.2 ?_
  rw [mackeyOrbitUnion_eq_top hs hn, SubMulAction.coe_top]
  exact subset_univ _

/-- An intertwining map of inducing representations respects the Mackey filtrations. -/
theorem compactInductionMap_mem_compactInductionMackeyFiltration (φ : σ.IntertwiningMap τ)
    {f : σ.compactInduction.toSubmodule} (hf : f ∈ σ.compactInductionMackeyFiltration Q s n) :
    compactInductionMap φ f ∈ τ.compactInductionMackeyFiltration Q s n :=
  compactInductionMap_mem_compactInductionIn φ hf

end Filtration

section Graded

variable {A G V V' : Type*} [Ring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A V']
  {H Q : Subgroup G} [SigmaCompactSpace Q] {σ : Representation A H V}
  {τ : Representation A H V'} [IsSmooth σ] [IsSmooth τ] {k : ℕ} {s : Fin k → G}

omit [LocallyCompactSpace G] [SigmaCompactSpace Q] [IsSmooth σ] in
/-- As a subrepresentation of `Fᵢ₊₁`, the step `Fᵢ` consists of the vectors supported in the first
`i` orbits. -/
private theorem comap_subtype_compactInductionMackeyFiltration (i : ℕ) :
    (σ.compactInductionMackeyFiltration Q s i).comap
      (σ.compactInductionMackeyFiltration Q s (i + 1)).subtype =
      σ.compactInductionInSubrepOf (mackeyOrbitUnion H Q s i) (mackeyOrbitUnion H Q s (i + 1)) :=
  Subrepresentation.toSubmodule_injective <| by
    rw [Subrepresentation.toSubmodule_comap, Subrepresentation.toLinearMap_subtype]

variable (σ) in
/-- **The graded pieces of the Mackey filtration.** Let `G` be locally profinite, `H` closed, `Q`
σ-compact and `σ` smooth. If the `sᵢ` represent different double cosets in `Q \ G / H` and the
unions of the first `n` orbits are open, then the `i`-th graded piece `Fᵢ₊₁ ⧸ Fᵢ` of the filtration
is the compact induction from `Q ∩ sᵢ H sᵢ⁻¹` to `Q` of the orbit representation
`y ↦ σ(sᵢ⁻¹ y sᵢ)`. Here `Fᵢ` is regarded as a subrepresentation of `Fᵢ₊₁`. -/
def compactInductionMackeyGradedEquiv (hH : IsClosed (H : Set G))
    (hs : Injective fun i ↦ DoubleCoset.mk Q H (s i))
    (hopen : ∀ n, IsOpen (mackeyOrbitUnion H Q s n : Set (G ⧸ H))) (i : Fin k) :
    ((σ.compactInductionMackeyFiltration Q s i).comap
        (σ.compactInductionMackeyFiltration Q s (i + 1)).subtype).quotient.Equiv
      (σ.mackeyRep Q (s i)).compactInduction.toRepresentation :=
  (IntertwiningMap.equivOfSurjectiveOfKerEq (Subrepresentation.mkQ _) (Subrepresentation.mkQ _)
    (Subrepresentation.mkQ_surjective _) (Subrepresentation.mkQ_surjective _)
    (by rw [comap_subtype_compactInductionMackeyFiltration])).trans <|
  σ.compactInductionStratumMackeyEquiv (hopen i) (hopen (i + 1)) (range_mackeyCoset_eq_sdiff hs i)
    (isEmbedding_mackeyCoset_of_isLocallyClosed_range hH
      (isLocallyClosed_range_mackeyCoset hs hopen i)).isInducing

variable (hH : IsClosed (H : Set G)) (hs : Injective fun i ↦ DoubleCoset.mk Q H (s i))
  (hopen : ∀ n, IsOpen (mackeyOrbitUnion H Q s n : Set (G ⧸ H))) (i : Fin k)

/-- The class of a vector `f` in the `i`-th graded piece goes to the function `q ↦ f (sᵢ⁻¹ q)`. -/
@[simp]
theorem compactInductionMackeyGradedEquiv_mk_apply
    (f : (σ.compactInductionMackeyFiltration Q s (i + 1)).toSubmodule) (q : Q) :
    (σ.compactInductionMackeyGradedEquiv hH hs hopen i (Submodule.Quotient.mk f)).val.val q =
      f.val.val.val ((s i)⁻¹ * q) := by
  have h := IntertwiningMap.equivOfSurjectiveOfKerEq_apply
    ((σ.compactInductionMackeyFiltration Q s i).comap
      (σ.compactInductionMackeyFiltration Q s (i + 1)).subtype).mkQ
    (σ.compactInductionInSubrepOf (mackeyOrbitUnion H Q s i) (mackeyOrbitUnion H Q s (i + 1))).mkQ
    (Subrepresentation.mkQ_surjective _) (Subrepresentation.mkQ_surjective _)
    (by rw [comap_subtype_compactInductionMackeyFiltration]) f
  rw [Subrepresentation.coe_mkQ, Subrepresentation.coe_mkQ, Submodule.mkQ_apply,
    Submodule.mkQ_apply] at h
  rw [compactInductionMackeyGradedEquiv, Equiv.trans_apply, h,
    compactInductionStratumMackeyEquiv_mk_apply]

/-- **Naturality of the graded pieces**: an intertwining map `φ : σ → τ` of inducing representations
acts on the `i`-th graded piece through the map of orbit representations given by `φ`. -/
theorem compactInductionMackeyGradedEquiv_compactInductionMap (φ : σ.IntertwiningMap τ)
    (f : (σ.compactInductionMackeyFiltration Q s (i + 1)).toSubmodule) :
    τ.compactInductionMackeyGradedEquiv hH hs hopen i (Submodule.Quotient.mk
        ⟨compactInductionMap φ f.val,
          compactInductionMap_mem_compactInductionMackeyFiltration φ f.property⟩) =
      compactInductionMap (φ.res (mackeyToH (s i) H Q))
        (σ.compactInductionMackeyGradedEquiv hH hs hopen i (Submodule.Quotient.mk f)) := by
  refine Subtype.ext (Subtype.ext (funext fun q ↦ ?_))
  rw [compactInductionMackeyGradedEquiv_mk_apply, compactInductionMap_apply_apply,
    compactInductionMap_apply_apply, compactInductionMackeyGradedEquiv_mk_apply,
    IntertwiningMap.coe_res]

end Graded

end Representation
