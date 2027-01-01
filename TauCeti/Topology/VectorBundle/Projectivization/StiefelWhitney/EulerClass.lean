/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Splitting.StiefelWhitney
public import TauCeti.Topology.VectorBundle.Projectivization.WhitneySum
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Thom.Prod
import TauCeti.Topology.VectorBundle.Projectivization.Isomorphism
import TauCeti.Topology.VectorBundle.Thom.RankZero

/-!
# The top Stiefel–Whitney class is the mod `2` Euler class

Let `E` be a real vector bundle of rank `n` with fibre inner products over a compact base `B`. With
coefficients in `𝔽₂` every real vector bundle, orientable or not, has a unique Thom class
`u ∈ Hⁿ(E, E₀; 𝔽₂)` (`TauCeti.existsUnique_isThomClass_of_subsingleton_units`), and its Euler class
`e(u) ∈ Hⁿ(B; 𝔽₂)`, the pull-back of `u` along the zero section, is the mod `2` Euler class of `E`.
This file proves that the top Stiefel–Whitney class, the last coefficient of the projective
relation

`aⁿ + π^* w₁(E) aⁿ⁻¹ + ⋯ + π^* wₙ(E) = 0`

of the line class `a` of `P(E)`, is this class
(`TauCeti.stiefelWhitneyClass_finrank_eq_eulerClass`):

`wₙ(E) = e(u)`.

This is the statement `wₙ(E) = e(E) mod 2` with the Euler class taken in mod `2` coefficients; the
comparison with the mod `2` reduction of the integral Euler class of an oriented bundle is not made
here. In particular the top Stiefel–Whitney class vanishes when `E` has a nowhere-zero continuous
section (`TauCeti.stiefelWhitneyClass_finrank_eq_zero_of_forall_ne_zero`).

For a line bundle, the line class `a` of `P(E)` is the mod `2` Euler class of the tautological line
bundle `H` (`TauCeti.ProjectiveBundle.modTwoLineClass`), and `H` is isomorphic to the pullback of
`E` along the projection `π : P(E) → B`, a homeomorphism; so the relation `a = π^* w₁(E)` says that
`w₁(E)` is the mod `2` Euler class of `E`. In rank at least `2`, by the splitting principle
(`TauCeti.exists_isOrthogonalLineSplitting_modTwo`) there is a map `f : X → B` of compact spaces,
injective on mod `2` cohomology, such that `f^* E` has a line subbundle `L`. Then `f^* E ≃ L ⊕ Lᗮ`.
By the Whitney sum formula the top class of `L ⊕ Lᗮ` is `w₁(L) w_{n-1}(Lᗮ)`
(`TauCeti.stiefelWhitneyClass_hermitianSum_of_finrank_eq`), and by the Whitney product formula for
mod `2` Thom classes (`TauCeti.IsThomClass.thomPairCup`) its Euler class is `e(L) e(Lᗮ)`. By
naturality and induction on the rank the two classes of `f^* E`, hence of `E`, agree. Since the
rank of the summands is a number while the degree of a Thom class is the dimension of a model
fibre, the induction is run on classes of the Thom pair in a given degree that restrict to
generators on every fibre; for the degree equal to the rank these are the Thom classes.

## Main results

* `TauCeti.stiefelWhitneyClass_finrank_eq_eulerClass`: the top Stiefel–Whitney class is the Euler
  class of the mod `2` Thom class.
* `TauCeti.stiefelWhitneyClass_finrank_eq_zero_of_forall_ne_zero`: a nowhere-zero continuous
  section kills the top Stiefel–Whitney class.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9, Property 9.5 (the top Stiefel–Whitney class is the mod `2` Euler class)
  and §12.
* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the Stiefel–Whitney classes from the projective relation and the splitting
  principle).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module Topology

namespace TauCeti

open ProjectiveBundle

/-! ### Mod `2` Thom classes read in a given degree -/

section FiberGenerator

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

variable (F E) in
/-- A class of `Hⁿ(E, E₀; 𝔽₂)` restricting to a generator of `Hⁿ(E_b, E_b ∖ {0}; 𝔽₂)` on the fibre
pair over every point: for `n` the rank, the mod `2` Thom class read in degree `n`. -/
private def IsFiberGenerator (n : ℕ)
    (v : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) n) : Prop :=
  ∀ b, Submodule.span (ZMod 2) {TopPair.singularCohomologyMap (fiberThomPairMap F E b) n v} = ⊤

omit [∀ b, Module ℝ (E b)] in
/-- A mod `2` Thom class, read in a degree `n` equal to the rank, restricts to generators on the
fibres. -/
private theorem IsThomClass.isFiberGenerator_cast
    {u : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) (finrank ℝ F)} (hu : IsThomClass F E u) {n : ℕ}
    (hn : finrank ℝ F = n) : IsFiberGenerator F E n (hn ▸ u) := by
  subst hn
  exact (isThomClass_iff.1 hu).2

/-- The Euler class of a relative class read in an equal degree is its Euler class read in that
degree. -/
private theorem eulerClass_cast [VectorBundle ℝ F E] {m n : ℕ} (h : m = n)
    (u : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) m) :
    eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) F E n
        (h ▸ u) =
      h ▸ eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        F E m u := by
  subst h
  rfl

variable [FiniteDimensional ℝ F] [VectorBundle ℝ F E]

/-- In a degree equal to the rank there is exactly one class restricting to generators on the
fibres, the mod `2` Thom class. -/
private theorem IsFiberGenerator.eq {n : ℕ} (hn : finrank ℝ F = n)
    {v v' : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) n}
    (hv : IsFiberGenerator F E n v) (hv' : IsFiberGenerator F E n v') : v = v' := by
  subst hn
  exact (existsUnique_isThomClass_of_subsingleton_units (ZMod 2)).unique
    (isThomClass_iff.2 ⟨inferInstance, hv⟩) (isThomClass_iff.2 ⟨inferInstance, hv'⟩)

variable (F E) in
/-- In a degree equal to the rank some class restricts to generators on the fibres. -/
private theorem exists_isFiberGenerator {n : ℕ} (hn : finrank ℝ F = n) :
    ∃ v, IsFiberGenerator F E n v :=
  have ⟨_, hu⟩ := (existsUnique_isThomClass_of_subsingleton_units (F := F) (E := E) (ZMod 2)).exists
  ⟨_, hu.isFiberGenerator_cast hn⟩

variable {B' : Type} [TopologicalSpace B'] {F' : Type} [NormedAddCommGroup F']
  {E' : B' → Type} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']
  {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [VectorBundle ℝ F E] in
/-- The pull-back of a class restricting to generators on the fibres along a fibrewise isomorphism
again restricts to generators on the fibres: on the fibre over `b'` it is the pull-back along the
isomorphism `φ b'` of the fibre pairs. -/
private theorem IsFiberGenerator.thomPairMapOfFiberwise
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    {n : ℕ} {v : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) n}
    (hv : IsFiberGenerator F E n v) :
    IsFiberGenerator F' E' n
      (TopPair.singularCohomologyMap (TauCeti.thomPairMapOfFiberwise hφ) n v) := fun b' ↦ by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMap_comp_thomPairMapOfFiberwise hφ, TopPair.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMapIso_hom]
  exact (ModuleCat.span_singleton_apply_eq_top_iff _).2 (hv (g b'))

end FiberGenerator

section Prod

variable {B : Type} [TopologicalSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : B → Type} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommMonoid (E₁ b)]
  [∀ b, Module ℝ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₂ : B → Type} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommMonoid (E₂ b)]
  [∀ b, Module ℝ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

/-- The product `p₁^* v₁ ⌣ p₂^* v₂` of classes restricting to generators on the fibres of `E₁` and
`E₂`, in degrees equal to their ranks, restricts to generators on the fibres of `E₁ ⊕ E₂`: it is the
product of their mod `2` Thom classes (`TauCeti.IsThomClass.thomPairCup`). -/
private theorem IsFiberGenerator.thomPairCup {p q n : ℕ} (hp : finrank ℝ F₁ = p)
    (hq : finrank ℝ F₂ = q) (h : p + q = n)
    {v₁ : (thomPair F₁ E₁).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) p}
    {v₂ : (thomPair F₂ E₂).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) q}
    (hv₁ : IsFiberGenerator F₁ E₁ p v₁) (hv₂ : IsFiberGenerator F₂ E₂ q v₂) :
    IsFiberGenerator (F₁ × F₂) (E₁ ×ᵇ E₂) n
      (thomPairCup (ZMod 2) F₁ E₁ F₂ E₂ (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q n h v₁ v₂) := by
  obtain rfl : finrank ℝ (F₁ × F₂) = n := by rw [finrank_prod, hp, hq, h]
  subst hp hq
  exact (isThomClass_iff.1 ((isThomClass_iff.2 ⟨inferInstance, hv₁⟩).thomPairCup
    (isThomClass_iff.2 ⟨inferInstance, hv₂⟩))).2

end Prod

/-! ### The top Stiefel–Whitney class -/

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]

/-- For a line bundle, `w₁(E)` is the Euler class of the mod `2` Thom class, read in degree `1`:
the projection `π : P(E) → B` pulls it back to the Euler class of the mod `2` Thom class of the
tautological line bundle, which is the line class, and `π` is injective on mod `2` cohomology. -/
private theorem stiefelWhitneyClass_one_eq_eulerClass (hF : finrank ℝ F = 1)
    {v : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) 1}
    (hv : IsFiberGenerator F E 1 v) :
    stiefelWhitneyClass F E V 1 =
      eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) F E 1
        v := by
  -- The tautological line of every point of `P(E)` is the whole fibre of `E`.
  have hφ := continuous_tautologicalBundleEquivOfFinrankEqOne (E := E) (V := V) hF
  have hv' := hv.thomPairMapOfFiberwise (g := proj ℝ F E V) hφ
  obtain ⟨u, hu⟩ := (existsUnique_isThomClass_of_subsingleton_units (F := Fin 1 → ℝ)
    (E := TautologicalBundle ℝ F E V) (ZMod 2)).exists
  refine injective_singularCohomologyMap_projHom (V := V) (N := 0) hF (modTwoLineClass F E V)
    span_singularCohomologyMap_fiberι_modTwoLineClass_eq_top 1 ?_
  rw [singularCohomologyMap_projHom_stiefelWhitneyClass_one hF, modTwoLineClass_eq hu,
    ← eulerClass_cast, (hu.isFiberGenerator_cast (finrank_fin_fun ℝ)).eq (finrank_fin_fun ℝ) hv']
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise hφ 1) v).trans
      (ConcreteCategory.comp_apply _ _ _))

/-- The top Stiefel–Whitney class and the mod `2` Euler class agree for a bundle `E` of rank `m + 2`
with a line subbundle `W`, provided they agree on bundles of rank `m + 1`: `E ≃ W ⊕ Wᗮ`, the top
class of `W ⊕ Wᗮ` is `w₁(W) w_{m+1}(Wᗮ)` by the Whitney sum formula, and its mod `2` Thom class is
the product of those of `W` and `Wᗮ`, whose Euler class is `e(W) e(Wᗮ)`. -/
private theorem stiefelWhitneyClass_eq_eulerClass_of_hasLocalSubbundleFrames {m : ℕ}
    (hF : finrank ℝ F = m + 1 + 1) {W : Π x, Submodule ℝ (E x)}
    (hW : HasLocalSubbundleFrames F (Fin 1) W)
    (ih : ∀ {B : Type} [TopologicalSpace B] [CompactSpace B] {F : Type} [NormedAddCommGroup F]
      [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : B → Type} [∀ x, NormedAddCommGroup (E x)]
      [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
      [VectorBundle ℝ F E] [ContinuousFiberNorm F E] {V : Type} [NormedAddCommGroup V]
      [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
      [Fact (finrank ℝ V = finrank ℝ F)], finrank ℝ F = m + 1 →
      ∀ {v : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2)) (m + 1)}, IsFiberGenerator F E (m + 1) v →
        stiefelWhitneyClass F E V (m + 1) =
          eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
            F E (m + 1) v)
    {v : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) (m + 1 + 1)}
    (hv : IsFiberGenerator F E (m + 1 + 1) v) :
    stiefelWhitneyClass F E V (m + 1 + 1) =
      eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) F E
        (m + 1 + 1) v := by
  -- Regard `W` and `Wᗮ` as vector bundles, and `E` as isomorphic to `W ⊕ Wᗮ`.
  let := subbundleTopology F (F' := Fin 1 → ℝ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin 1 → ℝ) W
  have hWc : HasLocalSubbundleFrames F (Fin (m + 1)) fun x ↦ (W x)ᗮ := by
    simpa [hF] using hW.orthogonal
  let := subbundleTopology F (F' := Fin (m + 1) → ℝ) fun x ↦ (W x)ᗮ
  let := hWc.fiberBundle
  have := hWc.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin (m + 1) → ℝ) fun x ↦ (W x)ᗮ
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 1)) = finrank ℝ (Fin 1 → ℝ)) := ⟨by simp⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = finrank ℝ (Fin (m + 1) → ℝ)) :=
    ⟨by simp⟩
  have : Fact (finrank ℝ V = finrank ℝ ((Fin 1 → ℝ) × (Fin (m + 1) → ℝ))) :=
    ⟨by simp [(Fact.out : finrank ℝ V = finrank ℝ F), hF, add_comm]⟩
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousLinearEquiv_hermitianSum_of_isCompl
    (fun x ↦ (W x).isCompl_orthogonal)
    (isEmbedding_totalSpace_subbundle F (Fin 1 → ℝ) W).continuous
    (isEmbedding_totalSpace_subbundle F (Fin (m + 1) → ℝ) fun x ↦ (W x)ᗮ).continuous
  -- The mod `2` Thom classes of `W` and `Wᗮ`, in degrees `1` and `m + 1`, and their product.
  obtain ⟨v₁, hv₁⟩ := exists_isFiberGenerator (Fin 1 → ℝ) (fun x ↦ W x) (finrank_fin_fun ℝ)
  obtain ⟨v₂, hv₂⟩ :=
    exists_isFiberGenerator (Fin (m + 1) → ℝ) (fun x ↦ (W x)ᗮ) (finrank_fin_fun ℝ)
  have hc := (hv₁.thomPairCup (finrank_fin_fun ℝ) (finrank_fin_fun ℝ) (add_comm 1 (m + 1))
    hv₂).thomPairMapOfFiberwise (E' := HermitianSum ℝ (fun x ↦ W x) fun x ↦ (W x)ᗮ)
    (g := ContinuousMap.id B) (φ := HermitianSum.toProdL)
    HermitianSum.continuous_totalSpaceMk_toProdL
  have hk : finrank ℝ ((Fin 1 → ℝ) × (Fin (m + 1) → ℝ)) = m + 1 + 1 := by simp [add_comm]
  -- The class `v` of `E` is carried to the product of the classes of `W` and `Wᗮ`.
  have hvc := (hv.thomPairMapOfFiberwise (E' := HermitianSum ℝ (fun x ↦ W x) fun x ↦ (W x)ᗮ)
    (g := ContinuousMap.id B) hΦ).eq hk hc
  have he := (ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise_id
    (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2))
    hΦ (m + 1 + 1)) v).symm.trans (ConcreteCategory.comp_apply _ _ _)
  rw [hvc, ← ConcreteCategory.comp_apply, eulerClass_thomPairMapOfFiberwise_id,
    eulerClass_thomPairCup] at he
  -- In the Whitney sum formula for `W ⊕ Wᗮ` only the term `w₁(W) w_{m+1}(Wᗮ)` survives.
  rw [← stiefelWhitneyClass_eq_of_continuousLinearEquiv hΦ,
    stiefelWhitneyClass_hermitianSum_of_finrank_eq (V₁ := EuclideanSpace ℝ (Fin 1))
      (V₂ := EuclideanSpace ℝ (Fin (m + 1))) (finrank_fin_fun ℝ) (finrank_fin_fun ℝ)
      (add_comm 1 (m + 1)), he]
  exact congrArg₂ (fun x y ↦ (TopCat.of B).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom 1 (m + 1)
      (m + 1 + 1) (add_comm 1 (m + 1)) x y)
    (stiefelWhitneyClass_one_eq_eulerClass (V := EuclideanSpace ℝ (Fin 1)) (finrank_fin_fun ℝ) hv₁)
    (ih (V := EuclideanSpace ℝ (Fin (m + 1))) (finrank_fin_fun ℝ) hv₂)

/-- The top Stiefel–Whitney class of a bundle of rank `r + 1` is the Euler class of any class of the
Thom pair of degree `r + 1` restricting to generators on the fibres, by induction on the rank
through the splitting principle. -/
private theorem stiefelWhitneyClass_eq_eulerClass_of_isFiberGenerator {r : ℕ}
    (hF : finrank ℝ F = r + 1)
    {v : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) (r + 1)}
    (hv : IsFiberGenerator F E (r + 1) v) :
    stiefelWhitneyClass F E V (r + 1) =
      eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) F E
        (r + 1) v := by
  induction r generalizing B F E V with
  | zero => exact stiefelWhitneyClass_one_eq_eulerClass hF hv
  | succ m ih =>
  -- Pull back along a map `f`, injective on mod `2` cohomology, after which `E` splits off a line;
  -- the classes of `f^* E` agree by induction on the rank.
  obtain ⟨X, _, _, f, -, hf, L, hL⟩ := exists_isOrthogonalLineSplitting_modTwo E hF
  refine (TopCat.singularCohomologyInjective_iff _).1 hf (m + 1 + 1) ?_
  have hφ := Pullback.continuous_lift F E f
  rw [← stiefelWhitneyClass_pullback, stiefelWhitneyClass_eq_eulerClass_of_hasLocalSubbundleFrames
    hF (hL.hasLocalSubbundleFrames 0) ih
    (hv.thomPairMapOfFiberwise (E' := (f : X → B) *ᵖ E) (g := f)
      (φ := fun _ ↦ ContinuousLinearEquiv.refl ℝ _) hφ)]
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise hφ (m + 1 + 1)) v).trans
      (ConcreteCategory.comp_apply _ _ _))

/-- In rank `0` both `w₀(E)` and the Euler class of a class restricting to generators on the fibres
are `1`: the fibre pairs are `(pt, ∅)`, so the Euler class takes a unit value, `1`, at every point
(`TauCeti.span_singularCohomologyMap_fiberThomPairMap_eq_top_iff`). -/
private theorem stiefelWhitneyClass_zero_eq_eulerClass (hF : finrank ℝ F = 0)
    {v : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) 0}
    (hv : IsFiberGenerator F E 0 v) :
    stiefelWhitneyClass F E V 0 =
      eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) F E 0
        v := by
  have : Subsingleton F := Module.finrank_zero_iff.1 hF
  refine singularCohomologyZero_ext fun b ↦ ?_
  rw [stiefelWhitneyClass_zero, singularCohomologyZeroEval_singularCohomologyZeroOne]
  exact (isUnit_iff_eq_one.1 ((span_singularCohomologyMap_fiberThomPairMap_eq_top_iff v b).1
    (hv b))).symm

/-- **The top Stiefel–Whitney class is the mod `2` Euler class.** For a real vector bundle `E` of
rank `n` with fibre inner products over a compact base, the top Stiefel–Whitney class `wₙ(E)` of
the projective relation is the Euler class `e(u) ∈ Hⁿ(B; 𝔽₂)` of the mod `2` Thom class `u` of `E`,
which exists and is unique without any orientation
(`TauCeti.existsUnique_isThomClass_of_subsingleton_units`). In rank `0` both classes are `1`. -/
theorem stiefelWhitneyClass_finrank_eq_eulerClass
    {u : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) (finrank ℝ F)} (hu : IsThomClass F E u) :
    stiefelWhitneyClass F E V (finrank ℝ F) =
      eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) F E
        (finrank ℝ F) u := by
  -- Read the Thom class in a degree `n` equal to the rank, a number rather than a dimension.
  suffices h : ∀ {n : ℕ}, finrank ℝ F = n →
      ∀ {v : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2)) n}, IsFiberGenerator F E n v →
        stiefelWhitneyClass F E V n =
          eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
            F E n v from
    h rfl (hu.isFiberGenerator_cast rfl)
  rintro (_ | r) hn v hv
  · exact stiefelWhitneyClass_zero_eq_eulerClass hn hv
  · exact stiefelWhitneyClass_eq_eulerClass_of_isFiberGenerator hn hv

/-- **A nowhere-zero section kills the top Stiefel–Whitney class.** If a real vector bundle `E` of
rank `n` with fibre inner products over a compact base has a continuous section `s` with
`s b ≠ 0` for every `b`, then `wₙ(E) = 0`. -/
theorem stiefelWhitneyClass_finrank_eq_zero_of_forall_ne_zero {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hs₀ : ∀ b, s b ≠ 0) :
    stiefelWhitneyClass F E V (finrank ℝ F) = 0 := by
  obtain ⟨u, hu⟩ :=
    (existsUnique_isThomClass_of_subsingleton_units (F := F) (E := E) (ZMod 2)).exists
  rw [stiefelWhitneyClass_finrank_eq_eulerClass hu,
    eulerClass_eq_zero_of_forall_ne_zero F E hs hs₀]
  rfl

end TauCeti
