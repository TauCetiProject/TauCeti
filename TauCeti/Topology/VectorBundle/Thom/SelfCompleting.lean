/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Regular
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
import TauCeti.Topology.VectorBundle.Thom.Gysin
import TauCeti.Topology.VectorBundle.Thom.Homology

/-!
# Regular Euler classes and the self-completing principle

Let `E → B` be a real vector bundle of rank `r` over an arbitrary base, let `K` be a field, and let
`u ∈ Hʳ(E, E₀; K)` be a Thom class with Euler class `e(u) ∈ Hʳ(B; K)`. This file draws the
consequences of `e(u)` being a regular element of the cohomology ring `H*(B; K)`, that is, of the
cup product `a ↦ a ⌣ e(u)` being injective in every degree.

* The Euler class map `Hᵐ(E, E₀; K) → Hᵐ(B; K)` is then injective in every degree
  (`TauCeti.IsThomClass.injective_eulerClass_of_isRegular`), since the Thom isomorphism turns it
  into the cup product with `e(u)`.
* **The self-completing principle.** Let `P = (X, A)` be a pair obtained by attaching the disc
  bundle of `E` along its sphere bundle, in the sense that a map of pairs
  `(D(E), S(E)) ⟶ (X, A)` is an isomorphism on relative cohomology. Then the long exact sequence of
  the pair splits into short exact sequences `0 → Hᵐ(X, A) → Hᵐ(X) → Hᵐ(A) → 0`
  (`TauCeti.IsThomClass.shortExact_singularCohomology_of_isRegular_eulerClass`), so that
  `dim Hᵐ(X) = dim Hᵐ⁻ʳ(B) + dim Hᵐ(A)`
  (`TauCeti.IsThomClass.finrank_singularCohomology_eq_add_of_isRegular_eulerClass`).
  Indeed `Hᵐ(X, A) → Hᵐ(X) → Hᵐ(D(E)) ≅ Hᵐ(B)` is the Euler class map.
* Regularity of `e(u)` can be tested on any class `c ∈ Hᵐ(B; K)` that vanishes on the complement
  `E₀` of the zero section: by the exactness of the Gysin sequence `c` is a multiple of `e(u)`, so
  `e(u)` is regular if `c` is (`TauCeti.IsThomClass.isRegular_eulerClass_of_isRegular`).

For a nonempty base with bounded cohomology, such as a compact manifold, a class of positive
degree is nilpotent, so the hypothesis fails in positive rank. It holds for many equivariant Euler
classes, where `B` is a Borel construction; there `(X, A)` is the pair of Borel constructions of
two sublevel sets of a Morse–Bott function and the short exact sequences say that the function is
equivariantly perfect across the critical level.

## Main results

* `TopPair.shortExact_singularCohomology_of_injective`: the long exact sequence of a pair splits
  where relative cohomology injects into absolute cohomology.
* `TauCeti.IsThomClass.isRegular_eulerClass_of_isRegular`,
  `TauCeti.IsThomClass.injective_eulerClass_of_isRegular`.
* `TauCeti.IsThomClass.injective_singularCohomologyπ_of_isRegular_eulerClass`,
  `TauCeti.IsThomClass.shortExact_singularCohomology_of_isRegular_eulerClass`,
  `TauCeti.IsThomClass.finrank_singularCohomology_eq_add_of_isRegular_eulerClass`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society A 308 (1983), 523–615, Proposition 1.9.
* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press (1984), Part I, §§4–5.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module MonoidalCategory

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R M : C}
  {k : Type*} [Ring k] [Linear k C]

/-- **Splitting the long exact sequence of a pair.** If relative cohomology injects into the
cohomology of the ambient space of `P = (X, A)` in degrees `n` and `n + 1`, then
`0 → Hⁿ(X, A) → Hⁿ(X) → Hⁿ(A) → 0` is exact. -/
theorem shortExact_singularCohomology_of_injective (P : TopPair.{w}) {n : ℕ}
    (h : Function.Injective (P.singularCohomologyπ R k M n))
    (h' : Function.Injective (P.singularCohomologyπ R k M (n + 1))) :
    (ShortComplex.mk (P.singularCohomologyπ R k M n) (TopCat.singularCohomologyMap P.map n)
      (P.singularCohomologyπ_comp_singularCohomologyMap R k M n)).ShortExact := by
  have := (ModuleCat.mono_iff_injective _).2 h
  have := (ModuleCat.mono_iff_injective _).2 h'
  -- The connecting morphism vanishes, since it is followed by an injective map to zero.
  have hδ : P.singularCohomologyδ R k M n (n + 1) = 0 :=
    zero_of_comp_mono (P.singularCohomologyπ R k M (n + 1))
      (P.singularCohomologyδ_comp_singularCohomologyπ R k M n (n + 1))
  exact { exact := P.singularCohomology_exact_space R k M n
          mono_f := ‹_›
          epi_g := (P.singularCohomology_exact_subspace R k M n (n + 1)).epi_f hδ }

end TopPair

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type w} [Field K]
  {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}

/-- **Regularity of the Euler class, tested on a class vanishing off the zero section.** Let `u` be
a Thom class of a bundle `E` of rank `r` and let `c ∈ Hᵐ(B; K)`, `m = p + r`, pull back to zero on
the complement `E₀` of the zero section. If `c` is a regular element of `H*(B; K)`, then so is the
Euler class of `u`. -/
theorem IsThomClass.isRegular_eulerClass_of_isRegular (hu : IsThomClass F E u) {p m : ℕ}
    (h : p + finrank ℝ F = m)
    {c : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) m}
    (hc : TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) m c = 0)
    (hreg : IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n : Type w)) m c)) :
    IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n : Type w)) (finrank ℝ F)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (finrank ℝ F) u)) := by
  obtain ⟨a, ha⟩ := (exact_singularCup_eulerClass_singularCohomologyMap F E (ModuleCat.of K K) h u
    (bijective_thomMap_of_field _ p m h hu).2 c).1 hc
  have hρ : (ρ_ (𝟙_ (ModuleCat.{w} K))).hom = (λ_ (𝟙_ (ModuleCat.{w} K))).hom := unitors_equal.symm
  refine TopCat.isRegular_right_of_isRegular_singularCup h (b := a) ?_
  rw [← hρ]
  exact (congrArg (fun c ↦ IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n : Type w)) m c)) ha).mpr hreg

/-- **A regular Euler class makes the Euler class map injective**: if the Euler class of a Thom
class is a regular element of `H*(B; K)`, then `Hᵐ(E, E₀; K) → Hᵐ(B; K)` is injective for
every `m`. -/
theorem IsThomClass.injective_eulerClass_of_isRegular (hu : IsThomClass F E u)
    (hreg : IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n : Type w)) (finrank ℝ F)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (finrank ℝ F) u))) (m : ℕ) :
    Function.Injective (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E m) := by
  rcases lt_or_ge m (finrank ℝ F) with hm | hm
  · have : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
    have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_thomPair (F := F) (E := E) (k := K) (ModuleCat.of K K)
        (ModuleCat.of K K) hm)
    exact Function.injective_of_subsingleton _
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨a, rfl⟩ := (bijective_thomMap_of_field (ModuleCat.of K K) p _ rfl hu).2 x
    have ha := (eulerClass_thomMap F E rfl u a).symm.trans hx
    have hρ : (ρ_ (𝟙_ (ModuleCat.{w} K))).hom = (λ_ (𝟙_ (ModuleCat.{w} K))).hom :=
      unitors_equal.symm
    rw [TopCat.isRegular_of_iff.1 hreg p _ rfl a (by rw [← hρ]; exact ha)]
    exact map_zero _

/-- **The self-completing principle**, in one degree. Let `u` be a Thom class of `E` whose Euler
class is a regular element of `H*(B; K)`, and let `(E, E₀) ⟵ Q ⟶ P` be maps of pairs, the first
surjective and the second injective on relative cohomology in degree `m`, such that the zero section
of `E` lifts to `Q`. Then `Hᵐ(X, A; K) → Hᵐ(X; K)` is injective for `P = (X, A)`. -/
theorem IsThomClass.injective_singularCohomologyπ_of_isRegular_eulerClass
    (hu : IsThomClass F E u)
    (hreg : IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n : Type w)) (finrank ℝ F)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (finrank ℝ F) u)))
    {P Q : TopPair.{w}} (φ : Q ⟶ P) (j : Q ⟶ thomPair F E) (s : TopCat.of B ⟶ Q.fst)
    (hs : s ≫ TopPair.Hom.fst j = zeroSectionHom F E) {m : ℕ}
    (hφ : Function.Injective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) φ m))
    (hj : Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) j m)) :
    Function.Injective (P.singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) m) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ hφ ?_
  obtain ⟨v, hv⟩ := hj (TopPair.singularCohomologyMap φ m x)
  have hπ {P' : TopPair.{w}} (f : Q ⟶ P') := ConcreteCategory.congr_hom
    (TopPair.singularCohomologyπ_naturality (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) f m)
  simp only [ConcreteCategory.comp_apply] at hπ
  -- The Euler class of `v` is the pullback along `s` of the image of `x`, which is zero.
  have hv0 : v = 0 := by
    refine (injective_iff_map_eq_zero _).1 (hu.injective_eulerClass_of_isRegular hreg m) v ?_
    rw [eulerClass_def, ConcreteCategory.comp_apply, ← hs, TopCat.singularCohomologyMap_comp,
      ConcreteCategory.comp_apply, hπ j, hv, ← hπ φ, hx, map_zero, map_zero]
  rw [← hv, hv0, map_zero, map_zero]

section DiscBundle

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {K : Type w} [Field K]
  {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
  {ρ : TotalSpace F E → ℝ} {P : TopPair.{w}}

/-- **The self-completing principle.** Let `u` be a Thom class of `E` whose Euler class is a regular
element of `H*(B; K)`, and let `φ : (D(E), S(E)) ⟶ (X, A)` be a map of pairs from the disc and
sphere bundles of a fibre gauge that is an isomorphism on relative cohomology. Then
`0 → Hᵐ(X, A; K) → Hᵐ(X; K) → Hᵐ(A; K) → 0` is exact for every `m`. -/
theorem IsThomClass.shortExact_singularCohomology_of_isRegular_eulerClass (hu : IsThomClass F E u)
    (hreg : IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n : Type w)) (finrank ℝ F)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (finrank ℝ F) u)))
    (hρ : IsFiberGauge ρ) (φ : gaugeDiscSpherePair ρ ⟶ P)
    (hφ : ∀ m, IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) φ m)) (m : ℕ) :
    (ShortComplex.mk (P.singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) m)
      (TopCat.singularCohomologyMap P.map m)
      (P.singularCohomologyπ_comp_singularCohomologyMap _ K _ m)).ShortExact := by
  -- The zero section, as a map into the disc bundle.
  let s : TopCat.of B ⟶ (gaugeDiscSpherePair ρ).fst :=
    TopCat.ofHom ⟨fun b ↦ ⟨zeroSection F E b, hρ.zeroSection_mem_gaugeDiscBundle b⟩,
      (Trivialization.continuous_zeroSection ℝ).subtype_mk _⟩
  have hs : s ≫ TopPair.Hom.fst (gaugeDiscSpherePairMap hρ) = zeroSectionHom F E := by
    ext b
    exact (gaugeDiscSpherePairMap_fst_apply hρ _).trans (zeroSectionHom_apply F E b).symm
  have h (m : ℕ) := hu.injective_singularCohomologyπ_of_isRegular_eulerClass hreg φ
    (gaugeDiscSpherePairMap hρ) s hs (m := m) (ConcreteCategory.bijective_of_isIso _).1
    (have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ (ModuleCat.of K K) K
      (ModuleCat.of K K) m
    (ConcreteCategory.bijective_of_isIso _).2)
  exact P.shortExact_singularCohomology_of_injective (h m) (h (m + 1))

/-- **Perfection across an attached disc bundle.** Under the hypotheses of
`TauCeti.IsThomClass.shortExact_singularCohomology_of_isRegular_eulerClass`, and if `Hᵐ(X; K)` is
finite-dimensional, `dim Hᵐ(X; K) = dim Hᵖ(B; K) + dim Hᵐ(A; K)` for `m = p + r`, `r` the rank
of `E`. -/
theorem IsThomClass.finrank_singularCohomology_eq_add_of_isRegular_eulerClass
    (hu : IsThomClass F E u)
    (hreg : IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n : Type w)) (finrank ℝ F)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (finrank ℝ F) u)))
    (hρ : IsFiberGauge ρ) (φ : gaugeDiscSpherePair ρ ⟶ P)
    (hφ : ∀ m, IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) φ m)) {p m : ℕ} (h : p + finrank ℝ F = m)
    [Module.Finite K (P.fst.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m)] :
    finrank K (P.fst.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m) =
      finrank K ((TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p) +
        finrank K (P.snd.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m) := by
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ (ModuleCat.of K K) K
    (ModuleCat.of K K) m
  have h₁ := (hu.shortExact_singularCohomology_of_isRegular_eulerClass hreg hρ φ hφ
    m).moduleCat_finrank_eq_add
  -- The relative cohomology is that of the Thom pair, which the Thom isomorphism identifies.
  have h₂ := ((thomEquivOfField F E (ModuleCat.of K K) p m h u hu).trans
    ((asIso (TopPair.singularCohomologyMap (gaugeDiscSpherePairMap hρ) m)).trans
      (asIso (TopPair.singularCohomologyMap φ m)).symm).toLinearEquiv).finrank_eq
  exact h₁.trans (congrArg (· + _) h₂.symm)

end DiscBundle

end TauCeti
