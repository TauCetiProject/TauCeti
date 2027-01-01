/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import TauCeti.Topology.Algebra.Module.Equiv.SMul
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel

/-!
# Invertibility of continuous linear maps: persistence, products, and completeness

The totalized inverse of a continuous linear map is zero when the map is not invertible.
Consequently, for maps with a Hausdorff domain, convergence of inverse maps to any nonzero map
forces eventual invertibility. The inverse of an invertible map also suffices, including on trivial
spaces. These results apply without completeness or continuity of the original family, and are
useful when differentiating
inverse families. The difference of two inverses satisfies the resolvent identity, which
controls variation of inverse operators by variation of the original operators.

Over a semifield, multiplying a map by a nonzero scalar `c` preserves invertibility, and the inverse
of `c • f` is `c⁻¹ • f.inverse`, also for `c` from a subfield of the scalars; this is how the
inverse of a positively homogeneous family of maps is seen to be homogeneous of the opposite
degree. For such a nonzero scalar `c` with `c - A` invertible, `1 - A / c` is a unit
(`ContinuousLinearMap.isUnit_one_add_neg_inv_smul`). Scaling the identity by a nonzero scalar `c`
from a group with zero acting on the space, such as complex multiplication on `ℂ` viewed as a
real-linear map, is invertible (`ContinuousLinearMap.isUnit_smul_id_of_ne_zero`). On a
topological division semiring, `a ↦ a • c` is invertible exactly when `c ≠ 0`
(`ContinuousLinearMap.isInvertible_toSpanSingleton_iff`).

A one-sided inverse of an invertible map is its inverse
(`ContinuousLinearMap.IsInvertible.eq_inverse_of_comp_eq_id_left` and `_right`). A composite
`g ∘L f` with `g` injective is invertible exactly when both factors are
(`ContinuousLinearMap.isInvertible_comp_iff_of_injective_left`), without any dimension or
completeness assumption; this is how invertibility of a derivative of a composite passes to
the factors. Composing `g` and `h` with the same invertible map does not change `g.inverse ∘L h`
(`ContinuousLinearMap.IsInvertible.inverse_comp_comp_comp`). Over a semiring with the strong rank
condition, a coordinate space `ι → R` with an invertible map to a finite module has finite `ι`
(`ContinuousLinearMap.IsInvertible.finite_of_pi`).

An invertible map is a continuous linear equivalence whose inverse is `ContinuousLinearMap.inverse`
(`ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv`), so it can be used with API stated for
continuous linear equivalences, such as Schur complements of block operators.

An endomorphism is invertible exactly when it is a unit of the endomorphism ring
(`ContinuousLinearMap.isInvertible_iff_isUnit`), and two invertible maps determine a transition
unit (`ContinuousLinearMap.IsInvertible.transitionUnit`). A map is invertible exactly when its
negation is (`ContinuousLinearMap.isInvertible_neg_iff`), so a difference `f - g` is invertible
exactly when `g - f` is (`ContinuousLinearMap.isInvertible_sub_comm`).

The identity map is invertible (`ContinuousLinearMap.isInvertible_id`), and so is a map agreeing
pointwise with an equality cast (`ContinuousLinearMap.isInvertible_of_eq_cast`), including zero
modules.

The file also records that the product `f.prodMap g` of two continuous linear maps is invertible
exactly when both factors are, which is how block-diagonal second derivatives on a product space
are shown to be invertible. More generally, a map `M₁ × M₂ → M₁ × M₃` which preserves the first
coordinate is block lower triangular, and it is invertible exactly when its diagonal block
`M₂ → M₃` is. This is the shape of the differential of a fibre-preserving map between vector
bundles over the same base, read in bundle charts. Symmetrically, a map `M₁ × M₂ → M₃ × M₂` which
preserves the second coordinate is invertible exactly when its diagonal block `M₁ → M₃` is
(`ContinuousLinearMap.isInvertible_iff_of_snd_comp_eq`). For two invertible maps `d₀` and `d₁` on
`M₁ × M₂` which agree on `M₁`, the diagonal blocks `M₂ → M₂` of the transition maps `d₀⁻¹ ∘ d₁` and
`d₁⁻¹ ∘ d₀` are mutually inverse
(`ContinuousLinearMap.IsInvertible.snd_comp_inverse_comp_inr_comp_snd_comp_inverse_comp_inr`).
Pairing a map with the zero map into a one-point module does not change its invertibility
(`ContinuousLinearMap.isInvertible_zero_prod_iff`).
For a continuous linear map `B : M → N`, the map `(u, l) ↦ (B u + l, u)` from `M × N` to `N × M`
is invertible
(`ContinuousLinearMap.isInvertible_coprod_id_prod_fst`).

Between uniformly topologized modules an invertible continuous linear map transfers
completeness from the codomain to the domain, because its inverse is a uniform homeomorphism.

An invertible map which maps a submodule `p` into a submodule `q` restricts to an invertible map
`p → q` as soon as its inverse maps `q` into `p`
(`ContinuousLinearMap.IsInvertible.restrictOfTower`), and the inverse of
the restriction is the restriction of the inverse
(`ContinuousLinearMap.IsInvertible.coe_inverse_restrictOfTower_apply`). The same holds for a map
`f` defined only on a larger submodule `P ⊇ p`, composed with the inclusion of `p` and corestricted
to `q` (`ContinuousLinearMap.IsInvertible.codRestrictOfTower_comp`,
`ContinuousLinearMap.IsInvertible.coe_inverse_codRestrictOfTower_comp_apply`).

The rectangular Jacobson identity says that `1 - u ∘ v` and `1 - v ∘ u` are invertible together,
even for maps between different modules (`ContinuousLinearMap.isUnit_one_sub_comp_comm`), with
`(1 - u ∘ v)⁻¹ = 1 + u ∘ (1 - v ∘ u)⁻¹ ∘ v` (`ContinuousLinearMap.ringInverse_one_sub_comp`). It
transports invertibility from an operator to its extension through a continuous linear retract,
without any choice of complementary submodule.
-/

public section

open Filter
open scoped Topology

namespace ContinuousLinearMap

/-- The identity map is invertible: it is the coercion of the identity equivalence
`ContinuousLinearEquiv.refl`. -/
@[simp]
theorem isInvertible_id {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M]
    [Module R M] : (ContinuousLinearMap.id R M).IsInvertible := by
  rw [← ContinuousLinearEquiv.coe_refl]
  exact isInvertible_equiv

/-- The inverse of the identity endomorphism is the identity. -/
@[simp]
theorem inverse_one {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M]
    [Module R M] : (1 : M →L[R] M).inverse = 1 := by
  rw [one_def, inverse_id]

/-- A continuous linear map equal to the equality cast between its fibres is invertible. -/
theorem isInvertible_of_eq_cast {R M : Type*} [Semiring R] {V : M → Type*}
    [∀ x, AddCommMonoid (V x)] [∀ x, Module R (V x)] [∀ x, TopologicalSpace (V x)]
    {x₀ x₁ : M} (h : x₀ = x₁) (A : V x₀ →L[R] V x₁)
    (hA : ∀ v, A v = cast (congrArg V h) v) : A.IsInvertible := by
  subst x₁
  obtain rfl : A = ContinuousLinearMap.id R (V x₀) := ContinuousLinearMap.ext hA
  exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl R (V x₀))

section IsUnit

variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]

/-- An endomorphism is invertible, that is, a continuous linear equivalence, exactly when it is a
unit of the ring of continuous endomorphisms. -/
theorem isInvertible_iff_isUnit {f : M →L[R] M} : f.IsInvertible ↔ IsUnit f :=
  ⟨fun ⟨e, he⟩ ↦ he ▸ ((ContinuousLinearEquiv.unitsEquiv R M).symm e).isUnit,
    fun ⟨u, hu⟩ ↦ ⟨ContinuousLinearEquiv.unitsEquiv R M u, hu ▸ rfl⟩⟩

end IsUnit

section TransitionUnit

variable {R E F : Type*} [Semiring R]
  [TopologicalSpace E] [AddCommMonoid E] [Module R E]
  [TopologicalSpace F] [AddCommMonoid F] [Module R F]

/-- The transition automorphism `S.inverse ∘L T` in `(E →L[R] E)ˣ` between two invertible
continuous linear maps `S, T : E →L[R] F`. -/
noncomputable def IsInvertible.transitionUnit {S T : E →L[R] F}
    (hS : S.IsInvertible) (hT : T.IsInvertible) : (E →L[R] E)ˣ :=
  (isInvertible_iff_isUnit.1 (hS.inverse.comp hT)).unit

/-- Coercing `hS.transitionUnit hT` to `E →L[R] E` gives `S.inverse ∘L T`. -/
@[simp]
theorem IsInvertible.val_transitionUnit {S T : E →L[R] F}
    (hS : S.IsInvertible) (hT : T.IsInvertible) :
    ((hS.transitionUnit hT : (E →L[R] E)ˣ) : E →L[R] E) = S.inverse ∘L T :=
  IsUnit.unit_spec _

end TransitionUnit

section Sub

variable {R E F : Type*} [Ring R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E] [IsTopologicalAddGroup E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [IsTopologicalAddGroup F]

/-- The difference of two inverse operators is obtained by composing their difference
in reverse order with their inverses (the resolvent identity). -/
theorem IsInvertible.inverse_sub_inverse {f g : E →L[R] F}
    (hf : f.IsInvertible) (hg : g.IsInvertible) :
    f.inverse - g.inverse = f.inverse ∘L (g - f) ∘L g.inverse := by
  ext v
  simp [hf.inverse_apply_self, hg.self_apply_inverse]

end Sub

section Neg

variable {R E F : Type*} [Ring R] [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [IsTopologicalAddGroup F]

/-- Negation preserves and reflects invertibility. -/
@[simp]
theorem isInvertible_neg_iff {f : E →L[R] F} : (-f).IsInvertible ↔ f.IsInvertible := by
  have h : -f = (ContinuousLinearEquiv.neg R : F ≃L[R] F) ∘L f := by ext; simp
  rw [h, isInvertible_equiv_comp]

/-- A difference `f - g` is invertible exactly when `g - f` is. -/
theorem isInvertible_sub_comm {f g : E →L[R] F} : (f - g).IsInvertible ↔ (g - f).IsInvertible := by
  rw [← isInvertible_neg_iff, neg_sub]

end Neg

section Restrict

variable {R S M N : Type*} [Semiring R] [Semiring S] [SMul R S]
  [TopologicalSpace M] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [TopologicalSpace N] [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- Let `f` be invertible, mapping the submodule `p` into the submodule `q`, and suppose that `x`
lies in `p` whenever `f x` lies in `q`. Then the restriction `p →L[R] q` of `f` is invertible:
the inverse of `f` maps `q` into `p`. The submodules may be over a larger ring `S` of scalars, for
example complex subspaces for a real-linear `f`. -/
theorem IsInvertible.restrictOfTower {f : M →L[R] N} (hf : f.IsInvertible) {p : Submodule S M}
    {q : Submodule S N} (h : ∀ x ∈ p, f x ∈ q) (hq : ∀ x, f x ∈ q → x ∈ p) :
    (f.restrictOfTower h).IsInvertible := by
  refine IsInvertible.of_inverse (g := f.inverse.restrictOfTower fun y hy ↦
    hq _ (by rwa [hf.self_apply_inverse])) ?_ ?_ <;> ext1 y <;> refine Subtype.ext ?_
  · simpa using hf.self_apply_inverse (y : N)
  · simpa using hf.inverse_apply_self (y : M)

/-- Let the invertible map `f` map `p` into `q` and its inverse map `q` into `p`. Then the inverse
of the restriction `p →L[R] q` of `f` is the restriction of the inverse of `f`. -/
@[simp]
theorem IsInvertible.coe_inverse_restrictOfTower_apply {f : M →L[R] N} (hf : f.IsInvertible)
    {p : Submodule S M} {q : Submodule S N} (h : ∀ x ∈ p, f x ∈ q)
    (hq : ∀ x, f x ∈ q → x ∈ p) (y : q) :
    ((f.restrictOfTower h).inverse y : M) = f.inverse y := by
  conv_rhs => rw [← (hf.restrictOfTower h hq).self_apply_inverse y]
  simp [hf.inverse_apply_self]

variable {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module R X] [Module S X]
  [IsScalarTower R S X]

/-- Let `p ≤ P` be submodules, `f : P →L[R] N` invertible and `ι : p →L[R] P` the inclusion.
Suppose that `f` maps `p` into the submodule `q`, and that `x` lies in `p` whenever `f x` lies in
`q`. Then the corestriction `p →L[R] q` of `f ∘L ι` is invertible: the inverse of `f` maps `q`
into `p`. This is `ContinuousLinearMap.IsInvertible.restrictOfTower` for a map defined only on the
larger submodule `P`. -/
theorem IsInvertible.codRestrictOfTower_comp {P p : Submodule S X} {f : P →L[R] N}
    (hf : f.IsInvertible) {ι : p →L[R] P} (hι : ∀ x, (ι x : X) = x) {q : Submodule S N}
    (h : ∀ x, f (ι x) ∈ q) (hq : ∀ x, f x ∈ q → (x : X) ∈ p) :
    ((f ∘L ι).codRestrictOfTower h).IsInvertible := by
  have hinj : Function.Injective ι := fun x y hxy ↦ Subtype.ext <| by
    rw [← hι x, ← hι y, hxy]
  let g : q →L[R] p := ((P.restrictScalars R).subtypeL ∘L f.inverse ∘L
    (q.restrictScalars R).subtypeL).codRestrictOfTower fun y ↦
      hq (f.inverse y) (by rw [hf.self_apply_inverse]; exact y.property)
  have hg (y : q) : ι (g y) = f.inverse y := Subtype.ext <| by
    rw [hι]
    exact coe_codRestrictOfTower_apply _ _ y
  refine IsInvertible.of_inverse (g := g) ?_ ?_ <;> ext1 y
  · exact Subtype.ext <| by simp [hg, hf.self_apply_inverse]
  · exact hinj <| by simp [hg, hf.inverse_apply_self]

/-- Let `f` be invertible on `P` and `ι` the inclusion of `p ≤ P`, and let `f` map `p` into `q` and
its inverse map `q` into `p`. Then the inverse of the corestriction `p →L[R] q` of `f ∘L ι` is the
restriction of the inverse of `f`. -/
@[simp]
theorem IsInvertible.coe_inverse_codRestrictOfTower_comp_apply {P p : Submodule S X}
    {f : P →L[R] N} (hf : f.IsInvertible) {ι : p →L[R] P} (hι : ∀ x, (ι x : X) = x)
    {q : Submodule S N} (h : ∀ x, f (ι x) ∈ q) (hq : ∀ x, f x ∈ q → (x : X) ∈ p) (y : q) :
    (((f ∘L ι).codRestrictOfTower h).inverse y : X) = f.inverse y := by
  have hy := congrArg Subtype.val ((hf.codRestrictOfTower_comp hι h hq).self_apply_inverse y)
  have hι' : ι (((f ∘L ι).codRestrictOfTower h).inverse y) = f.inverse y := by
    rw [← hy, coe_codRestrictOfTower_comp_apply, hf.inverse_apply_self]
  rw [← hι, hι']

end Restrict

section OneSided

variable {R M M₂ : Type*} [Semiring R]
  [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  {f : M →L[R] M₂} {g : M₂ →L[R] M}

/-- A left inverse of an invertible continuous linear map is its inverse. -/
theorem IsInvertible.eq_inverse_of_comp_eq_id_left (hf : f.IsInvertible)
    (h : g ∘L f = .id R M) : g = f.inverse := by
  rw [← comp_id g, ← hf.self_comp_inverse, ← comp_assoc, h, id_comp]

/-- A right inverse of an invertible continuous linear map is its inverse. -/
theorem IsInvertible.eq_inverse_of_comp_eq_id_right (hf : f.IsInvertible)
    (h : f ∘L g = .id R M₂) : g = f.inverse := by
  rw [← id_comp g, ← hf.inverse_comp_self, comp_assoc, h, comp_id]

end OneSided

section ToContinuousLinearEquiv

variable {R M M₂ : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂] {f : M →L[R] M₂}

/-- An invertible continuous linear map `f` as a continuous linear equivalence, with inverse
`ContinuousLinearMap.inverse f`. -/
noncomputable def IsInvertible.toContinuousLinearEquiv (hf : f.IsInvertible) : M ≃L[R] M₂ :=
  .ofContinuousLinearMap f f.inverse hf.self_comp_inverse hf.inverse_comp_self

@[simp]
theorem IsInvertible.coe_toContinuousLinearEquiv (hf : f.IsInvertible) :
    (hf.toContinuousLinearEquiv : M →L[R] M₂) = f :=
  ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap _ _ _ _

@[simp]
theorem IsInvertible.toContinuousLinearEquiv_apply (hf : f.IsInvertible) (x : M) :
    hf.toContinuousLinearEquiv x = f x :=
  (rfl)

@[simp]
theorem IsInvertible.coe_toContinuousLinearEquiv_symm (hf : f.IsInvertible) :
    (hf.toContinuousLinearEquiv.symm : M₂ →L[R] M) = f.inverse := by
  rw [← inverse_equiv, coe_toContinuousLinearEquiv]

@[simp]
theorem IsInvertible.toContinuousLinearEquiv_symm_apply (hf : f.IsInvertible) (y : M₂) :
    hf.toContinuousLinearEquiv.symm y = f.inverse y :=
  DFunLike.congr_fun hf.coe_toContinuousLinearEquiv_symm y

end ToContinuousLinearEquiv

section Comp

variable {R M₁ M₂ M₃ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R M₃]

/-- A composite `g ∘L f` whose outer factor `g` is injective is invertible exactly when both
factors are. Neither finite-dimensionality nor completeness is required.

The forward implication rests on Mathlib's `Topology.IsQuotientMap.of_comp`, which makes `g` a
quotient map when `g ∘L f` is invertible, and `isHomeomorph_iff_isQuotientMap_injective`, which
makes the injective quotient map `g` a homeomorphism. -/
@[simp]
theorem isInvertible_comp_iff_of_injective_left {f : M₁ →L[R] M₂} {g : M₂ →L[R] M₃}
    (hg : Function.Injective g) : (g ∘L f).IsInvertible ↔ f.IsInvertible ∧ g.IsInvertible := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg'⟩ ↦ hg'.comp hf⟩
  have hgq : Topology.IsQuotientMap g :=
    .of_comp f.continuous g.continuous h.isHomeomorph.isQuotientMap
  obtain ⟨e, rfl⟩ : g.IsInvertible :=
    .of_isHomeomorph (isHomeomorph_iff_isQuotientMap_injective.2 ⟨hgq, hg⟩)
  exact ⟨isInvertible_equiv_comp.1 h, isInvertible_equiv⟩

/-- Composing two maps with the same invertible map `f` does not change the transition between
them. -/
theorem IsInvertible.inverse_comp_comp_comp {M₄ : Type*} [TopologicalSpace M₄] [AddCommMonoid M₄]
    [Module R M₄] {f : M₂ →L[R] M₃} (hf : f.IsInvertible) (g : M₁ →L[R] M₂) (h : M₄ →L[R] M₂) :
    (f ∘L g).inverse ∘L (f ∘L h) = g.inverse ∘L h := by
  rw [hf.inverse_comp_of_left, comp_assoc, ← comp_assoc _ _ h, hf.inverse_comp_self, id_comp]

/-- Over a semiring `R` with the strong rank condition, if `ι → R` is isomorphic to a finite module,
then `ι` is finite. -/
theorem IsInvertible.finite_of_pi {ι : Type*} [TopologicalSpace R] [StrongRankCondition R]
    [Module.Finite R M₁] {f : (ι → R) →L[R] M₁} (hf : f.IsInvertible) : Finite ι := by
  classical
  obtain ⟨e, -⟩ := hf
  have : Module.Finite R (ι → R) := .equiv e.symm.toLinearEquiv
  exact (Pi.linearIndependent_single_one ι R).finite

end Comp

section CompleteSpace

variable {R E F : Type*} [Semiring R]
  [UniformSpace E] [AddCommGroup E] [IsUniformAddGroup E] [Module R E]
  [UniformSpace F] [AddCommGroup F] [IsUniformAddGroup F] [Module R F]

/-- The domain of an invertible continuous linear map between uniformly topologized modules is
complete when the codomain is: its inverse is a uniform homeomorphism. -/
theorem completeSpace_of_isInvertible [CompleteSpace F] {f : E →L[R] F} (hf : f.IsInvertible) :
    CompleteSpace E := by
  obtain ⟨e, _⟩ := hf
  exact (e.isUniformEmbedding.completeSpace_congr e.surjective).mpr inferInstance

end CompleteSpace

variable {𝕜 E F ι : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F]

/-- If the inverses of a family of maps with Hausdorff domain converge to a nonzero map, then the
family is eventually invertible. Convergence uses the topology of bounded convergence; neither
completeness nor convergence of the original family is required. -/
theorem eventually_isInvertible_of_tendsto_inverse {A : ι → E →L[𝕜] F} {B : F →L[𝕜] E}
    {l : Filter ι} (h : Tendsto (fun i => (A i).inverse) l (𝓝 B)) (hB : B ≠ 0) :
    ∀ᶠ i in l, (A i).IsInvertible := by
  filter_upwards [h.eventually_ne hB] with i hi
  by_contra hA
  exact hi (inverse_of_not_isInvertible hA)

/-- If the inverses of a family of maps with Hausdorff domain converge to the inverse of an
invertible map, then the family is eventually invertible. Convergence uses the topology of bounded
convergence; neither completeness nor convergence of the original family is required. -/
theorem IsInvertible.eventually_of_tendsto_inverse {A : ι → E →L[𝕜] F} {B : E →L[𝕜] F}
    (hB : B.IsInvertible) {l : Filter ι}
    (h : Tendsto (fun i => (A i).inverse) l (𝓝 B.inverse)) :
    ∀ᶠ i in l, (A i).IsInvertible := by
  by_cases hzero : B.inverse = 0
  · -- Then the zero map `F → E` is invertible, so both spaces are trivial.
    obtain ⟨hF, hE⟩ := isInvertible_zero_iff.mp (hzero ▸ hB.inverse)
    exact Eventually.of_forall fun i ↦
      Subsingleton.elim 0 (A i) ▸ isInvertible_zero_iff.mpr ⟨hE, hF⟩
  · exact eventually_isInvertible_of_tendsto_inverse h hzero

section Smul

variable {𝕜 M M₂ : Type*} [Semifield 𝕜]
  [TopologicalSpace M] [AddCommMonoid M] [Module 𝕜 M] [ContinuousConstSMul 𝕜 M]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module 𝕜 M₂] [ContinuousConstSMul 𝕜 M₂]

omit [ContinuousConstSMul 𝕜 M] in
/-- Multiplying a continuous linear map by a nonzero scalar does not change its
invertibility. -/
@[simp]
theorem isInvertible_smul_iff {c : 𝕜} (hc : c ≠ 0) {f : M →L[𝕜] M₂} :
    (c • f).IsInvertible ↔ f.IsInvertible := by
  rw [smul_eq_smulLeft_comp hc, isInvertible_equiv_comp]

/-- The inverse of `c • f` is `c⁻¹ • f.inverse`. This holds for every scalar: both sides vanish
when `c = 0` or when `f` is not invertible. -/
theorem inverse_smul (c : 𝕜) (f : M →L[𝕜] M₂) : (c • f).inverse = c⁻¹ • f.inverse := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- `zero_smul` is unavailable here: `M →L[𝕜] M₂` is a `𝕜`-module only under
    -- `ContinuousAdd M₂`, which these lemmas do not assume.
    have h0 : (0 : 𝕜) • f = 0 := by ext; simp
    ext y
    simp [h0]
  rw [smul_eq_smulLeft_comp hc, inverse_equiv_comp]
  ext y
  rw [comp_apply, ContinuousLinearEquiv.coe_coe,
    (ContinuousLinearEquiv.symm_apply_eq _ (y := c⁻¹ • y)).2 (by simp [smul_smul, hc]),
    map_smul, smul_apply]

/-- The inverse of `c • f` is `c⁻¹ • f.inverse` also for a scalar `c` from a subfield `S` of the
scalars of `f`, such as a real multiple of a complex-linear map. -/
theorem inverse_smul_of_isScalarTower {S : Type*} [Semifield S] [Algebra S 𝕜]
    [Module S M] [IsScalarTower S 𝕜 M] [ContinuousConstSMul S M]
    [Module S M₂] [IsScalarTower S 𝕜 M₂] [ContinuousConstSMul S M₂]
    (c : S) (f : M →L[𝕜] M₂) : (c • f).inverse = c⁻¹ • f.inverse := by
  have h (d : S) (g : M₂ →L[𝕜] M) : d • g = algebraMap S 𝕜 d • g := by
    ext; simp [algebraMap_smul]
  rw [show c • f = algebraMap S 𝕜 c • f by ext; simp [algebraMap_smul], inverse_smul, h,
    map_inv₀]

omit [ContinuousConstSMul 𝕜 M] in
/-- Multiplying a continuous linear map by a nonzero scalar `c` from a subfield `S` of its scalars,
such as a real multiple of a complex-linear map, does not change its invertibility. -/
@[simp]
theorem isInvertible_smul_iff_of_isScalarTower {S : Type*} [Semifield S] [Algebra S 𝕜]
    [Module S M₂] [IsScalarTower S 𝕜 M₂] [ContinuousConstSMul S M₂] {c : S} (hc : c ≠ 0)
    {f : M →L[𝕜] M₂} : (c • f).IsInvertible ↔ f.IsInvertible := by
  rw [show c • f = algebraMap S 𝕜 c • f by ext; simp [algebraMap_smul],
    isInvertible_smul_iff ((map_ne_zero _).2 hc)]

end Smul

section OneAddNegInvSMul

variable {𝕜 S M : Type*} [Field 𝕜] [Field S] [Algebra S 𝕜]
  [TopologicalSpace M] [AddCommGroup M] [Module 𝕜 M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M] [Module S (M →L[𝕜] M)] [IsScalarTower S 𝕜 (M →L[𝕜] M)]

/-- For a nonzero scalar `c` from a subfield `S` of the scalars, such as a real shift of a
complex-linear map, `1 - A / c = c⁻¹ (c - A)`. -/
theorem one_add_neg_inv_smul_eq {c : S} (hc : c ≠ 0) (A : M →L[𝕜] M) :
    1 + (-c⁻¹) • A = (algebraMap S 𝕜 c)⁻¹ • (algebraMap S 𝕜 c • (1 : M →L[𝕜] M) - A) := by
  rw [← map_inv₀, algebraMap_smul, algebraMap_smul, smul_sub, smul_smul, inv_mul_cancel₀ hc,
    one_smul, neg_smul, ← sub_eq_add_neg]

/-- For a nonzero scalar `c` from a subfield `S` of the scalars with `c - A` invertible,
`1 - A / c` is a unit. -/
theorem isUnit_one_add_neg_inv_smul {c : S} (hc : c ≠ 0) {A : M →L[𝕜] M}
    (h : (algebraMap S 𝕜 c • (1 : M →L[𝕜] M) - A).IsInvertible) :
    IsUnit (1 + (-c⁻¹) • A) := by
  rw [one_add_neg_inv_smul_eq hc, ← isInvertible_iff_isUnit,
    isInvertible_smul_iff (inv_ne_zero ((map_ne_zero _).2 hc))]
  exact h

end OneAddNegInvSMul

section SMulId

variable {R S M : Type*} [Semiring R] [GroupWithZero S] [TopologicalSpace M] [AddCommMonoid M]
  [Module R M] [DistribMulAction S M] [SMulCommClass R S M] [ContinuousConstSMul S M]

/-- Scaling the identity by a nonzero scalar `c` is invertible, with inverse scaling by `c⁻¹`. The
scalars need not commute with operators: for example, multiplication by a nonzero complex number
is an invertible real-linear map of `ℂ`. -/
theorem isUnit_smul_id_of_ne_zero {c : S} (hc : c ≠ 0) :
    IsUnit (c • ContinuousLinearMap.id R M) := by
  have := SMulCommClass.symm R S M
  convert (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : M ≃L[R] M).toUnit.isUnit
  ext; simp [ContinuousLinearEquiv.toUnit]

end SMulId

section ToSpanSingleton

variable {𝕜 : Type*} [DivisionSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]

/-- On a topological division semiring, the continuous linear map `a ↦ a • c` is invertible
exactly when `c ≠ 0`. -/
@[simp]
theorem isInvertible_toSpanSingleton_iff {c : 𝕜} :
    (toSpanSingleton 𝕜 c).IsInvertible ↔ c ≠ 0 := by
  refine ⟨?_, fun hc ↦ .of_inverse (g := toSpanSingleton 𝕜 c⁻¹) ?_ ?_⟩
  · rintro h rfl
    rw [toSpanSingleton_zero, isInvertible_zero_iff] at h
    exact not_subsingleton 𝕜 h.1
  all_goals ext; simp [hc]

/-- On a topological division semiring, a continuous linear map `𝕜 → 𝕜` is invertible exactly
when it is nonzero, since it is `a ↦ a • f 1`. -/
theorem isInvertible_iff_ne_zero {f : 𝕜 →L[𝕜] 𝕜} : f.IsInvertible ↔ f ≠ 0 := by
  have hf : f = toSpanSingleton 𝕜 (f 1) := ext_ring (by simp)
  rw [hf, isInvertible_toSpanSingleton_iff, ← hf]
  exact not_congr ⟨fun h ↦ ext_ring (by simp [h]), fun h ↦ by simp [h]⟩

end ToSpanSingleton

section SMulIdSemifield

variable {𝕜 : Type*} [Semifield 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]

/-- On a topological semifield, `c • id` is invertible exactly when `c ≠ 0`. -/
@[simp]
theorem isInvertible_smul_id_iff {c : 𝕜} :
    (c • ContinuousLinearMap.id 𝕜 𝕜).IsInvertible ↔ c ≠ 0 := by
  rw [show c • ContinuousLinearMap.id 𝕜 𝕜 = toSpanSingleton 𝕜 c from ext_ring (by simp),
    isInvertible_toSpanSingleton_iff]

end SMulIdSemifield

section ProdMap

variable {R M₁ M₂ M₃ M₄ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R M₃]
  [TopologicalSpace M₄] [AddCommMonoid M₄] [Module R M₄]

/-- The product `f.prodMap g` of two continuous linear maps is invertible exactly when both
factors are. -/
@[simp]
theorem isInvertible_prodMap_iff {f : M₁ →L[R] M₂} {g : M₃ →L[R] M₄} :
    (f.prodMap g).IsInvertible ↔ f.IsInvertible ∧ g.IsInvertible := by
  constructor
  · intro h
    -- The inverse of `f` is read off the first coordinate of the inverse of `f.prodMap g` on the
    -- first factor, and similarly for `g`.
    refine ⟨IsInvertible.of_inverse (g := fst R M₁ M₃ ∘L (f.prodMap g).inverse ∘L inl R M₂ M₄)
      ?_ ?_, IsInvertible.of_inverse (g := snd R M₁ M₃ ∘L (f.prodMap g).inverse ∘L inr R M₂ M₄)
      ?_ ?_⟩
    · ext v
      simpa using congrArg Prod.fst (h.self_apply_inverse (inl R M₂ M₄ v))
    · ext v
      simpa using congrArg Prod.fst (h.inverse_apply_self (v, 0))
    · ext v
      simpa using congrArg Prod.snd (h.self_apply_inverse (inr R M₂ M₄ v))
    · ext v
      simpa using congrArg Prod.snd (h.inverse_apply_self (0, v))
  · rintro ⟨⟨e, rfl⟩, ⟨e', rfl⟩⟩
    exact ⟨e.prodCongr e', ContinuousLinearEquiv.coe_prodCongr e e'⟩

/-- Pairing a continuous linear map with the zero map into a one-point module does not change its
invertibility. This reads a single map as a family over a trivial parameter space. -/
@[simp]
theorem isInvertible_zero_prod_iff [Unique M₂] {f : M₁ →L[R] M₃} :
    ((0 : M₁ →L[R] M₂).prod f).IsInvertible ↔ f.IsInvertible := by
  have h : (0 : M₁ →L[R] M₂).prod f =
      ((ContinuousLinearEquiv.uniqueProd R M₃ M₂).symm : M₃ →L[R] M₂ × M₃) ∘L f := by
    ext x
    · exact Subsingleton.elim _ _
    · simp
  rw [h, isInvertible_equiv_comp]

end ProdMap

section FstPreserving

variable {R M₁ M₂ M₃ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂]
  [TopologicalSpace M₃] [AddCommGroup M₃] [Module R M₃] [IsTopologicalAddGroup M₃]

/-- A continuous linear map `T : M₁ × M₂ → M₁ × M₃` which preserves the first coordinate is block
lower triangular, `T (a, b) = (a, C a + K b)`, so it is invertible exactly when its diagonal block
`K = snd ∘ T ∘ inr : M₂ → M₃` is. -/
theorem isInvertible_iff_of_fst_comp_eq {T : M₁ × M₂ →L[R] M₁ × M₃}
    (hT : fst R M₁ M₃ ∘L T = fst R M₁ M₂) :
    T.IsInvertible ↔ (snd R M₁ M₃ ∘L T ∘L inr R M₁ M₂).IsInvertible := by
  have hfst (p : M₁ × M₂) : (T p).1 = p.1 := DFunLike.congr_fun hT p
  constructor
  · intro h
    -- The inverse of `T` also preserves the first coordinate, so its diagonal block inverts that
    -- of `T`.
    have hinv (q : M₁ × M₃) : (T.inverse q).1 = q.1 := by
      rw [← hfst, h.self_apply_inverse]
    refine IsInvertible.of_inverse (g := snd R M₁ M₂ ∘L T.inverse ∘L inr R M₁ M₃) ?_ ?_
    · ext c
      have hq : T.inverse (0, c) = (0, (T.inverse (0, c)).2) := Prod.ext (hinv _) rfl
      have := congrArg Prod.snd (h.self_apply_inverse (0, c))
      rw [hq] at this
      simpa using this
    · ext b
      have hq : T (0, b) = (0, (T (0, b)).2) := Prod.ext (hfst _) rfl
      have := congrArg Prod.snd (h.inverse_apply_self (0, b))
      rw [hq] at this
      simpa using this
  · rintro ⟨K, hK⟩
    refine ⟨(ContinuousLinearEquiv.refl R M₁).skewProd K (snd R M₁ M₃ ∘L T ∘L inl R M₁ M₂), ?_⟩
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · simp [hfst]
    · have hp : p = (p.1, 0) + (0, p.2) := by simp
      have hKp : K p.2 = (T (0, p.2)).2 := DFunLike.congr_fun hK p.2
      conv_rhs => rw [hp, map_add]
      simp [hKp, add_comm]

/-- A continuous linear map `T : M₁ × M₂ → M₃ × M₂` which preserves the second coordinate is block
upper triangular, `T (a, b) = (K a + C b, b)`, so it is invertible exactly when its diagonal block
`K = fst ∘ T ∘ inl : M₁ → M₃` is. Swapping the factors reduces this to
`ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq`. -/
theorem isInvertible_iff_of_snd_comp_eq {T : M₁ × M₂ →L[R] M₃ × M₂}
    (hT : snd R M₃ M₂ ∘L T = snd R M₁ M₂) :
    T.IsInvertible ↔ (fst R M₃ M₂ ∘L T ∘L inl R M₁ M₂).IsInvertible := by
  have hsnd (p : M₁ × M₂) : (T p).2 = p.2 := DFunLike.congr_fun hT p
  have h := isInvertible_iff_of_fst_comp_eq
    (T := (ContinuousLinearEquiv.prodComm R M₃ M₂ : M₃ × M₂ →L[R] M₂ × M₃) ∘L T ∘L
      (ContinuousLinearEquiv.prodComm R M₂ M₁ : M₂ × M₁ →L[R] M₁ × M₂))
    (ContinuousLinearMap.ext fun p ↦ by simp [hsnd])
  rw [isInvertible_equiv_comp, isInvertible_comp_equiv] at h
  rw [h]
  -- Both diagonal blocks are `a ↦ (T (a, 0)).1`.
  exact Iff.of_eq (congrArg _ (ContinuousLinearMap.ext fun a ↦ by simp))

/-- Two invertible maps `d₀, d₁ : M₁ × M₂ → N` which agree on the first factor have mutually
inverse diagonal blocks `snd ∘ d₀⁻¹ ∘ d₁ ∘ inr` and `snd ∘ d₁⁻¹ ∘ d₀ ∘ inr : M₂ → M₂`, since
`d₀⁻¹ ∘ d₁` restricts to the identity on `M₁`. This is how the normal parts of the differentials of
two tubes around the same map are compared. -/
theorem IsInvertible.snd_comp_inverse_comp_inr_comp_snd_comp_inverse_comp_inr {N : Type*}
    [TopologicalSpace N] [AddCommGroup N] [Module R N] {d₀ d₁ : M₁ × M₂ →L[R] N}
    (h₀ : d₀.IsInvertible) (h₁ : d₁.IsInvertible) (h : d₀ ∘L inl R M₁ M₂ = d₁ ∘L inl R M₁ M₂) :
    (snd R M₁ M₂ ∘L d₀.inverse ∘L d₁ ∘L inr R M₁ M₂) ∘L
      (snd R M₁ M₂ ∘L d₁.inverse ∘L d₀ ∘L inr R M₁ M₂) = .id R M₂ :=
  ContinuousLinearMap.ext fun v ↦ by
    have hbase (a : M₁) : d₀ (a, 0) = d₁ (a, 0) := by simpa using DFunLike.congr_fun h a
    -- Write `w = d₁⁻¹ (d₀ (0, v))`; removing its base part, `d₁ (0, w.2) = d₀ ((0, v) - (w.1, 0))`.
    have hw : d₁ (0, (d₁.inverse (d₀ (0, v))).2) =
        d₀ ((0, v) - ((d₁.inverse (d₀ (0, v))).1, 0)) := by
      rw [map_sub, hbase, eq_sub_iff_add_eq, ← map_add]
      simp [h₁.self_apply_inverse]
    simp [hw, h₀.inverse_apply_self]

end FstPreserving

section CoprodId

variable {R M N : Type*} [Ring R] [TopologicalSpace M] [AddCommGroup M] [Module R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]

/-- For a continuous linear map `B : M → N`, the map `(u, l) ↦ (B u + l, u)` from `M × N` to
`N × M` is invertible, with inverse `(f, g) ↦ (g, f - B g)`. -/
theorem isInvertible_coprod_id_prod_fst (B : M →L[R] N) :
    ((B.coprod (ContinuousLinearMap.id R N)).prod (fst R M N)).IsInvertible :=
  ⟨ContinuousLinearEquiv.ofContinuousLinearMap ((B.coprod (ContinuousLinearMap.id R N)).prod
    (fst R M N)) ((snd R N M).prod (fst R N M - B ∘L snd R N M)) (ext fun _ ↦ by simp)
    (ext fun _ ↦ by simp), rfl⟩

end CoprodId

section OneSubComp

variable {R M N : Type*} [Ring R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]

-- Both identities for `1 + u ∘ t ∘ v` are `u` applied to those for `t` at `v x`, rearranged.
private theorem one_sub_comp_mul_one_add_comp (u : N →L[R] M) (v : M →L[R] N) {t : N →L[R] N}
    (ht : (1 - v.comp u) * t = 1) : (1 - u.comp v) * (1 + u.comp (t.comp v)) = 1 := by
  ext x
  have := sub_eq_zero.mpr (congrArg u (DFunLike.congr_fun ht (v x)))
  simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self, comp_apply, map_add,
    map_sub] at this ⊢
  exact sub_eq_zero.mp (.trans (by abel) this)

private theorem one_add_comp_mul_one_sub_comp (u : N →L[R] M) (v : M →L[R] N) {t : N →L[R] N}
    (ht : t * (1 - v.comp u) = 1) : (1 + u.comp (t.comp v)) * (1 - u.comp v) = 1 := by
  ext x
  have := sub_eq_zero.mpr (congrArg u (DFunLike.congr_fun ht (v x)))
  simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self, comp_apply,
    map_sub] at this ⊢
  exact sub_eq_zero.mp (.trans (by abel) this)

private theorem isUnit_one_sub_comp_of (u : N →L[R] M) (v : M →L[R] N)
    (h : IsUnit (1 - v.comp u)) : IsUnit (1 - u.comp v) := by
  obtain ⟨t, ht, ht'⟩ := isUnit_iff_exists.mp h
  exact isUnit_iff_exists.mpr ⟨1 + u.comp (t.comp v), one_sub_comp_mul_one_add_comp u v ht,
    one_add_comp_mul_one_sub_comp u v ht'⟩

/-- The rectangular Jacobson identity: for maps between two topological modules,
`1 - u ∘ v` is invertible exactly when `1 - v ∘ u` is invertible. -/
theorem isUnit_one_sub_comp_comm (u : N →L[R] M) (v : M →L[R] N) :
    IsUnit (1 - u.comp v) ↔ IsUnit (1 - v.comp u) :=
  ⟨isUnit_one_sub_comp_of v u, isUnit_one_sub_comp_of u v⟩

/-- The inverse in the rectangular Jacobson identity: if `1 - v ∘ u` is invertible, then
`(1 - u ∘ v)⁻¹ = 1 + u ∘ (1 - v ∘ u)⁻¹ ∘ v`, with inverses `Ring.inverse` in the endomorphism
rings. -/
theorem ringInverse_one_sub_comp (u : N →L[R] M) (v : M →L[R] N) (h : IsUnit (1 - v.comp u)) :
    Ring.inverse (1 - u.comp v) = 1 + u.comp ((Ring.inverse (1 - v.comp u)).comp v) := by
  calc Ring.inverse (1 - u.comp v)
      = Ring.inverse (1 - u.comp v) *
          ((1 - u.comp v) * (1 + u.comp ((Ring.inverse (1 - v.comp u)).comp v))) := by
        rw [one_sub_comp_mul_one_add_comp u v (Ring.mul_inverse_cancel _ h), mul_one]
    _ = 1 + u.comp ((Ring.inverse (1 - v.comp u)).comp v) :=
        Ring.inverse_mul_cancel_left _ _ ((isUnit_one_sub_comp_comm u v).2 h)

end OneSubComp

end ContinuousLinearMap
