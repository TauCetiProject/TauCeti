/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Topology.Algebra.StarSubalgebra

/-!
# The compactification attached to a closed algebra of bounded continuous functions

Let `A` be a closed star subalgebra of the bounded continuous functions `X →ᵇ ℂ` on a topological
space `X`. By Gelfand duality `A` is the algebra of all continuous functions on a compact Hausdorff
space, its character space. The point evaluations map `X` continuously onto a dense subset of that
space, and the functions in `A` are exactly those that extend continuously along this map. This file
records this *compactification* of `X` with its universal property. The map from `X` need not be
injective.

All bounded continuous functions give the Stone–Čech compactification. When `X` is a topological
monoid, suitable translation-invariant algebras give semigroup compactifications, such as the Bohr
compactification of a topological group; see
`TauCeti.Topology.Algebra.Monoid.Compactification.Basic`.

## Main definitions

* `StarSubalgebra.Compactification A`: the compactification of `X` attached to `A`.
* `StarSubalgebra.toCompactification A`: the continuous map `X → A.Compactification`.
* `StarSubalgebra.extend A`: the extension of the functions in `A` to the compactification, as a
  star algebra isomorphism `A ≃⋆ₐ[ℂ] C(A.Compactification, ℂ)`.
* `StarSubalgebra.Compactification.lift`: the extension of a continuous map from `X` to a compact
  Hausdorff space `K` along which the continuous functions on `K` pull back to elements of `A`.

## Main results

* `StarSubalgebra.denseRange_toCompactification`: the image of `X` is dense.
* `StarSubalgebra.mem_iff_exists_apply_toCompactification`: a bounded continuous function belongs to
  `A` if and only if it extends to the compactification.
* `StarSubalgebra.isHomeomorph_toCompactification`: if `X` is compact and `A` separates its points,
  then `X` is its own compactification.

## References

* J. F. Berglund, H. D. Junghenn, P. Milnes, *Analysis on Semigroups*, Wiley 1989.
-/

public section

noncomputable section

open Function Topology WeakDual
open scoped BoundedContinuousFunction

namespace StarSubalgebra

variable {X : Type*} [TopologicalSpace X]

/-- The compactification of `X` attached to an algebra `A` of bounded continuous functions: the
character space of `A`. It is used for closed `A`, when it is a compact Hausdorff space whose
continuous functions are the elements of `A`, by `StarSubalgebra.extend`. -/
def Compactification (A : StarSubalgebra ℂ (X →ᵇ ℂ)) : Type _ :=
  characterSpace ℂ A

variable (A : StarSubalgebra ℂ (X →ᵇ ℂ))

instance : TopologicalSpace A.Compactification :=
  inferInstanceAs (TopologicalSpace (characterSpace ℂ A))

instance : T2Space A.Compactification :=
  inferInstanceAs (T2Space (characterSpace ℂ A))

/-- A point of the compactification attached to `A` is a character of `A`. Its value at `f ∈ A` is
the value at that point of the continuous extension of `f`, by `StarSubalgebra.extend_apply`. -/
instance : FunLike A.Compactification A ℂ :=
  inferInstanceAs (FunLike (characterSpace ℂ A) A ℂ)

instance : AlgHomClass A.Compactification ℂ A ℂ :=
  inferInstanceAs (AlgHomClass (characterSpace ℂ A) ℂ A ℂ)

/-- The compactification attached to `A` is the character space of `A`. -/
def compactificationHomeomorph : A.Compactification ≃ₜ characterSpace ℂ A :=
  Homeomorph.refl _

@[simp]
theorem compactificationHomeomorph_apply (p : A.Compactification) (f : A) :
    A.compactificationHomeomorph p f = p f :=
  (rfl)

@[simp]
theorem compactificationHomeomorph_symm_apply (χ : characterSpace ℂ A) (f : A) :
    A.compactificationHomeomorph.symm χ f = χ f :=
  (rfl)

/-- Points of the compactification are determined by their values on `A`. -/
@[ext]
theorem Compactification.ext {A : StarSubalgebra ℂ (X →ᵇ ℂ)} {p q : A.Compactification}
    (h : ∀ f, p f = q f) : p = q :=
  DFunLike.ext p q h

/-- A map into the compactification is continuous if and only if its values at every function in
`A` depend continuously on the argument. -/
theorem Compactification.continuous_iff {A : StarSubalgebra ℂ (X →ᵇ ℂ)} {Y : Type*}
    [TopologicalSpace Y] {φ : Y → A.Compactification} :
    Continuous φ ↔ ∀ f, Continuous fun y ↦ φ y f :=
  ⟨fun h f ↦ (gelfandTransform ℂ A f).continuous.comp h,
    fun h ↦ Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval h) _⟩

/-- The value of a point of the compactification at `f ∈ A` depends continuously on the point. -/
@[fun_prop]
theorem Compactification.continuous_eval {A : StarSubalgebra ℂ (X →ᵇ ℂ)} (f : A) :
    Continuous fun p : A.Compactification ↦ p f :=
  Compactification.continuous_iff.1 continuous_id f

variable [IsClosed (A : Set (X →ᵇ ℂ))]

instance : CompactSpace A.Compactification :=
  A.compactificationHomeomorph.symm.compactSpace

instance : StarHomClass A.Compactification A ℂ :=
  inferInstanceAs (StarHomClass (characterSpace ℂ A) A ℂ)

/-- The functions in `A` are the continuous functions on the compactification. The isomorphism
sends `f ∈ A` to its unique continuous extension, by `StarSubalgebra.extend_eq_iff`. -/
def extend : A ≃⋆ₐ[ℂ] C(A.Compactification, ℂ) :=
  gelfandStarTransform A

@[simp]
theorem extend_apply (f : A) (p : A.Compactification) : A.extend f p = p f :=
  (rfl)

/-- Points of the compactification are contractive on `A`. -/
theorem Compactification.norm_apply_le {A : StarSubalgebra ℂ (X →ᵇ ℂ)}
    [IsClosed (A : Set (X →ᵇ ℂ))] (p : A.Compactification) (f : A) : ‖p f‖ ≤ ‖f‖ := by
  rw [← extend_apply, ← StarAlgEquiv.norm_map A.extend f]
  exact (A.extend f).norm_coe_le_norm p

/-- The value of a point of the compactification at `f ∈ A` is jointly continuous in the point and,
for the norm topology, in `f`. -/
theorem Compactification.continuous_eval₂ {A : StarSubalgebra ℂ (X →ᵇ ℂ)}
    [IsClosed (A : Set (X →ᵇ ℂ))] : Continuous fun z : A.Compactification × A ↦ z.1 z.2 := by
  simp_rw [← extend_apply]
  exact ((StarAlgEquiv.isometry A.extend).continuous.comp continuous_snd).eval continuous_fst

/-- Convergence in the compactification is uniform on totally bounded subsets of `A`. -/
theorem Compactification.eventually_forall_norm_sub_lt {A : StarSubalgebra ℂ (X →ᵇ ℂ)}
    [IsClosed (A : Set (X →ᵇ ℂ))] {S : Set A} (hS : TotallyBounded S) (p : A.Compactification)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q in 𝓝 p, ∀ f ∈ S, ‖q f - p f‖ < ε := by
  obtain ⟨t, ht, hSt⟩ := Metric.totallyBounded_iff.1 hS (ε / 3) (by positivity)
  have h : ∀ᶠ q in 𝓝 p, ∀ g ∈ t, ‖q g - p g‖ < ε / 3 :=
    (Filter.eventually_all_finite ht).2 fun g _ ↦ by
      simpa [dist_eq_norm] using
        Metric.tendsto_nhds.1 (continuous_eval g).continuousAt (ε / 3) (by positivity)
  filter_upwards [h] with q hq f hf
  obtain ⟨g, hg, hfg⟩ := Set.mem_iUnion₂.1 (hSt hf)
  rw [Metric.mem_ball, dist_eq_norm] at hfg
  have h₁ : ‖q f - q g‖ < ε / 3 := by
    rw [← map_sub]; exact (q.norm_apply_le _).trans_lt hfg
  have h₂ : ‖p g - p f‖ < ε / 3 := by
    rw [norm_sub_rev, ← map_sub]; exact (p.norm_apply_le _).trans_lt hfg
  calc ‖q f - p f‖ = ‖(q f - q g) + (q g - p g) + (p g - p f)‖ := by ring_nf
    _ ≤ ‖q f - q g‖ + ‖q g - p g‖ + ‖p g - p f‖ := norm_add₃_le
    _ < ε := by linarith [hq g hg]

/-- The canonical continuous map from `X` to its compactification attached to `A`, which sends a
point to the evaluation at that point. -/
def toCompactification : C(X, A.Compactification) where
  toFun x := CharacterSpace.equivAlgHom.symm
    ((((ContinuousMap.evalStarAlgHom ℂ ℂ x).comp
      (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).comp A.subtype).toAlgHom)
  continuous_toFun := Compactification.continuous_iff.2 fun f ↦ f.val.continuous

@[simp]
theorem toCompactification_apply (x : X) (f : A) :
    A.toCompactification x f = (f : X →ᵇ ℂ) x :=
  (rfl)

/-- The image of `X` is dense in its compactification. -/
theorem denseRange_toCompactification : DenseRange A.toCompactification := by
  rw [DenseRange, dense_iff_closure_eq]
  by_contra h
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  -- Separate `p` from the closure of the image by an element of `A`; it vanishes on `X`.
  obtain ⟨g, hg, hgp, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    (isClosed_singleton (x := p)) (Set.disjoint_singleton_right.2 hp)
  let F : C(A.Compactification, ℂ) := ⟨fun q ↦ (g q : ℂ), by fun_prop⟩
  have hF : A.extend.symm F = 0 := by
    ext x
    rw [← toCompactification_apply, ← extend_apply, StarAlgEquiv.apply_symm_apply]
    simpa [F] using hg (subset_closure ⟨x, rfl⟩)
  have hF' : F = 0 := by simpa using congrArg A.extend hF
  simpa [F, hgp rfl] using DFunLike.congr_fun hF' p

/-- Continuous maps from the compactification to a Hausdorff space are equal if they agree on
`X`. -/
theorem Compactification.hom_ext {A : StarSubalgebra ℂ (X →ᵇ ℂ)} [IsClosed (A : Set (X →ᵇ ℂ))]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {φ ψ : A.Compactification → Y}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ x, φ (A.toCompactification x) = ψ (A.toCompactification x)) : φ = ψ :=
  A.denseRange_toCompactification.equalizer hφ hψ (funext h)

/-- The extension of `f ∈ A` is the only continuous function on the compactification that restricts
to `f` on `X`. -/
theorem extend_eq_iff {f : A} {F : C(A.Compactification, ℂ)} :
    A.extend f = F ↔ ∀ x, F (A.toCompactification x) = (f : X →ᵇ ℂ) x := by
  refine ⟨fun h x ↦ by simp [← h], fun h ↦ DFunLike.coe_injective ?_⟩
  exact Compactification.hom_ext (map_continuous _) (map_continuous _) fun x ↦ by simp [h]

/-- The function in `A` corresponding to a continuous function on the compactification is its
restriction to `X`. -/
@[simp]
theorem extend_symm_apply (F : C(A.Compactification, ℂ)) (x : X) :
    (A.extend.symm F : X →ᵇ ℂ) x = F (A.toCompactification x) := by
  rw [← toCompactification_apply, ← extend_apply, StarAlgEquiv.apply_symm_apply]

variable {A} in
/-- A bounded continuous function belongs to `A` if and only if it extends continuously to the
compactification attached to `A`. -/
theorem mem_iff_exists_apply_toCompactification {f : X →ᵇ ℂ} :
    f ∈ A ↔ ∃ F : C(A.Compactification, ℂ), ∀ x, F (A.toCompactification x) = f x := by
  refine ⟨fun hf ↦ ⟨A.extend ⟨f, hf⟩, fun x ↦ by simp⟩, fun ⟨F, hF⟩ ↦ ?_⟩
  convert (A.extend.symm F).property
  ext x
  simp [hF]

/-- The map from `X` to its compactification is injective if and only if `A` separates the points
of `X`. -/
theorem injective_toCompactification_iff :
    Injective A.toCompactification ↔
      (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · by_contra! hA
    refine hxy (h (Compactification.ext fun f ↦ ?_))
    simpa using hA _ ⟨_, ⟨_, f.property, rfl⟩, rfl⟩
  · by_contra hne
    obtain ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hfxy⟩ := h hne
    refine hfxy ?_
    simpa using DFunLike.congr_fun hxy (⟨f, hf⟩ : A)

/-- A completely regular Hausdorff space embeds in the compactification attached to the algebra of
all its bounded continuous functions. -/
theorem injective_toCompactification_top [T35Space X] :
    Injective (⊤ : StarSubalgebra ℂ (X →ᵇ ℂ)).toCompactification := by
  intro x y hxy
  by_contra hne
  obtain ⟨g, hg, hgx, hgy⟩ := CompletelyRegularSpace.completely_regular x {y} isClosed_singleton hne
  let f : X →ᵇ ℂ := .ofNormedAddCommGroup (fun z ↦ ((g z : ℝ) : ℂ)) (by fun_prop) 1 fun z ↦ by
    simpa [abs_of_nonneg (g z).property.1] using (g z).property.2
  have h := DFunLike.congr_fun hxy ⟨f, StarSubalgebra.mem_top⟩
  simp [f, hgx, hgy rfl] at h

/-- The image of a compact space is the whole compactification. -/
theorem surjective_toCompactification [CompactSpace X] : Surjective A.toCompactification := by
  rw [← Set.range_eq_univ, ← A.denseRange_toCompactification.closure_range,
    (isCompact_range A.toCompactification.continuous).isClosed.closure_eq]

variable {A} in
/-- A compact space is its own compactification, for every closed algebra of continuous functions
that separates its points. By `StarSubalgebra.injective_toCompactification_iff`, the hypothesis says
that `A` separates points. -/
theorem isHomeomorph_toCompactification [CompactSpace X] (hA : Injective A.toCompactification) :
    IsHomeomorph A.toCompactification :=
  isHomeomorph_iff_continuous_bijective.2
    ⟨A.toCompactification.continuous, hA, A.surjective_toCompactification⟩

namespace Compactification

variable {A} {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- The pullback of continuous functions along `φ : X → K`, as a homomorphism to `A`. -/
private def pullback (φ : C(X, K))
    (h : ∀ F : C(K, ℂ), (BoundedContinuousFunction.mkOfCompact F).compContinuous φ ∈ A) :
    C(K, ℂ) →⋆ₐ[ℂ] A where
  toFun F := ⟨(BoundedContinuousFunction.mkOfCompact F).compContinuous φ, h F⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- The universal property of the compactification: a continuous map `φ` from `X` to a compact
Hausdorff space `K` extends to the compactification if the continuous functions on `K` pull back
along `φ` to elements of `A`. -/
def lift (φ : C(X, K))
    (h : ∀ F : C(K, ℂ), (BoundedContinuousFunction.mkOfCompact F).compContinuous φ ∈ A) :
    C(A.Compactification, K) :=
  (CharacterSpace.homeoEval K ℂ).symm.toContinuousMap.comp
    (CharacterSpace.compContinuousMap (pullback φ h))

@[simp]
theorem lift_toCompactification (φ : C(X, K))
    (h : ∀ F : C(K, ℂ), (BoundedContinuousFunction.mkOfCompact F).compContinuous φ ∈ A) (x : X) :
    lift φ h (A.toCompactification x) = φ x :=
  (CharacterSpace.homeoEval K ℂ).symm_apply_eq.2 (CharacterSpace.ext fun _ ↦ rfl)

/-- A continuous map on the compactification that restricts to `φ` on `X` is the extension of
`φ`. -/
theorem eq_lift {φ : C(X, K)}
    (h : ∀ F : C(K, ℂ), (BoundedContinuousFunction.mkOfCompact F).compContinuous φ ∈ A)
    {ψ : C(A.Compactification, K)} (hψ : ∀ x, ψ (A.toCompactification x) = φ x) :
    ψ = lift φ h :=
  DFunLike.coe_injective <| hom_ext ψ.continuous (lift φ h).continuous fun x ↦ by simp [hψ]

/-- A continuous map from `X` to a compact Hausdorff space `K` extends to the compactification if
and only if the continuous functions on `K` pull back along it to elements of `A`. -/
theorem exists_apply_toCompactification_iff {φ : C(X, K)} :
    (∃ ψ : C(A.Compactification, K), ∀ x, ψ (A.toCompactification x) = φ x) ↔
      ∀ F : C(K, ℂ), (BoundedContinuousFunction.mkOfCompact F).compContinuous φ ∈ A :=
  ⟨fun ⟨ψ, hψ⟩ F ↦ mem_iff_exists_apply_toCompactification.2 ⟨F.comp ψ, fun x ↦ by simp [hψ]⟩,
    fun h ↦ ⟨lift φ h, lift_toCompactification φ h⟩⟩

end Compactification

end StarSubalgebra
