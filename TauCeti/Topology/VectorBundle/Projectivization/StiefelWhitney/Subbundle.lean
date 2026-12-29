/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Total
public import TauCeti.Topology.VectorBundle.Subbundle.Map
public import TauCeti.Topology.VectorBundle.Subbundle.Orthogonal

/-!
# The Stiefel–Whitney class of a subbundle

Let `E` be a real vector bundle with fibre inner products over a compact base, and let `W` be a
subbundle of `E`, given as a family of subspaces of the fibres with continuous local frames
(`TauCeti.HasLocalSubbundleFrames`). The total Stiefel–Whitney class of `W`
(`TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass`) is the class of the vector bundle these
subspaces form. It can be computed from any bundle embedded onto `W`
(`TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_of_range_eq`), and the Whitney sum
formula becomes `w(E) = w(W) w(W')` for complementary subbundles `W` and `W'`
(`TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_mul_of_isCompl`), in particular
`w(E) = w(W) w(Wᗮ)` (`TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_mul_orthogonal`).

## Main definitions

* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass`: the total Stiefel–Whitney class of a
  subbundle.

## Main results

* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_of_range_eq`: the class of a
  subbundle is that of any bundle embedded onto it.
* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_of_bijective_domRestrict`: the class
  of a subbundle is that of any bundle onto which it projects isomorphically.
* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_pullback`: `w(g^* W) = g^* w(W)`.
* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_mul_of_isCompl`:
  `w(E) = w(W) w(W')` for complementary subbundles `W` and `W'`.
* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_mul_orthogonal`:
  `w(E) = w(W) w(Wᗮ)`.
* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_one_add`: `w(W) = 1 + w₁(W)` for a
  line subbundle.
* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_comap_subtype`: the class of a
  subbundle of a subbundle can be computed in either ambient bundle.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1.
-/

public section

noncomputable section

open Bundle Module DirectSum Function Topology

namespace TauCeti

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]

namespace HasLocalSubbundleFrames

variable {n : ℕ} {W : Π x, Submodule ℝ (E x)}

/-- The **total Stiefel–Whitney class of a subbundle** `W` of `E` of rank `n`: the total class of
the vector bundle with fibres `W x`, the topology of a subspace of the total space of `E` and the
fibre inner products of `E`. -/
def totalStiefelWhitneyClass (hW : HasLocalSubbundleFrames F (Fin n) W) :
    ⨁ i, ModTwoCohomology (TopCat.of B) i :=
  letI := subbundleTopology F (F' := Fin n → ℝ) W
  letI := hW.fiberBundle
  haveI := hW.vectorBundle
  haveI := continuousFiberNorm_subbundle F (Fin n → ℝ) W
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (Fin n → ℝ)) := ⟨by simp⟩
  TauCeti.totalStiefelWhitneyClass (Fin n → ℝ) (fun x ↦ W x) (EuclideanSpace ℝ (Fin n))

omit [FiniteDimensional ℝ F] in
/-- The total Stiefel–Whitney class of a subbundle is that of the bundle with fibres `W x`. -/
theorem totalStiefelWhitneyClass_def (hW : HasLocalSubbundleFrames F (Fin n) W) :
    letI := subbundleTopology F (F' := Fin n → ℝ) W
    letI := hW.fiberBundle
    haveI := hW.vectorBundle
    haveI := continuousFiberNorm_subbundle F (Fin n → ℝ) W
    haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (Fin n → ℝ)) := ⟨by simp⟩
    hW.totalStiefelWhitneyClass =
      TauCeti.totalStiefelWhitneyClass (Fin n → ℝ) (fun x ↦ W x) (EuclideanSpace ℝ (Fin n)) :=
  (rfl)

omit [FiniteDimensional ℝ F] in
/-- To prove a statement about the class of a subbundle `W`, regard `W` as a vector bundle whose
total space is a subspace of that of `E`. -/
private theorem totalStiefelWhitneyClass_induction (hW : HasLocalSubbundleFrames F (Fin n) W)
    {p : (⨁ i, ModTwoCohomology (TopCat.of B) i) → Prop}
    (h : ∀ [TopologicalSpace (TotalSpace (Fin n → ℝ) fun x ↦ W x)]
      [FiberBundle (Fin n → ℝ) fun x ↦ W x] [VectorBundle ℝ (Fin n → ℝ) fun x ↦ W x]
      [ContinuousFiberNorm (Fin n → ℝ) fun x ↦ W x]
      [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (Fin n → ℝ))],
      IsEmbedding (fun v ↦ ⟨v.proj, v.snd⟩ :
        TotalSpace (Fin n → ℝ) (fun x ↦ W x) → TotalSpace F E) →
        p (TauCeti.totalStiefelWhitneyClass (Fin n → ℝ) (fun x ↦ W x)
          (EuclideanSpace ℝ (Fin n)))) :
    p hW.totalStiefelWhitneyClass := by
  let := subbundleTopology F (F' := Fin n → ℝ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → ℝ) W
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (Fin n → ℝ)) := ⟨by simp⟩
  rw [totalStiefelWhitneyClass_def]
  exact h (isEmbedding_totalSpace_subbundle F (Fin n → ℝ) W)

omit [FiniteDimensional ℝ F] in
/-- **The class of a subbundle is that of any bundle embedded onto it.** If `φ` is a continuous
fibrewise injective linear map from a bundle `E'` to `E` with range `W`, then the total
Stiefel–Whitney class of `W` is that of `E'`. -/
theorem totalStiefelWhitneyClass_eq_of_range_eq (hW : HasLocalSubbundleFrames F (Fin n) W)
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {E' : B → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ F')]
    {φ : Π x, E' x →ₗ[ℝ] E x} (hinj : ∀ x, Injective (φ x)) (hrange : ∀ x, (φ x).range = W x)
    (hφ : Continuous fun p : TotalSpace F' E' ↦ TotalSpace.mk' F p.proj (φ p.proj p.snd)) :
    hW.totalStiefelWhitneyClass =
      TauCeti.totalStiefelWhitneyClass F' E' (EuclideanSpace ℝ (Fin n)) := by
  refine hW.totalStiefelWhitneyClass_induction (p := (· = _)) fun hemb ↦ ?_
  have (x : B) : FiniteDimensional ℝ (E' x) := VectorBundle.finiteDimensional ℝ F' E' x
  let Φ (x : B) : E' x ≃L[ℝ] W x := ((LinearEquiv.ofInjective (φ x) (hinj x)).trans
    (LinearEquiv.ofEq _ _ (hrange x))).toContinuousLinearEquiv
  exact (totalStiefelWhitneyClass_eq_of_continuousLinearEquiv (Φ := Φ)
    (hemb.continuous_iff.2 hφ)).symm

omit [FiniteDimensional ℝ F] in
/-- **The class of a subbundle is that of any bundle onto which it projects isomorphically.** If
`ψ` is a continuous fibrewise linear map from `E` to a bundle `E''` that restricts to an isomorphism
from `W x` onto `E'' x` for every `x`, then the total Stiefel–Whitney class of `W` is that of
`E''`. -/
theorem totalStiefelWhitneyClass_eq_of_bijective_domRestrict
    (hW : HasLocalSubbundleFrames F (Fin n) W)
    {F'' : Type} [NormedAddCommGroup F''] [NormedSpace ℝ F''] [FiniteDimensional ℝ F'']
    {E'' : B → Type} [∀ x, NormedAddCommGroup (E'' x)] [∀ x, InnerProductSpace ℝ (E'' x)]
    [TopologicalSpace (TotalSpace F'' E'')] [FiberBundle F'' E''] [VectorBundle ℝ F'' E'']
    [ContinuousFiberNorm F'' E''] [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ F'')]
    {ψ : Π x, E x →L[ℝ] E'' x}
    (hψ : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' F'' p.proj (ψ p.proj p.snd))
    (hbij : ∀ x, Bijective ((ψ x).toLinearMap.domRestrict (W x))) :
    hW.totalStiefelWhitneyClass =
      TauCeti.totalStiefelWhitneyClass F'' E'' (EuclideanSpace ℝ (Fin n)) := by
  refine hW.totalStiefelWhitneyClass_induction (p := (· = _)) fun hemb ↦ ?_
  have (x : B) : FiniteDimensional ℝ (W x) :=
    VectorBundle.finiteDimensional ℝ (Fin n → ℝ) (fun x ↦ W x) x
  exact totalStiefelWhitneyClass_eq_of_continuousLinearEquiv
    (Φ := fun x ↦ (LinearEquiv.ofBijective _ (hbij x)).toContinuousLinearEquiv)
    (hψ.comp hemb.continuous)

omit [FiniteDimensional ℝ F] in
/-- **Naturality of the class of a subbundle**: the class of the pullback of a subbundle `W` along
`g` is the pullback of the class of `W`, `w(g^* W) = g^* w(W)`. -/
@[simp]
theorem totalStiefelWhitneyClass_pullback (hW : HasLocalSubbundleFrames F (Fin n) W)
    {B' : Type} [TopologicalSpace B'] [CompactSpace B'] (g : C(B', B)) :
    (hW.pullback g).totalStiefelWhitneyClass =
      TopCat.singularCohomologyAlgHom (TopCat.ofHom g) hW.totalStiefelWhitneyClass := by
  refine hW.totalStiefelWhitneyClass_induction
    (p := fun a ↦ _ = TopCat.singularCohomologyAlgHom (TopCat.ofHom g) a) fun hemb ↦ ?_
  rw [← TauCeti.totalStiefelWhitneyClass_pullback]
  -- The pullback bundle `g^* W` is embedded onto the subspaces `W (g y)` of the fibres of `g^* E`
  -- by the pullback of the inclusion `W → E`.
  exact (hW.pullback g).totalStiefelWhitneyClass_eq_of_range_eq
    (φ := fun y ↦ (W (g y)).subtype) (fun y ↦ (W (g y)).subtype_injective)
    (fun y ↦ (W (g y)).range_subtype)
    (Pullback.continuous_fiberwise (Φ := fun x ↦ (W x).subtype) hemb.continuous g)

/-- **The Whitney sum formula for complementary subbundles**: if the subbundles `W` and `W'` of
`E` are complementary in every fibre, then `w(E) = w(W) w(W')`. -/
theorem totalStiefelWhitneyClass_eq_mul_of_isCompl {m : ℕ} {W' : Π x, Submodule ℝ (E x)}
    (hW : HasLocalSubbundleFrames F (Fin n) W) (hW' : HasLocalSubbundleFrames F (Fin m) W')
    (h : ∀ x, IsCompl (W x) (W' x)) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)] :
    TauCeti.totalStiefelWhitneyClass F E V =
      hW.totalStiefelWhitneyClass * hW'.totalStiefelWhitneyClass := by
  obtain hB | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty B
  · have : IsEmpty (TopCat.of B) := hB
    exact Subsingleton.elim _ _
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  have hnm : n + m = finrank ℝ F := by
    rw [← (VectorBundle.continuousLinearEquivAt ℝ F E x₀).finrank_eq,
      ← Submodule.finrank_add_eq_of_isCompl (h x₀)]
    simp [hW.finrank_eq x₀, hW'.finrank_eq x₀]
  refine hW.totalStiefelWhitneyClass_induction (p := (_ = · * _)) fun hemb ↦ ?_
  refine hW'.totalStiefelWhitneyClass_induction (p := (_ = _ * ·)) fun hemb' ↦ ?_
  have : Fact (finrank ℝ V = finrank ℝ ((Fin n → ℝ) × (Fin m → ℝ))) :=
    ⟨by simp [(Fact.out : finrank ℝ V = finrank ℝ F), ← hnm]⟩
  -- The bundle `E` is isomorphic to the direct sum by `(v, w) ↦ v + w`.
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousLinearEquiv_hermitianSum_of_isCompl h hemb.continuous
    hemb'.continuous
  rw [← totalStiefelWhitneyClass_eq_of_continuousLinearEquiv hΦ]
  exact totalStiefelWhitneyClass_hermitianSum

/-- **The Whitney sum formula for a subbundle and its orthogonal complement**:
`w(E) = w(W) w(Wᗮ)`. -/
theorem totalStiefelWhitneyClass_eq_mul_orthogonal (hW : HasLocalSubbundleFrames F (Fin n) W)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)] :
    TauCeti.totalStiefelWhitneyClass F E V =
      hW.totalStiefelWhitneyClass * hW.orthogonal.totalStiefelWhitneyClass :=
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  hW.totalStiefelWhitneyClass_eq_mul_of_isCompl hW.orthogonal fun x ↦ (W x).isCompl_orthogonal

omit [FiniteDimensional ℝ F] in
/-- The total Stiefel–Whitney class of a line subbundle is `1 + w₁`. -/
theorem totalStiefelWhitneyClass_eq_one_add (hW : HasLocalSubbundleFrames F (Fin 1) W) :
    hW.totalStiefelWhitneyClass = 1 + DirectSum.of _ 1 (hW.totalStiefelWhitneyClass 1) := by
  refine hW.totalStiefelWhitneyClass_induction (p := fun a ↦ a = 1 + DirectSum.of _ 1 (a 1))
    fun _ ↦ ?_
  rw [totalStiefelWhitneyClass_apply]
  exact totalStiefelWhitneyClass_eq_one_add_of_finrank_eq_one (by simp)

omit [FiniteDimensional ℝ F] in
/-- The class of a subbundle `V` contained in a subbundle `W` of `E` does not depend on whether `V`
is regarded as a subbundle of `W` or of `E`. -/
theorem totalStiefelWhitneyClass_comap_subtype {k : ℕ} {V : Π x, Submodule ℝ (E x)}
    (hV : HasLocalSubbundleFrames F (Fin k) V) (hW : HasLocalSubbundleFrames F (Fin n) W)
    (hVW : ∀ x, V x ≤ W x) :
    letI := subbundleTopology F (F' := Fin n → ℝ) W
    letI := hW.fiberBundle
    haveI := hW.vectorBundle
    haveI := continuousFiberNorm_subbundle F (Fin n → ℝ) W
    (hV.comap_subtype (F' := Fin n → ℝ) hVW).totalStiefelWhitneyClass =
      hV.totalStiefelWhitneyClass := by
  let := subbundleTopology F (F' := Fin n → ℝ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → ℝ) W
  have hV' := hV.comap_subtype (F' := Fin n → ℝ) hVW
  refine hV'.totalStiefelWhitneyClass_induction (p := (· = _)) fun hemb ↦ ?_
  refine (hV.totalStiefelWhitneyClass_eq_of_range_eq
    (φ := fun x ↦ (W x).subtype ∘ₗ ((V x).comap (W x).subtype).subtype)
    (fun x ↦ (W x).subtype_injective.comp (Submodule.subtype_injective _)) (fun x ↦ ?_) ?_).symm
  · rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_subtype,
      inf_eq_right.2 (hVW x)]
  · exact (isEmbedding_totalSpace_subbundle F _ W).continuous.comp hemb.continuous

end HasLocalSubbundleFrames

end TauCeti
