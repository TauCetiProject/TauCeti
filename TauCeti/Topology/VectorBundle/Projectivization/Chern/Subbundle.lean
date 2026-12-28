/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Chern.WhitneySum
public import TauCeti.Topology.VectorBundle.Subbundle.Map
public import TauCeti.Topology.VectorBundle.Subbundle.Orthogonal

/-!
# The Chern class of a subbundle

Let `E` be a complex vector bundle with fibre inner products over a compact base, and let `W` be a
subbundle of `E`, given as a family of subspaces of the fibres with continuous local frames
(`TauCeti.HasLocalSubbundleFrames`). The total Chern class of `W`
(`TauCeti.HasLocalSubbundleFrames.totalChernClass`) is the class of the vector bundle these
subspaces form. It can be computed from any bundle embedded onto `W`
(`TauCeti.HasLocalSubbundleFrames.totalChernClass_eq_of_range_eq`), and the Whitney sum formula
becomes `c(E) = c(W) c(W')` for complementary subbundles `W` and `W'`
(`TauCeti.HasLocalSubbundleFrames.totalChernClass_eq_mul_of_isCompl`), in particular
`c(E) = c(W) c(Wᗮ)` (`TauCeti.HasLocalSubbundleFrames.totalChernClass_eq_mul_orthogonal`).
These are the steps of the computation of the Chern classes of a bundle split into lines, in
`TauCeti.Topology.VectorBundle.Projectivization.Splitting.Chern`.

## Main definitions

* `TauCeti.HasLocalSubbundleFrames.totalChernClass`: the total Chern class of a subbundle.

## Main results

* `TauCeti.HasLocalSubbundleFrames.totalChernClass_eq_of_range_eq`: the class of a subbundle is that
  of any bundle embedded onto it.
* `TauCeti.HasLocalSubbundleFrames.totalChernClass_pullback`: `c(g^* W) = g^* c(W)`.
* `TauCeti.HasLocalSubbundleFrames.totalChernClass_eq_mul_of_isCompl`: `c(E) = c(W) c(W')` for
  complementary subbundles `W` and `W'`.
* `TauCeti.HasLocalSubbundleFrames.totalChernClass_eq_mul_orthogonal`: `c(E) = c(W) c(Wᗮ)`.
* `TauCeti.HasLocalSubbundleFrames.hermitianSum_orthogonal_induction`: to prove a statement about
  `E`, regard `W` and `Wᗮ` as vector bundles and `E` as isomorphic to `W ⊕ Wᗮ`.
* `TauCeti.HasLocalSubbundleFrames.totalChernClass_eq_one_add`: `c(W) = 1 + c₁(W)` for a line
  subbundle.
* `TauCeti.HasLocalSubbundleFrames.totalChernClass_comap_subtype`: the class of a subbundle of a
  subbundle can be computed in either ambient bundle.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum Function Topology

namespace TauCeti

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

/-- The even integral cohomology `i ↦ H²ⁱ(X; ℤ)`, graded by `i`. -/
local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E]

namespace HasLocalSubbundleFrames

variable {n : ℕ} {W : Π x, Submodule ℂ (E x)}

/-- The **total Chern class of a subbundle** `W` of `E` of rank `n`: the total Chern class of the
vector bundle with fibres `W x`, the topology of a subspace of the total space of `E` and the fibre
inner products of `E`. -/
def totalChernClass (hW : HasLocalSubbundleFrames F (Fin n) W) : ⨁ i, evenH(TopCat.of B) i :=
  letI := subbundleTopology F (F' := Fin n → ℂ) W
  letI := hW.fiberBundle
  haveI := hW.vectorBundle
  haveI := continuousFiberNorm_subbundle F (Fin n → ℂ) W
  haveI : Fact (finrank ℂ (EuclideanSpace ℂ (Fin n)) = finrank ℂ (Fin n → ℂ)) := ⟨by simp⟩
  TauCeti.totalChernClass (Fin n → ℂ) (fun x ↦ W x) (EuclideanSpace ℂ (Fin n))

omit [FiniteDimensional ℂ F] in
/-- The total Chern class of a subbundle is that of the bundle with fibres `W x`. -/
theorem totalChernClass_def (hW : HasLocalSubbundleFrames F (Fin n) W) :
    letI := subbundleTopology F (F' := Fin n → ℂ) W
    letI := hW.fiberBundle
    haveI := hW.vectorBundle
    haveI := continuousFiberNorm_subbundle F (Fin n → ℂ) W
    haveI : Fact (finrank ℂ (EuclideanSpace ℂ (Fin n)) = finrank ℂ (Fin n → ℂ)) := ⟨by simp⟩
    hW.totalChernClass =
      TauCeti.totalChernClass (Fin n → ℂ) (fun x ↦ W x) (EuclideanSpace ℂ (Fin n)) :=
  (rfl)

omit [FiniteDimensional ℂ F] in
/-- To prove a statement about the class of a subbundle `W`, regard `W` as a vector bundle whose
total space is a subspace of that of `E`. -/
private theorem totalChernClass_induction (hW : HasLocalSubbundleFrames F (Fin n) W)
    {p : (⨁ i, evenH(TopCat.of B) i) → Prop}
    (h : ∀ [TopologicalSpace (TotalSpace (Fin n → ℂ) fun x ↦ W x)]
      [FiberBundle (Fin n → ℂ) fun x ↦ W x] [VectorBundle ℂ (Fin n → ℂ) fun x ↦ W x]
      [ContinuousFiberNorm (Fin n → ℂ) fun x ↦ W x]
      [Fact (finrank ℂ (EuclideanSpace ℂ (Fin n)) = finrank ℂ (Fin n → ℂ))],
      IsEmbedding (fun v ↦ ⟨v.proj, v.snd⟩ :
        TotalSpace (Fin n → ℂ) (fun x ↦ W x) → TotalSpace F E) →
        p (TauCeti.totalChernClass (Fin n → ℂ) (fun x ↦ W x) (EuclideanSpace ℂ (Fin n)))) :
    p hW.totalChernClass := by
  let := subbundleTopology F (F' := Fin n → ℂ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → ℂ) W
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin n)) = finrank ℂ (Fin n → ℂ)) := ⟨by simp⟩
  rw [totalChernClass_def]
  exact h (isEmbedding_totalSpace_subbundle F (Fin n → ℂ) W)

omit [FiniteDimensional ℂ F] in
/-- **The class of a subbundle is that of any bundle embedded onto it.** If `φ` is a continuous
fibrewise injective linear map from a bundle `E'` to `E` with range `W`, then the total Chern class
of `W` is that of `E'`. -/
theorem totalChernClass_eq_of_range_eq (hW : HasLocalSubbundleFrames F (Fin n) W)
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {E' : B → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [ContinuousFiberNorm F' E'] {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] [FiniteDimensional ℂ V'] [Fact (finrank ℂ V' = finrank ℂ F')]
    {φ : Π x, E' x →ₗ[ℂ] E x} (hinj : ∀ x, Injective (φ x)) (hrange : ∀ x, (φ x).range = W x)
    (hφ : Continuous fun p : TotalSpace F' E' ↦ TotalSpace.mk' F p.proj (φ p.proj p.snd)) :
    hW.totalChernClass = TauCeti.totalChernClass F' E' V' := by
  refine hW.totalChernClass_induction (p := (· = _)) fun hemb ↦ ?_
  have (x : B) : FiniteDimensional ℂ (E' x) := VectorBundle.finiteDimensional ℂ F' E' x
  let Φ (x : B) : E' x ≃L[ℂ] W x := ((LinearEquiv.ofInjective (φ x) (hinj x)).trans
    (LinearEquiv.ofEq _ _ (hrange x))).toContinuousLinearEquiv
  exact (totalChernClass_eq_of_continuousLinearEquiv (Φ := Φ) (hemb.continuous_iff.2 hφ)).symm

omit [FiniteDimensional ℂ F] in
/-- **Naturality of the class of a subbundle**: the class of the pullback of a subbundle `W` along
`g` is the pullback of the class of `W`, `c(g^* W) = g^* c(W)`. -/
@[simp]
theorem totalChernClass_pullback (hW : HasLocalSubbundleFrames F (Fin n) W)
    {B' : Type} [TopologicalSpace B'] [CompactSpace B'] (g : C(B', B)) :
    (hW.pullback g).totalChernClass =
      TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom g) hW.totalChernClass := by
  refine hW.totalChernClass_induction
    (p := fun a ↦ _ = TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom g) a) fun hemb ↦ ?_
  rw [← TauCeti.totalChernClass_pullback]
  -- The pullback bundle `g^* W` is embedded onto the subspaces `W (g y)` of the fibres of `g^* E`
  -- by the pullback of the inclusion `W → E`.
  exact (hW.pullback g).totalChernClass_eq_of_range_eq
    (φ := fun y ↦ (W (g y)).subtype) (fun y ↦ (W (g y)).subtype_injective)
    (fun y ↦ (W (g y)).range_subtype)
    (Pullback.continuous_fiberwise (Φ := fun x ↦ (W x).subtype) hemb.continuous g)

/-- **The Whitney sum formula for complementary subbundles**: if the subbundles `W` and `W'` of
`E` are complementary in every fibre, then `c(E) = c(W) c(W')`. -/
theorem totalChernClass_eq_mul_of_isCompl {m : ℕ} {W' : Π x, Submodule ℂ (E x)}
    (hW : HasLocalSubbundleFrames F (Fin n) W) (hW' : HasLocalSubbundleFrames F (Fin m) W')
    (h : ∀ x, IsCompl (W x) (W' x)) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)] :
    TauCeti.totalChernClass F E V = hW.totalChernClass * hW'.totalChernClass := by
  obtain hB | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty B
  · have : IsEmpty (TopCat.of B) := hB
    exact Subsingleton.elim _ _
  have (x : B) : FiniteDimensional ℂ (E x) := VectorBundle.finiteDimensional ℂ F E x
  have hnm : n + m = finrank ℂ F := by
    rw [← (VectorBundle.continuousLinearEquivAt ℂ F E x₀).finrank_eq,
      ← Submodule.finrank_add_eq_of_isCompl (h x₀)]
    simp [hW.finrank_eq x₀, hW'.finrank_eq x₀]
  refine hW.totalChernClass_induction (p := (_ = · * _)) fun hemb ↦ ?_
  refine hW'.totalChernClass_induction (p := (_ = _ * ·)) fun hemb' ↦ ?_
  have : Fact (finrank ℂ V = finrank ℂ ((Fin n → ℂ) × (Fin m → ℂ))) :=
    ⟨by simp [(Fact.out : finrank ℂ V = finrank ℂ F), ← hnm]⟩
  -- The bundle `E` is isomorphic to the direct sum by `(v, w) ↦ v + w`.
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousLinearEquiv_hermitianSum_of_isCompl h hemb.continuous
    hemb'.continuous
  rw [← totalChernClass_eq_of_continuousLinearEquiv (V' := V) hΦ]
  exact totalChernClass_hermitianSum

/-- **The Whitney sum formula for a subbundle and its orthogonal complement**:
`c(E) = c(W) c(Wᗮ)`. -/
theorem totalChernClass_eq_mul_orthogonal (hW : HasLocalSubbundleFrames F (Fin n) W)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)] :
    TauCeti.totalChernClass F E V = hW.totalChernClass * hW.orthogonal.totalChernClass :=
  have (x : B) : FiniteDimensional ℂ (E x) := VectorBundle.finiteDimensional ℂ F E x
  hW.totalChernClass_eq_mul_of_isCompl hW.orthogonal fun x ↦ (W x).isCompl_orthogonal

omit [CompactSpace B] in
/-- **Splitting off a subbundle.** To prove a statement about a bundle `E` of rank `n + m` with a
subbundle `W` of rank `n`, regard `W` and its orthogonal complement `Wᗮ` as vector bundles with the
fibre inner products of `E`, and `E` as isomorphic to their orthogonal direct sum by a fibrewise
linear equivalence `Φ` that is continuous on total spaces. The `Fact`s are those needed to form the
Chern classes of `W`, `Wᗮ` and `W ⊕ Wᗮ`, the last with the same model `V` as for `E`. -/
theorem hermitianSum_orthogonal_induction (hW : HasLocalSubbundleFrames F (Fin n) W) {m : ℕ}
    (hF : finrank ℂ F = n + m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fact (finrank ℂ V = finrank ℂ F)] {p : Prop}
    (h : ∀ [TopologicalSpace (TotalSpace (Fin n → ℂ) fun x ↦ W x)]
      [FiberBundle (Fin n → ℂ) fun x ↦ W x] [VectorBundle ℂ (Fin n → ℂ) fun x ↦ W x]
      [ContinuousFiberNorm (Fin n → ℂ) fun x ↦ W x]
      [TopologicalSpace (TotalSpace (Fin m → ℂ) fun x ↦ (W x)ᗮ)]
      [FiberBundle (Fin m → ℂ) fun x ↦ (W x)ᗮ] [VectorBundle ℂ (Fin m → ℂ) fun x ↦ (W x)ᗮ]
      [ContinuousFiberNorm (Fin m → ℂ) fun x ↦ (W x)ᗮ]
      [Fact (finrank ℂ (EuclideanSpace ℂ (Fin n)) = finrank ℂ (Fin n → ℂ))]
      [Fact (finrank ℂ (EuclideanSpace ℂ (Fin m)) = finrank ℂ (Fin m → ℂ))]
      [Fact (finrank ℂ V = finrank ℂ ((Fin n → ℂ) × (Fin m → ℂ)))]
      (Φ : Π x, HermitianSum ℂ (fun x ↦ W x) (fun x ↦ (W x)ᗮ) x ≃L[ℂ] E x),
      (Continuous fun v : TotalSpace ((Fin n → ℂ) × (Fin m → ℂ))
          (HermitianSum ℂ (fun x ↦ W x) fun x ↦ (W x)ᗮ) ↦
        TotalSpace.mk' F v.proj (Φ v.proj v.snd)) → p) : p := by
  let := subbundleTopology F (F' := Fin n → ℂ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → ℂ) W
  have hWc : HasLocalSubbundleFrames F (Fin m) fun x ↦ (W x)ᗮ := by
    simpa [hF] using hW.orthogonal
  let := subbundleTopology F (F' := Fin m → ℂ) fun x ↦ (W x)ᗮ
  let := hWc.fiberBundle
  have := hWc.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin m → ℂ) fun x ↦ (W x)ᗮ
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin n)) = finrank ℂ (Fin n → ℂ)) := ⟨by simp⟩
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin m)) = finrank ℂ (Fin m → ℂ)) := ⟨by simp⟩
  have : Fact (finrank ℂ V = finrank ℂ ((Fin n → ℂ) × (Fin m → ℂ))) :=
    ⟨by simp [(Fact.out : finrank ℂ V = finrank ℂ F), hF]⟩
  have (x : B) : FiniteDimensional ℂ (E x) := VectorBundle.finiteDimensional ℂ F E x
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousLinearEquiv_hermitianSum_of_isCompl
    (fun x ↦ (W x).isCompl_orthogonal)
    (isEmbedding_totalSpace_subbundle F (Fin n → ℂ) W).continuous
    (isEmbedding_totalSpace_subbundle F (Fin m → ℂ) fun x ↦ (W x)ᗮ).continuous
  exact h Φ hΦ

omit [FiniteDimensional ℂ F] in
/-- The total Chern class of a line subbundle is `1 + c₁`. -/
theorem totalChernClass_eq_one_add (hW : HasLocalSubbundleFrames F (Fin 1) W) :
    hW.totalChernClass = 1 + DirectSum.of _ 1 (hW.totalChernClass 1) := by
  refine hW.totalChernClass_induction (p := fun a ↦ a = 1 + DirectSum.of _ 1 (a 1)) fun _ ↦ ?_
  rw [totalChernClass_apply]
  exact totalChernClass_eq_one_add_of_finrank_eq_one (by simp)

omit [FiniteDimensional ℂ F] in
/-- The class of a subbundle `V` contained in a subbundle `W` of `E` does not depend on whether `V`
is regarded as a subbundle of `W` or of `E`. -/
theorem totalChernClass_comap_subtype {k : ℕ} {V : Π x, Submodule ℂ (E x)}
    (hV : HasLocalSubbundleFrames F (Fin k) V) (hW : HasLocalSubbundleFrames F (Fin n) W)
    (hVW : ∀ x, V x ≤ W x) :
    letI := subbundleTopology F (F' := Fin n → ℂ) W
    letI := hW.fiberBundle
    haveI := hW.vectorBundle
    haveI := continuousFiberNorm_subbundle F (Fin n → ℂ) W
    (hV.comap_subtype (F' := Fin n → ℂ) hVW).totalChernClass = hV.totalChernClass := by
  let := subbundleTopology F (F' := Fin n → ℂ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → ℂ) W
  have hV' := hV.comap_subtype (F' := Fin n → ℂ) hVW
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin k)) = finrank ℂ (Fin k → ℂ)) := ⟨by simp⟩
  refine hV'.totalChernClass_induction (p := (· = _)) fun hemb ↦ ?_
  refine (hV.totalChernClass_eq_of_range_eq
    (φ := fun x ↦ (W x).subtype ∘ₗ ((V x).comap (W x).subtype).subtype)
    (fun x ↦ (W x).subtype_injective.comp (Submodule.subtype_injective _)) (fun x ↦ ?_) ?_).symm
  · rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_subtype,
      inf_eq_right.2 (hVW x)]
  · exact (isEmbedding_totalSpace_subbundle F _ W).continuous.comp hemb.continuous

end HasLocalSubbundleFrames

end TauCeti
