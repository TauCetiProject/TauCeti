/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Sphere
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.LinearPencil
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Topology.Circle.Degree.Disc

/-!
# Bundles clutched by linear pencils

Let `X` be a paracompact regular space over which idempotent endomorphisms of bundles split, for
instance a compact Hausdorff space (`TauCeti.FiniteRankAtlas.isIdempotentComplete`). Let `E` and `F`
be complex vector bundles over `X` and `z a + b` an invertible linear pencil from `E` to `F` over
`X × S¹`. We show that the bundle over `X × S²` clutched by `zᵏ (z a + b)` is the direct sum of two
bundles clutched by powers of `z`: by `zᵏ⁺¹` from the inner spectral subbundle `V` of `E`
(`TauCeti.FiniteRankAtlas.linearPencilInner`) and by `zᵏ` from the outer one `W`
(`TauCeti.FiniteRankAtlas.linearPencilOuter`). For `k = 0` the first bundle is the twist of `V` by
the line bundle with clutching function `z`, and the second is the pullback of `W`.

The splitting `E = V ⊕ W` carries the pencil to the pencils `z S + (1 - S)` on `V` and `W`, where
`S` is the restriction of `(a + b)⁻¹ a`. The eigenvalues of `S` have real part greater than `1 / 2`
on `V` and less than `1 / 2` on `W`. It follows that `z S + (1 - S)` is invertible on `W` for all
`z` in the closed unit disc, so it extends to the disc around zero and can be removed. On `V`, the
function `S + w (1 - S)` of `w = z⁻¹` is invertible for all `w` in the closed unit disc, so
`z S + (1 - S) = z (S + z⁻¹ (1 - S))` can be replaced by `z`. This change of trivialization over the
two discs takes the place of the usual homotopy of clutching functions.

## Main results

* `TauCeti.FiniteRankAtlas.nonempty_sphereClutchingFunctor_obj_linearPencil_iso_biprod`: the
  splitting of the bundle clutched by `zᵏ (z a + b)`.
* `TauCeti.FiniteRankAtlas.nonempty_sphereClutchingFunctor_obj_linearPencil_iso_biprod_pullback`:
  the case `k = 0`.
* `TauCeti.FiniteRankAtlas.exists_iso_hom_eq_linearPencilHom_biprod`: the pencil `diag(z, 1)` on a
  direct sum `E ⊕ W` and the bundle it clutches.

## Implementation notes

The fibre over `(x, ζ)` of the pullback of `E` to `X × S¹`, or to the product with the disc, is that
of `E` over `x`, but only after unfolding `pullback`. Where the proofs below compare fibre maps over
the product with fibre maps over `X`, lemmas are therefore applied by unification, as terms, rather
than by `rw`.

A clutching datum contains an isomorphism between values of `pullbackFunctor`, which are the
pullbacks of the two bundles by unfolding `pullbackFunctor`. The clutching isomorphisms below are
stated between the pullbacks and used in data through this identification.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math. 112
  (1964), 229–247, §4.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §2.2.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.1.
-/

public section

open CategoryTheory CategoryTheory.Limits Metric Module.End
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u

variable {X : Type u} [TopologicalSpace X] {E F : FiniteRankAtlas ℂ X}

/-- If `s w * ν + t w` never vanishes for `w` in the unit disc and `ν` an eigenvalue of the
endomorphism `S`, the maps `s w S + t w` form an automorphism over the product with the disc. -/
private theorem exists_iso_fiberMap_eq_smul_add {A : FiniteRankAtlas ℂ X} {S : A ⟶ A}
    (s t : C(closedBall (0 : ℂ) 1, ℂ))
    (h : ∀ w x ν, HasEigenvalue (S.fiberMap x) ν → s w * ν + t w ≠ 0) :
    ∃ α : A.pullback (ContinuousMap.fst : C(X × closedBall (0 : ℂ) 1, X)) ≅ A.pullback .fst,
      ∀ x w (v : A.Fiber x), α.hom.fiberMap (x, w) v = s w • S.fiberMap x v + t w • v := by
  let r : C(X × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) := .snd
  let φ := s.comp r • pullbackMap (ContinuousMap.fst : C(X × closedBall (0 : ℂ) 1, X)) S +
    t.comp r • 𝟙 (A.pullback .fst)
  have hφ : IsIso φ := isIso_smul_add_smul_id_iff.2 fun ⟨x, w⟩ ν hν ↦ by
    rw [fiberMap_pullbackMap] at hν
    exact h w x ν hν
  refine ⟨asIso φ, fun x w v ↦ ?_⟩
  -- The fibre over `(x, w)` is that over `x` only by unfolding `pullback`, so the lemmas are
  -- applied by unification.
  have hS := (fiberMap_smul (s.comp r) (pullbackMap .fst S) (x, w)).trans
    (congrArg (s w • ·) (fiberMap_pullbackMap .fst S (x, w)))
  have h1 := (fiberMap_smul (t.comp r) (𝟙 (A.pullback .fst)) (x, w)).trans
    (congrArg (t w • ·) (fiberMap_id (A.pullback .fst) (x, w)))
  exact LinearMap.congr_fun ((fiberMap_add _ _ (x, w)).trans (congrArg₂ (· + ·) hS h1)) v

/-- The clutching isomorphism `zᵏ (z a + b)`, written with `TauCeti.FiniteRankAtlas.circlePowIso`,
is `zᵏ` times the pencil. -/
private theorem trans_circlePowIso_hom_eq {a b : E ⟶ F}
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst}
    (hφ : φ.hom = linearPencilHom a b) (k : ℤ) :
    (φ ≪≫ circlePowIso _ k).hom = circlePow X k • linearPencilHom a b := by
  simp [hφ]

variable [ParacompactSpace X] [RegularSpace X]

/-- **The clutching function `diag(z, 1)`.** The linear pencil that is `z` on `E` and `1` on `W` is
an automorphism over `X × S¹`, the identity over `X × {1}`. It clutches the direct sum of the bundle
clutched from `E` by `z` and the pullback of `W`. -/
theorem exists_iso_hom_eq_linearPencilHom_biprod (E W : FiniteRankAtlas ℂ X) :
    ∃ φ : (E ⊞ W).pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ (E ⊞ W).pullback .fst,
      φ.hom = linearPencilHom (biprod.fst ≫ biprod.inl) (biprod.snd ≫ biprod.inr) ∧
        sliceIso φ 1 = .refl _ ∧
          Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨E ⊞ W, E ⊞ W, φ⟩ ≅
            (sphereClutchingFunctor ℂ X).obj ⟨E, E, circlePowIso _ 1⟩ ⊞
              W.pullback (ContinuousMap.fst : C(X × OnePoint ℂ, X))) := by
  have h₁ : linearPencilHom (𝟙 E) 0 = (circlePowIso (E.pullback .fst) 1).hom := by
    simp [linearPencilHom_def]
  have h₂ : linearPencilHom 0 (𝟙 W) = 𝟙 (W.pullback .fst) := by
    simp [linearPencilHom_def]
  have : IsIso (linearPencilHom (𝟙 E) 0) := by rw [h₁]; infer_instance
  have : IsIso (linearPencilHom 0 (𝟙 W)) := by rw [h₂]; infer_instance
  have ha : biprod.fst ≫ biprod.inl = biprod.map (𝟙 E) (0 : W ⟶ W) := by
    apply biprod.hom_ext <;> simp
  have hb : biprod.snd ≫ biprod.inr = biprod.map (0 : E ⟶ E) (𝟙 W) := by
    apply biprod.hom_ext <;> simp
  rw [ha, hb]
  let φ := asIso (linearPencilHom (biprod.map (𝟙 E) (0 : W ⟶ W)) (biprod.map (0 : E ⟶ E) (𝟙 W)))
  have h₃ : pullbackMap .fst biprod.fst ≫ (circlePowIso (E.pullback .fst) 1).hom =
      φ.hom ≫ pullbackMap .fst (biprod.fst : E ⊞ W ⟶ E) := by
    rw [asIso_hom, linearPencilHom_comp_pullbackMap]
    simp [linearPencilHom_def]
  have h₄ : pullbackMap .fst biprod.snd =
      φ.hom ≫ pullbackMap .fst (biprod.snd : E ⊞ W ⟶ W) := by
    rw [asIso_hom, linearPencilHom_comp_pullbackMap]
    simp [linearPencilHom_def]
  refine ⟨φ, rfl, Iso.ext ?_, ?_⟩
  · rw [sliceIso_hom]
    refine (sliceHom_linearPencilHom 1 _ _).trans ?_
    apply biprod.hom_ext <;> simp
  · obtain ⟨e⟩ := nonempty_prodClutchingFunctor_obj_refl_iso (sq := OnePoint.isPushout_prod_disc X)
      (hm := isClosedEmbedding_circleToClosedBall zero_lt_one) W
    -- By definition the clutching isomorphisms of the three data are `φ`, `z` and the identity, so
    -- `h₃` and `h₄` are applied as terms.
    obtain ⟨e'⟩ := nonempty_prodClutchingFunctor_obj_iso_biprod
      (sq := OnePoint.isPushout_prod_disc X)
      (hm := isClosedEmbedding_circleToClosedBall zero_lt_one) (P := ⟨E, E, circlePowIso _ 1⟩)
      (Q := ⟨W, W, .refl _⟩) (R := ⟨E ⊞ W, E ⊞ W, φ⟩) (.refl _) (.refl _)
      (by rw [Iso.refl_hom, Category.id_comp]; exact h₃)
      (by rw [Iso.refl_hom, Category.id_comp]; exact (Category.comp_id _).trans h₄)
    exact ⟨e' ≪≫ biprod.mapIso (.refl _) e⟩

/-- If the eigenvalues of `S` have real part greater than `1 / 2`, the clutching function
`zᵏ (z S + (1 - S))` gives the same bundle as `zᵏ⁺¹`: the function `S + z⁻¹ (1 - S)` extends to the
disc around infinity as an automorphism. -/
private theorem nonempty_sphereClutchingFunctor_obj_iso_of_one_half_lt {V : FiniteRankAtlas ℂ X}
    {S : V ⟶ V} (hS : SpectrumAvoids S {w | 1 / 2 < w.re}ᶜ) {k : ℤ}
    {f p : V.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ V.pullback .fst}
    (hf : f.hom = circlePow X k • linearPencilHom S (𝟙 V - S))
    (hp : p.hom = circlePow X (k + 1) • 𝟙 _) :
    Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨V, V, f⟩ ≅
      (sphereClutchingFunctor ℂ X).obj ⟨V, V, p⟩) := by
  obtain ⟨β, hβ⟩ := exists_iso_fiberMap_eq_smul_add (S := S) ⟨fun w ↦ 1 - (w : ℂ), by fun_prop⟩
    ⟨fun w ↦ (w : ℂ), by fun_prop⟩ fun w x ν hν ↦ by
      have h1 : 1 / 2 < ν.re := by
        by_contra h
        exact spectrumAvoids_iff_not_hasEigenvalue.1 hS x ν h hν
      have := Complex.one_add_sub_one_mul_ne_zero (z := w) (ν := 1 - ν)
        (mem_closedBall_zero_iff.1 w.property) (by rw [Complex.sub_re, Complex.one_re]; linarith)
      convert this using 1
      simp only [ContinuousMap.coe_mk]
      ring
  refine Nonempty.map Iso.symm <| (nonempty_sphereClutchingFunctor_obj_iso_obj_iff
    (P := ⟨V, V, p⟩) (Q := ⟨V, V, f⟩)).2 ⟨.refl _, β, fun x ζ v ↦ ?_⟩
  let w := circleToClosedBall zero_le_one ζ⁻¹
  have key : (ζ : ℂ) ^ k • ((ζ : ℂ) • S.fiberMap x v + (𝟙 V - S).fiberMap x v) =
      (1 - w : ℂ) • S.fiberMap x ((ζ : ℂ) ^ (k + 1) • v) + (w : ℂ) • (ζ : ℂ) ^ (k + 1) • v := by
    have hζ : (ζ : ℂ) ≠ 0 := ζ.coe_ne_zero
    simp only [fiberMap_sub, fiberMap_id, map_smul, zpow_add_one₀ hζ, w, coe_circleToClosedBall,
      Circle.coe_inv, LinearMap.sub_apply, LinearMap.id_apply]
    match_scalars
    · field_simp
      ring
    · field_simp
  simp only [hf, hp, Iso.refl_hom, fiberMap_id, fiberMap_smul, circlePow_apply,
    fiberMap_linearPencilHom]
  exact key.trans (hβ x w _).symm

/-- If the eigenvalues of `S` have real part less than `1 / 2`, the clutching function
`zᵏ (z S + (1 - S))` gives the same bundle as `zᵏ`: the function `z S + (1 - S)` extends to the disc
around zero as an automorphism. -/
private theorem nonempty_sphereClutchingFunctor_obj_iso_of_lt_one_half {W : FiniteRankAtlas ℂ X}
    {S : W ⟶ W} (hS : SpectrumAvoids S {w | 1 / 2 ≤ w.re}) {k : ℤ}
    {f q : W.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ W.pullback .fst}
    (hf : f.hom = circlePow X k • linearPencilHom S (𝟙 W - S))
    (hq : q.hom = circlePow X k • 𝟙 _) :
    Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨W, W, f⟩ ≅
      (sphereClutchingFunctor ℂ X).obj ⟨W, W, q⟩) := by
  obtain ⟨α, hα⟩ := exists_iso_fiberMap_eq_smul_add (S := S) ⟨fun w ↦ (w : ℂ) - 1, by fun_prop⟩ 1
    fun w x ν hν ↦ (add_comm _ _).trans_ne <|
      Complex.one_add_sub_one_mul_ne_zero (mem_closedBall_zero_iff.1 w.property)
        (not_le.1 fun h ↦ spectrumAvoids_iff_not_hasEigenvalue.1 hS x ν h hν)
  refine (nonempty_sphereClutchingFunctor_obj_iso_obj_iff
    (P := ⟨W, W, f⟩) (Q := ⟨W, W, q⟩)).2 ⟨α, .refl _, fun x ζ v ↦ ?_⟩
  have key : (circleToClosedBall zero_le_one ζ - 1 : ℂ) • S.fiberMap x v + (1 : ℂ) • v =
      (ζ : ℂ) • S.fiberMap x v + (𝟙 W - S).fiberMap x v := by
    simp only [fiberMap_sub, fiberMap_id, coe_circleToClosedBall, LinearMap.sub_apply,
      LinearMap.id_apply]
    module
  simp only [hf, hq, Iso.refl_hom, fiberMap_id, fiberMap_smul, circlePow_apply,
    fiberMap_linearPencilHom]
  exact congrArg ((ζ : ℂ) ^ k • ·) ((hα x _ v).trans key)

variable [IsIdempotentComplete (FiniteRankAtlas ℂ X)]

omit [ParacompactSpace X] [RegularSpace X] in
/-- The projection to a spectral subbundle for the operator `(a + b)⁻¹ a`, with restriction `S`,
intertwines the clutching isomorphisms `zᵏ (z a + b)` and `zᵏ (z S + (1 - S))`. -/
private theorem pullbackMap_spectralRetract_r_comp_trans_circlePowIso_hom {a b : E ⟶ F}
    [IsIso (a + b)]
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst}
    (hφ : φ.hom = linearPencilHom a b) {U : Set ℂ}
    (hU : SpectrumAvoids (pencilOperator a b) (frontier U))
    {ψ : (spectralSubbundle _ U hU).pullback (ContinuousMap.fst : C(X × Circle, X)) ≅
      (spectralSubbundle _ U hU).pullback .fst}
    (hψ : ψ.hom = linearPencilHom (spectralRestrict hU) (𝟙 _ - spectralRestrict hU)) (k : ℤ) :
    pullbackMap .fst (spectralRetract hU).r ≫ (ψ ≪≫ circlePowIso _ k).hom =
      (φ ≪≫ circlePowIso _ k).hom ≫ pullbackMap .fst (inv (a + b) ≫ (spectralRetract hU).r) := by
  rw [trans_circlePowIso_hom_eq hφ, trans_circlePowIso_hom_eq hψ, Linear.comp_smul,
    Linear.smul_comp, linearPencilHom_comp_pullbackMap_spectralRetract_r]

/-- **Splitting of the bundle clutched by a linear pencil.** Let `z a + b` be an invertible pencil
from `E` to `F`, with inner and outer spectral subbundles `V` and `W` of `E`. The bundle over
`X × S²` clutched from `E` and `F` by `zᵏ (z a + b)` is the direct sum of the bundle clutched from
`V` by `zᵏ⁺¹` and the bundle clutched from `W` by `zᵏ`. -/
theorem nonempty_sphereClutchingFunctor_obj_linearPencil_iso_biprod (a b : E ⟶ F)
    [IsIso (linearPencilHom a b)]
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst}
    (hφ : φ.hom = linearPencilHom a b) (k : ℤ) :
    Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨E, F, φ ≪≫ circlePowIso _ k⟩ ≅
      (sphereClutchingFunctor ℂ X).obj
          ⟨linearPencilInner a b, linearPencilInner a b, circlePowIso _ (k + 1)⟩ ⊞
        (sphereClutchingFunctor ℂ X).obj
          ⟨linearPencilOuter a b, linearPencilOuter a b, circlePowIso _ k⟩) := by
  have h := spectrumAvoids_pencilOperator a b
  have hV := spectrumAvoids_spectralRestrict_compl_right h
  have hW := spectrumAvoids_spectralRestrict_pencilOperator_outer a b
  -- The restrictions `S` of the operator to the two subbundles give invertible pencils
  -- `z S + (1 - S)`, and the clutching datum splits into the data given by these.
  have := isIso_linearPencilHom_id_sub_iff.2 (hV.mono fun w hw ↦ hw.le.not_gt)
  have := isIso_linearPencilHom_id_sub_iff.2 (hW.mono fun w hw ↦ hw.ge)
  let p := asIso (linearPencilHom (spectralRestrict h) (𝟙 _ - spectralRestrict h))
  let q := asIso (linearPencilHom (spectralRestrict h.frontier_compl)
    (𝟙 _ - spectralRestrict h.frontier_compl))
  let c := (asIso (a + b)).symm ≪≫ spectralSplitting h
  have hc₁ : c.hom ≫ biprod.fst = inv (a + b) ≫ (spectralRetract h).r := by simp [c]
  have hc₂ : c.hom ≫ biprod.snd = inv (a + b) ≫ (spectralRetract h.frontier_compl).r := by simp [c]
  obtain ⟨e⟩ := nonempty_prodClutchingFunctor_obj_iso_biprod
    (sq := OnePoint.isPushout_prod_disc X)
    (hm := isClosedEmbedding_circleToClosedBall zero_lt_one)
    (R := ⟨E, F, φ ≪≫ circlePowIso _ k⟩) (P := ⟨_, _, p ≪≫ circlePowIso _ k⟩)
    (Q := ⟨_, _, q ≪≫ circlePowIso _ k⟩) (spectralSplitting h) c
    (by
      rw [hc₁, spectralSplitting_hom, biprod.lift_fst]
      exact pullbackMap_spectralRetract_r_comp_trans_circlePowIso_hom hφ h (asIso_hom _) k)
    (by
      rw [hc₂, spectralSplitting_hom, biprod.lift_snd]
      exact pullbackMap_spectralRetract_r_comp_trans_circlePowIso_hom hφ h.frontier_compl
        (asIso_hom _) k)
  -- Replace the two pencils by `z` and `1`.
  obtain ⟨e₁⟩ := nonempty_sphereClutchingFunctor_obj_iso_of_one_half_lt hV
    (trans_circlePowIso_hom_eq (asIso_hom _) k) (circlePowIso_hom _ (k + 1))
  obtain ⟨e₂⟩ := nonempty_sphereClutchingFunctor_obj_iso_of_lt_one_half hW
    (trans_circlePowIso_hom_eq (asIso_hom _) k) (circlePowIso_hom _ k)
  exact ⟨e ≪≫ biprod.mapIso e₁ e₂⟩

/-- **Splitting of the bundle clutched by a linear pencil**, without a power of `z`. The bundle over
`X × S²` clutched by an invertible pencil `z a + b` is the direct sum of the bundle clutched from
the inner spectral subbundle by `z` and the pullback of the outer spectral subbundle. -/
theorem nonempty_sphereClutchingFunctor_obj_linearPencil_iso_biprod_pullback (a b : E ⟶ F)
    [IsIso (linearPencilHom a b)]
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst}
    (hφ : φ.hom = linearPencilHom a b) :
    Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨E, F, φ⟩ ≅
      (sphereClutchingFunctor ℂ X).obj
          ⟨linearPencilInner a b, linearPencilInner a b, circlePowIso _ 1⟩ ⊞
        (linearPencilOuter a b).pullback (ContinuousMap.fst : C(X × OnePoint ℂ, X))) := by
  obtain ⟨e⟩ := nonempty_sphereClutchingFunctor_obj_linearPencil_iso_biprod a b hφ 0
  obtain ⟨e'⟩ := nonempty_prodClutchingFunctor_obj_refl_iso (sq := OnePoint.isPushout_prod_disc X)
    (hm := isClosedEmbedding_circleToClosedBall zero_lt_one) (linearPencilOuter a b)
  simp only [circlePowIso_zero, zero_add] at e
  -- In `e` the bundle is clutched by `φ ≪≫ Iso.refl _`.
  rw [← Iso.trans_refl φ]
  exact ⟨e ≪≫ biprod.mapIso (.refl _) e'⟩

end TauCeti.FiniteRankAtlas
