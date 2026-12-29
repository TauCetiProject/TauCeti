/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Sphere
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.LinearPencil
import TauCeti.Analysis.Complex.NormSq
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.Topology.Circle.Degree.Disc

/-!
# Bundles clutched by linear pencils

Let `E` and `F` be complex vector bundles over a paracompact regular space `X`, for instance a
compact Hausdorff space, and `z a + b` an invertible linear pencil from `E` to `F` over `X × S¹`. We
show that the bundle over `X × S²` clutched by `zᵏ (z a + b)` is the direct sum of two bundles
clutched by powers of `z`: by `zᵏ⁺¹` from the inner spectral subbundle `V` of `E`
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

/-- If `z` is in the unit disc and `ν` in the half-plane `re w < 1 / 2`, then `z ν + (1 - ν)` does
not vanish. -/
private theorem sub_one_mul_add_one_ne_zero {z ν : ℂ} (hz : ‖z‖ ≤ 1) (hν : ν.re < 1 / 2) :
    (z - 1) * ν + 1 ≠ 0 := by
  intro h
  have h1 : z ≠ 1 := by rintro rfl; simp at h
  have h2 : ν = (1 - z)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination -h)
  exact hν.not_ge (h2 ▸ (Complex.one_half_le_re_inv_one_sub_iff h1).2 hz)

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

/-- The clutching function `zᵏ (z a + b)` on vectors. -/
private theorem fiberMap_circlePow_smul_linearPencilHom_apply (k : ℤ) (a b : E ⟶ F) (x : X)
    (ζ : Circle) (v : E.Fiber x) :
    (circlePow X k • linearPencilHom a b).fiberMap (x, ζ) v =
      (ζ : ℂ) ^ k • ((ζ : ℂ) • a.fiberMap x v + b.fiberMap x v) :=
  LinearMap.congr_fun ((fiberMap_smul _ _ _).trans
    (congrArg₂ (· • ·) (circlePow_apply k (x, ζ)) (fiberMap_linearPencilHom a b x ζ))) v

/-- The clutching function `zᵏ` on vectors. -/
private theorem fiberMap_circlePow_smul_id_apply (k : ℤ) (x : X) (ζ : Circle) (v : E.Fiber x) :
    (circlePow X k • 𝟙 (E.pullback .fst)).fiberMap (x, ζ) v = (ζ : ℂ) ^ k • v :=
  LinearMap.congr_fun ((fiberMap_smul (circlePow X k) (𝟙 (E.pullback .fst)) (x, ζ)).trans
    (congrArg₂ (· • ·) (circlePow_apply k (x, ζ)) (fiberMap_id (E.pullback .fst) (x, ζ)))) v

/-- An invertible pencil times a power of the coordinate of the circle is a clutching
isomorphism. -/
private theorem exists_iso_hom_eq_circlePow_smul (k : ℤ) (a b : E ⟶ F)
    [IsIso (linearPencilHom a b)] :
    ∃ f : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst,
      f.hom = circlePow X k • linearPencilHom a b := by
  have h : circlePow X k * circlePow X (-k) = 1 := by
    rw [← circlePow_add, add_neg_cancel, circlePow_zero]
  exact ⟨⟨circlePow X k • linearPencilHom a b, circlePow X (-k) • inv (linearPencilHom a b),
    by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, h, one_smul, IsIso.hom_inv_id],
    by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm, h, one_smul,
      IsIso.inv_hom_id]⟩, rfl⟩

variable [ParacompactSpace X] [RegularSpace X]

/-- Two complementary retracts `V` and `W` of `E`, and an isomorphism `c : E ≅ F`, split the bundle
clutched by `f` if `f` corresponds under them to isomorphisms `p` and `q`. -/
private theorem nonempty_sphereClutchingFunctor_obj_iso_biprod {V W : FiniteRankAtlas ℂ X}
    (R : Retract V E) (T : Retract W E) (hRT : R.r ≫ R.i + T.r ≫ T.i = 𝟙 E) (c : E ≅ F)
    {f : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst}
    {p : V.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ V.pullback .fst}
    {q : W.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ W.pullback .fst}
    (hpi : pullbackMap .fst R.i ≫ f.hom = p.hom ≫ pullbackMap .fst (R.i ≫ c.hom))
    (hpr : pullbackMap .fst R.r ≫ p.hom = f.hom ≫ pullbackMap .fst (c.inv ≫ R.r))
    (hqi : pullbackMap .fst T.i ≫ f.hom = q.hom ≫ pullbackMap .fst (T.i ≫ c.hom))
    (hqr : pullbackMap .fst T.r ≫ q.hom = f.hom ≫ pullbackMap .fst (c.inv ≫ T.r)) :
    Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨E, F, f⟩ ≅
      (sphereClutchingFunctor ℂ X).obj ⟨V, V, p⟩ ⊞ (sphereClutchingFunctor ℂ X).obj ⟨W, W, q⟩) := by
  let iV : (⟨V, V, p⟩ : ProdClutchingData ℂ X Circle) ⟶ ⟨E, F, f⟩ := ⟨R.i, R.i ≫ c.hom, hpi⟩
  let rV : (⟨E, F, f⟩ : ProdClutchingData ℂ X Circle) ⟶ ⟨V, V, p⟩ := ⟨R.r, c.inv ≫ R.r, hpr⟩
  let iW : (⟨W, W, q⟩ : ProdClutchingData ℂ X Circle) ⟶ ⟨E, F, f⟩ := ⟨T.i, T.i ≫ c.hom, hqi⟩
  let rW : (⟨E, F, f⟩ : ProdClutchingData ℂ X Circle) ⟶ ⟨W, W, q⟩ := ⟨T.r, c.inv ≫ T.r, hqr⟩
  have hV : iV ≫ rV = 𝟙 _ := by ext : 1 <;> simp [iV, rV]
  have hW : iW ≫ rW = 𝟙 _ := by ext : 1 <;> simp [iW, rW]
  have h : rV ≫ iV + rW ≫ iW = 𝟙 _ := by
    ext : 1
    · simpa [iV, rV, iW, rW] using hRT
    · have := congrArg (c.inv ≫ · ≫ c.hom) hRT
      simpa [iV, rV, iW, rW] using this
  let G := sphereClutchingFunctor ℂ X
  exact ⟨isoBiprodOfRetracts (G.map iV) (G.map rV) (G.map iW) (G.map rW)
    (by rw [← G.map_comp, hV, G.map_id]) (by rw [← G.map_comp, hW, G.map_id])
    (by rw [← G.map_comp, ← G.map_comp, ← G.map_add, h, G.map_id])⟩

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
      have := sub_one_mul_add_one_ne_zero (z := w) (ν := 1 - ν)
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
    rw [fiberMap_sub, fiberMap_id, map_smul, zpow_add_one₀ hζ, coe_circleToClosedBall,
      Circle.coe_inv, LinearMap.sub_apply, LinearMap.id_apply]
    match_scalars
    · field_simp
      ring
    · field_simp
  rw [hf, hp, Iso.refl_hom, fiberMap_id]
  exact (fiberMap_circlePow_smul_linearPencilHom_apply k S (𝟙 V - S) x ζ v).trans <|
    key.trans <| (hβ x w _).symm.trans <|
      congrArg (β.hom.fiberMap (x, w)) (fiberMap_circlePow_smul_id_apply (k + 1) x ζ v).symm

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
    fun w x ν hν ↦ sub_one_mul_add_one_ne_zero (mem_closedBall_zero_iff.1 w.property)
      (not_le.1 fun h ↦ spectrumAvoids_iff_not_hasEigenvalue.1 hS x ν h hν)
  refine (nonempty_sphereClutchingFunctor_obj_iso_obj_iff
    (P := ⟨W, W, f⟩) (Q := ⟨W, W, q⟩)).2 ⟨α, .refl _, fun x ζ v ↦ ?_⟩
  have key : (circleToClosedBall zero_le_one ζ - 1 : ℂ) • S.fiberMap x v + (1 : ℂ) • v =
      (ζ : ℂ) • S.fiberMap x v + (𝟙 W - S).fiberMap x v := by
    rw [fiberMap_sub, fiberMap_id, coe_circleToClosedBall, LinearMap.sub_apply, LinearMap.id_apply]
    module
  rw [hf, hq, Iso.refl_hom, fiberMap_id]
  exact (fiberMap_circlePow_smul_id_apply k x ζ _).trans <|
    (congrArg ((ζ : ℂ) ^ k • ·) ((hα x _ v).trans key)).trans
      (fiberMap_circlePow_smul_linearPencilHom_apply k S (𝟙 W - S) x ζ v).symm

variable [IsIdempotentComplete (FiniteRankAtlas ℂ X)]

/-- **Splitting of the bundle clutched by a linear pencil.** Let `z a + b` be an invertible pencil
from `E` to `F`, with inner and outer spectral subbundles `V` and `W` of `E`. The bundle over
`X × S²` clutched from `E` and `F` by `zᵏ (z a + b)` is the direct sum of the bundle clutched from
`V` by `zᵏ⁺¹` and the bundle clutched from `W` by `zᵏ`. -/
theorem nonempty_sphereClutchingFunctor_obj_linearPencil_iso_biprod (a b : E ⟶ F)
    [IsIso (linearPencilHom a b)] {k : ℤ}
    {f : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst}
    {p : (linearPencilInner a b).pullback (ContinuousMap.fst : C(X × Circle, X)) ≅
      (linearPencilInner a b).pullback .fst}
    {q : (linearPencilOuter a b).pullback (ContinuousMap.fst : C(X × Circle, X)) ≅
      (linearPencilOuter a b).pullback .fst}
    (hf : f.hom = circlePow X k • linearPencilHom a b) (hp : p.hom = circlePow X (k + 1) • 𝟙 _)
    (hq : q.hom = circlePow X k • 𝟙 _) :
    Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨E, F, f⟩ ≅
      (sphereClutchingFunctor ℂ X).obj ⟨linearPencilInner a b, linearPencilInner a b, p⟩ ⊞
        (sphereClutchingFunctor ℂ X).obj ⟨linearPencilOuter a b, linearPencilOuter a b, q⟩) := by
  have h := spectrumAvoids_pencilOperator a b
  have hV := spectrumAvoids_spectralRestrict_compl_right h
  have hW := spectrumAvoids_spectralRestrict_pencilOperator_outer a b
  -- The restrictions `S` of the operator to the two subbundles give invertible pencils
  -- `z S + (1 - S)`, and the clutching data split into the data given by these.
  have := isIso_linearPencilHom_id_sub_iff.2 (hV.mono fun w hw ↦ hw.le.not_gt)
  have := isIso_linearPencilHom_id_sub_iff.2 (hW.mono fun w hw ↦ hw.ge)
  obtain ⟨p', hp'⟩ := exists_iso_hom_eq_circlePow_smul k (spectralRestrict h)
    (𝟙 _ - spectralRestrict h)
  obtain ⟨q', hq'⟩ := exists_iso_hom_eq_circlePow_smul k (spectralRestrict h.frontier_compl)
    (𝟙 _ - spectralRestrict h.frontier_compl)
  obtain ⟨e⟩ := nonempty_sphereClutchingFunctor_obj_iso_biprod (f := f) (p := p') (q := q')
    (spectralRetract h) (spectralRetract h.frontier_compl)
    (by rw [spectralRetract_r_i, spectralRetract_r_i, spectralProjector_compl h, add_sub_cancel])
    (asIso (a + b))
    (by rw [hf, hp', asIso_hom, Linear.comp_smul, Linear.smul_comp,
      linearPencilHom_spectralRestrict_comp])
    (by rw [hf, hp', asIso_inv, Linear.comp_smul, Linear.smul_comp,
      linearPencilHom_comp_pullbackMap_spectralRetract_r])
    (by rw [hf, hq', asIso_hom, Linear.comp_smul, Linear.smul_comp,
      linearPencilHom_spectralRestrict_comp])
    (by rw [hf, hq', asIso_inv, Linear.comp_smul, Linear.smul_comp,
      linearPencilHom_comp_pullbackMap_spectralRetract_r])
  -- Replace the two pencils by `z` and `1`.
  obtain ⟨e₁⟩ := nonempty_sphereClutchingFunctor_obj_iso_of_one_half_lt hV hp' hp
  obtain ⟨e₂⟩ := nonempty_sphereClutchingFunctor_obj_iso_of_lt_one_half hW hq' hq
  exact ⟨e ≪≫ biprod.mapIso e₁ e₂⟩

/-- **Splitting of the bundle clutched by a linear pencil**, without a power of `z`. The bundle over
`X × S²` clutched by an invertible pencil `z a + b` is the direct sum of the bundle clutched from
the inner spectral subbundle by `z` and the pullback of the outer spectral subbundle. -/
theorem nonempty_sphereClutchingFunctor_obj_linearPencil_iso_biprod_pullback (a b : E ⟶ F)
    [IsIso (linearPencilHom a b)]
    {f : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst}
    {p : (linearPencilInner a b).pullback (ContinuousMap.fst : C(X × Circle, X)) ≅
      (linearPencilInner a b).pullback .fst}
    (hf : f.hom = linearPencilHom a b) (hp : p.hom = circlePow X 1 • 𝟙 _) :
    Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨E, F, f⟩ ≅
      (sphereClutchingFunctor ℂ X).obj ⟨linearPencilInner a b, linearPencilInner a b, p⟩ ⊞
        (linearPencilOuter a b).pullback (ContinuousMap.fst : C(X × OnePoint ℂ, X))) := by
  obtain ⟨e⟩ := nonempty_sphereClutchingFunctor_obj_linearPencil_iso_biprod a b (k := 0)
    (f := f) (p := p) (q := .refl _) (by rw [hf, circlePow_zero, one_smul])
    (by rw [hp, zero_add]) (by rw [Iso.refl_hom, circlePow_zero, one_smul])
  exact (nonempty_prodClutchingFunctor_obj_refl_iso (linearPencilOuter a b)).map fun e' ↦
    e ≪≫ biprod.mapIso (.refl _) e'

end TauCeti.FiniteRankAtlas
