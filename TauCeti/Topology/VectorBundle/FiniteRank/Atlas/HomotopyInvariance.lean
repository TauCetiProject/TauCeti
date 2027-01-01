/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateHom
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.HomotopyInvariance
public import TauCeti.Topology.Homotopy.Homotopic.PathComponent
public import TauCeti.Topology.PathComponent
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Analysis.Normed.Algebra.RealField
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Homotopy invariance of pullbacks of variable-rank bundle atlases

Over a paracompact R₁ base `X`, for instance a paracompact Hausdorff space, the pullbacks of a
variable-rank atlas `A : FiniteRankAtlas 𝕜 Y` along homotopic maps `f₀ f₁ : C(X, Y)` are isomorphic
(`TauCeti.FiniteRankAtlas.nonempty_pullback_iso_pullback_of_homotopic`). The scalars `𝕜` form a
complete normed `ℝ`-algebra, such as `ℝ` or `ℂ`. No bounded-rank, finite-cover or compactness
hypothesis is needed.

The rank of `A` is locally constant, so it is constant along each track `t ↦ H (t, x)` of a
homotopy `H` from `f₀` to `f₁`. Hence on the clopen locus of `X` where both pulled-back ranks equal
`n`, the homotopy restricts to a homotopy of maps into the rank-`n` stratum of `Y`, and the
constant-rank theorem `TauCeti.FiniteRankBundleCore.nonempty_pullback_iso_pullback_of_homotopic`
applies to the rank-`n` stratum core of `A`, the clopen locus being again paracompact. These
stratumwise isomorphisms assemble by `TauCeti.FiniteRankAtlas.ofStratumCoordinateHom` into a bundle
map which is bijective on every fibre, hence an isomorphism
(`TauCeti.FiniteRankAtlas.isIso_iff_bijective`).

The same criterion shows that a pulled-back bundle map is an isomorphism exactly when the original
map is bijective on the fibres over the image (`TauCeti.FiniteRankAtlas.isIso_pullbackMap_iff`,
`TauCeti.FiniteRankAtlas.pullbackIsoOfBijective`). Two isomorphisms `σ₀ σ₁ : A ≅ D` of atlases over
`X` are *homotopic through isomorphisms* (`CategoryTheory.Iso.FiniteRankAtlasHomotopic`) when they
are the ends of an isomorphism between the pullbacks of `A` and `D` to `X × [0, 1]`. Pullback along
a continuous map preserves this relation (`CategoryTheory.Iso.FiniteRankAtlasHomotopic.pullback`),
and so do composition and inversion of isomorphisms
(`CategoryTheory.Iso.FiniteRankAtlasHomotopic.hcomp`,
`CategoryTheory.Iso.FiniteRankAtlasHomotopic.symm₂`).
The straight line between two bundle maps `f g : A ⟶ D` is a bundle map over `X × [0, 1]`
(`TauCeti.FiniteRankAtlas.lineMapHom`); it gives such a homotopy when it is bijective on fibres
(`CategoryTheory.Iso.FiniteRankAtlasHomotopic.of_bijective_lineMapHom`). This applies to the
identity and a unipotent automorphism
(`CategoryTheory.Iso.FiniteRankAtlasHomotopic.refl_of_isNilpotent_sub_one`), for instance one with
unipotent matrix on a sum of copies of a bundle
(`CategoryTheory.Iso.FiniteRankAtlasHomotopic.exists_refl_of_isNilpotent_matrix_sub_one`).

If `T` is contractible and `X × T` is paracompact and R₁, every bundle over `X × T` is pulled back
from `X` (`TauCeti.FiniteRankAtlas.essSurj_pullbackFunctor_fst`). For every `T`, the pullbacks of an
isomorphism over `X × T` along maps `z ↦ (b z, c₀ z)` and `z ↦ (b z, c₁ z)` are homotopic when `c₀`
and `c₁` are (`TauCeti.FiniteRankAtlas.finiteRankAtlasHomotopic_mapIso_prodMk`).

Every bundle over a contractible paracompact R₁ space is trivial
(`TauCeti.FiniteRankAtlas.nonempty_iso_trivial_of_contractibleSpace`).

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.2, Theorem 1.6.
-/

public section

open Bundle CategoryTheory

namespace TauCeti.FiniteRankAtlas

section PullbackIso

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X X' : Type*} [TopologicalSpace X]
  [TopologicalSpace X'] (f : C(X', X)) {A D : FiniteRankAtlas 𝕜 X}

/-- A pulled-back bundle morphism is an isomorphism exactly when the original morphism is
bijective on every fibre over the image of the map. -/
theorem isIso_pullbackMap_iff (g : A ⟶ D) :
    IsIso (pullbackMap f g) ↔ ∀ x', Function.Bijective (g.fiberMap (f x')) := by
  simp only [isIso_iff_bijective, fiberMap_pullbackMap]
  -- The fibre `(A.pullback f).Fiber x'` is `A.Fiber (f x')` by definition (the rank of
  -- `pullback` is exposed for this), so the two sides agree after unfolding it.
  exact Iff.rfl

/-- The pullback of an isomorphism of bundles is an isomorphism. -/
instance isIso_pullbackMap (g : A ⟶ D) [IsIso g] : IsIso (pullbackMap f g) :=
  (isIso_pullbackMap_iff f g).2 fun x' ↦ (isIso_iff_bijective g).1 inferInstance (f x')

/-- If `g + h` is an isomorphism, so is the sum of the pullbacks of `g` and `h`. -/
instance isIso_pullbackMap_add_pullbackMap (g h : A ⟶ D) [IsIso (g + h)] :
    IsIso (pullbackMap f g + pullbackMap f h) := by
  rw [← pullbackMap_add]
  infer_instance

/-- The isomorphism `A.pullback f ≅ D.pullback f` given by a bundle morphism `g : A ⟶ D` that is
bijective on every fibre over the image of `f`. -/
noncomputable def pullbackIsoOfBijective (g : A ⟶ D)
    (hg : ∀ x', Function.Bijective (g.fiberMap (f x'))) : A.pullback f ≅ D.pullback f :=
  haveI := (isIso_pullbackMap_iff f g).2 hg
  asIso (pullbackMap f g)

@[simp]
theorem pullbackIsoOfBijective_hom (g : A ⟶ D)
    (hg : ∀ x', Function.Bijective (g.fiberMap (f x'))) :
    (pullbackIsoOfBijective f g hg).hom = pullbackMap f g := (rfl)

theorem fiberMap_pullbackIsoOfBijective_hom (g : A ⟶ D)
    (hg : ∀ x', Function.Bijective (g.fiberMap (f x'))) (x' : X') :
    (pullbackIsoOfBijective f g hg).hom.fiberMap x' = g.fiberMap (f x') := by
  rw [pullbackIsoOfBijective_hom, fiberMap_pullbackMap]

end PullbackIso

section LineMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {X : Type*}
  [TopologicalSpace X] {A D : FiniteRankAtlas 𝕜 X}

/-- The straight line from a bundle map `f` to a bundle map `g`, as a bundle map over
`X × [0, 1]`. Its fibre map over `(x, t)` is `(1 - t) f_x + t g_x`. -/
noncomputable def lineMapHom (f g : A ⟶ D) :
    A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ⟶ D.pullback ContinuousMap.fst :=
  AffineMap.lineMap (pullbackMap .fst f) (pullbackMap .fst g)
    (⟨fun p ↦ algebraMap ℝ 𝕜 p.2, by fun_prop⟩ : C(X × unitInterval, 𝕜))

/-- The fibre map of the straight line over `(x, t)` is the point at `t` of the straight line
between the fibre maps over `x`. -/
@[simp] theorem fiberMap_lineMapHom (f g : A ⟶ D) (x : X) (t : unitInterval) :
    (lineMapHom f g).fiberMap (x, t) =
      AffineMap.lineMap (f.fiberMap x) (g.fiberMap x) (algebraMap ℝ 𝕜 t) := by
  simp only [lineMapHom, AffineMap.lineMap_apply_module', fiberMap_add, fiberMap_smul,
    fiberMap_sub, fiberMap_pullbackMap]
  -- The fibres of the pullbacks over `(x, t)` are literally those of `A` and `D` over `x`.
  rfl

/-- The straight line from `f` to `g` restricts to `f` at `0`. -/
theorem fiberMap_lineMapHom_zero (f g : A ⟶ D) (x : X) :
    (lineMapHom f g).fiberMap (x, 0) = f.fiberMap x := by
  -- Applied by unification, since the fibre over `(x, 0)` is that over `x` by unfolding `pullback`.
  have h : AffineMap.lineMap (f.fiberMap x) (g.fiberMap x)
      (algebraMap ℝ 𝕜 ((0 : unitInterval) : ℝ)) = f.fiberMap x := by simp
  exact (fiberMap_lineMapHom f g x 0).trans h

/-- The straight line from `f` to `g` restricts to `g` at `1`. -/
theorem fiberMap_lineMapHom_one (f g : A ⟶ D) (x : X) :
    (lineMapHom f g).fiberMap (x, 1) = g.fiberMap x := by
  -- Applied by unification, since the fibre over `(x, 1)` is that over `x` by unfolding `pullback`.
  have h : AffineMap.lineMap (f.fiberMap x) (g.fiberMap x)
      (algebraMap ℝ 𝕜 ((1 : unitInterval) : ℝ)) = g.fiberMap x := by simp
  exact (fiberMap_lineMapHom f g x 1).trans h

/-- The straight line from a bundle map to itself is constant. -/
@[simp] theorem lineMapHom_self (f : A ⟶ D) : lineMapHom f f = pullbackMap .fst f :=
  AffineMap.lineMap_same_apply _ _

end LineMap

end TauCeti.FiniteRankAtlas

namespace CategoryTheory.Iso

open TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [TopologicalSpace X]
  {A D : FiniteRankAtlas 𝕜 X}

/-- Two isomorphisms `σ₀ σ₁ : A ≅ D` of bundle atlases over `X` are *homotopic through
isomorphisms* when they are the two ends of a continuous path of isomorphisms: an isomorphism of
the pullbacks of `A` and `D` to `X × [0, 1]` whose fibre maps over `(x, 0)` and `(x, 1)` are
those of `σ₀` and `σ₁`. -/
-- Expose the definition so that a homotopy can be built and destructured as an existential.
@[expose]
def FiniteRankAtlasHomotopic (σ₀ σ₁ : A ≅ D) : Prop :=
  ∃ σ : A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ≅ D.pullback ContinuousMap.fst,
    ∀ x, σ.hom.fiberMap (x, 0) = σ₀.hom.fiberMap x ∧ σ.hom.fiberMap (x, 1) = σ₁.hom.fiberMap x

/-- Every isomorphism is homotopic to itself through the constant path. -/
theorem FiniteRankAtlasHomotopic.refl (σ : A ≅ D) : σ.FiniteRankAtlasHomotopic σ :=
  ⟨(FiniteRankAtlas.pullbackFunctor 𝕜 ContinuousMap.fst).mapIso σ, fun x ↦
    ⟨FiniteRankAtlas.fiberMap_pullbackMap _ σ.hom (x, 0),
      FiniteRankAtlas.fiberMap_pullbackMap _ σ.hom (x, 1)⟩⟩

/-- Pulling back along a continuous map preserves homotopies through isomorphisms. -/
theorem FiniteRankAtlasHomotopic.pullback {σ₀ σ₁ : A ≅ D} (h : σ₀.FiniteRankAtlasHomotopic σ₁)
    {X' : Type*} [TopologicalSpace X'] (f : C(X', X)) :
    ((FiniteRankAtlas.pullbackFunctor 𝕜 f).mapIso σ₀).FiniteRankAtlasHomotopic
      ((FiniteRankAtlas.pullbackFunctor 𝕜 f).mapIso σ₁) := by
  obtain ⟨σ, hσ⟩ := h
  -- Pulling `σ` back along `f × id` gives an isomorphism between the pullbacks along
  -- `f ∘ fst`, which are literally the iterated pullbacks (`FiniteRankAtlas.pullback_comp`).
  refine ⟨(FiniteRankAtlas.pullbackFunctor 𝕜 (f.prodMap (.id unitInterval))).mapIso σ,
    fun x ↦ ⟨?_, ?_⟩⟩
  · exact (FiniteRankAtlas.fiberMap_pullbackMap _ σ.hom (x, 0)).trans <|
      (hσ (f x)).1.trans (FiniteRankAtlas.fiberMap_pullbackMap f σ₀.hom x).symm
  · exact (FiniteRankAtlas.fiberMap_pullbackMap _ σ.hom (x, 1)).trans <|
      (hσ (f x)).2.trans (FiniteRankAtlas.fiberMap_pullbackMap f σ₁.hom x).symm

/-- Composites of homotopic isomorphisms are homotopic. -/
theorem FiniteRankAtlasHomotopic.hcomp {C : FiniteRankAtlas 𝕜 X} {σ₀ σ₁ : A ≅ D}
    {τ₀ τ₁ : D ≅ C}
    (hσ : σ₀.FiniteRankAtlasHomotopic σ₁) (hτ : τ₀.FiniteRankAtlasHomotopic τ₁) :
    (σ₀ ≪≫ τ₀).FiniteRankAtlasHomotopic (σ₁ ≪≫ τ₁) := by
  obtain ⟨σ, hσ⟩ := hσ
  obtain ⟨τ, hτ⟩ := hτ
  -- The fibres over `(x, t)` are those over `x` only by unfolding `pullback`, so the congruences
  -- are applied by unification.
  refine ⟨σ ≪≫ τ, fun x ↦ ⟨?_, ?_⟩⟩
  · simp only [trans_hom, FiniteRankAtlas.fiberMap_comp]
    exact congrArg₂ (· ∘ₗ ·) (hτ x).1 (hσ x).1
  · simp only [trans_hom, FiniteRankAtlas.fiberMap_comp]
    exact congrArg₂ (· ∘ₗ ·) (hτ x).2 (hσ x).2

/-- Inverses of homotopic isomorphisms are homotopic. -/
theorem FiniteRankAtlasHomotopic.symm₂ {σ₀ σ₁ : A ≅ D}
    (h : σ₀.FiniteRankAtlasHomotopic σ₁) : σ₀.symm.FiniteRankAtlasHomotopic σ₁.symm := by
  obtain ⟨σ, hσ⟩ := h
  have key (τ : A ≅ D) (x : X) (t : unitInterval)
      (hτ : σ.hom.fiberMap (x, t) = τ.hom.fiberMap x) :
      σ.inv.fiberMap (x, t) = τ.inv.fiberMap x := by
    -- Write `v` as `τ.hom (τ.inv v)`. The fibres over `(x, t)` are those over `x` only by unfolding
    -- `pullback`, so the inverse laws are applied by unification.
    refine LinearMap.ext fun v ↦ ?_
    refine Eq.trans ?_ (σ.finiteRankAtlas_fiberMap_hom_inv_id_apply (x, t) (τ.inv.fiberMap x v))
    exact congrArg (σ.inv.fiberMap (x, t)) <| ((LinearMap.congr_fun hτ _).trans
      (τ.finiteRankAtlas_fiberMap_inv_hom_id_apply x v)).symm
  exact ⟨σ.symm, fun x ↦ ⟨key σ₀ x 0 (hσ x).1, key σ₁ x 1 (hσ x).2⟩⟩

/-- Two isomorphisms are homotopic through isomorphisms when the straight line between them is
bijective on every fibre. -/
theorem FiniteRankAtlasHomotopic.of_bijective_lineMapHom [NormedAlgebra ℝ 𝕜] {σ₀ σ₁ : A ≅ D}
    (h : ∀ w, Function.Bijective ((FiniteRankAtlas.lineMapHom σ₀.hom σ₁.hom).fiberMap w)) :
    σ₀.FiniteRankAtlasHomotopic σ₁ :=
  have := (FiniteRankAtlas.isIso_iff_bijective _).2 h
  ⟨asIso (FiniteRankAtlas.lineMapHom σ₀.hom σ₁.hom), fun x ↦
    ⟨FiniteRankAtlas.fiberMap_lineMapHom_zero σ₀.hom σ₁.hom x,
      FiniteRankAtlas.fiberMap_lineMapHom_one σ₀.hom σ₁.hom x⟩⟩

/-- A unipotent automorphism of a bundle is homotopic to the identity through automorphisms. -/
theorem FiniteRankAtlasHomotopic.refl_of_isNilpotent_sub_one [NormedAlgebra ℝ 𝕜] {σ : A ≅ A}
    (h : IsNilpotent (End.of σ.hom - 1)) : (Iso.refl A).FiniteRankAtlasHomotopic σ := by
  refine .of_bijective_lineMapHom <| (FiniteRankAtlas.isIso_iff_bijective _).1 ?_
  -- Over `X × [0, 1]`, the straight line is `1 + t N`, where `N` is the pullback of `σ - 1`.
  let c : C(X × unitInterval, 𝕜) := ⟨fun p ↦ algebraMap ℝ 𝕜 p.2, by fun_prop⟩
  let N := FiniteRankAtlas.pullbackEnd A (ContinuousMap.fst : C(X × unitInterval, X))
    (.of σ.hom - 1)
  have hN : IsNilpotent N := h.map _
  -- Instance search does not find this inside `IsNilpotent.smul`.
  have := IsScalarTower.right (R := C(X × unitInterval, 𝕜))
    (A := End (A.pullback (ContinuousMap.fst : C(X × unitInterval, X))))
  convert (isUnit_iff_isIso _).1 (hN.smul c).isUnit_one_add using 1
  simp [FiniteRankAtlas.lineMapHom, AffineMap.lineMap_apply_module', add_comm, N, c]

/-- A unipotent matrix `M` of endomorphisms of a bundle `A` gives an automorphism of a sum of copies
of `A` that is homotopic to the identity through automorphisms. -/
theorem FiniteRankAtlasHomotopic.exists_refl_of_isNilpotent_matrix_sub_one [NormedAlgebra ℝ 𝕜]
    {J : Type*} [Fintype J] [DecidableEq J] {b : Limits.Bicone fun _ : J ↦ A} (hb : b.IsBilimit)
    {M : Matrix J J (End A)} (hM : IsNilpotent (M - 1)) :
    ∃ σ : b.pt ≅ b.pt, σ.hom = (hb.endRingEquivMatrix.symm M).asHom ∧
      (Iso.refl b.pt).FiniteRankAtlasHomotopic σ := by
  have hN : IsNilpotent (hb.endRingEquivMatrix.symm M - 1) := by
    simpa using hM.map hb.endRingEquivMatrix.symm
  have := (isUnit_iff_isIso _).1 (sub_add_cancel (hb.endRingEquivMatrix.symm M) 1 ▸
    hN.isUnit_add_one)
  exact ⟨asIso (hb.endRingEquivMatrix.symm M).asHom, rfl, .refl_of_isNilpotent_sub_one hN⟩

end CategoryTheory.Iso

open unitInterval

namespace TauCeti.FiniteRankAtlas

section Slice

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X T Z : Type*} [TopologicalSpace X]
  [TopologicalSpace T] [TopologicalSpace Z] {E F : FiniteRankAtlas 𝕜 X}

/-- Isomorphisms over `X × T` that are homotopic through isomorphisms have homotopic restrictions
to each slice `X × {t}`. -/
theorem _root_.CategoryTheory.Iso.FiniteRankAtlasHomotopic.sliceIso
    {φ ψ : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback ContinuousMap.fst}
    (h : φ.FiniteRankAtlasHomotopic ψ) (t : T) :
    (sliceIso φ t).FiniteRankAtlasHomotopic (sliceIso ψ t) := by
  obtain ⟨H, hH⟩ := h.pullback ((ContinuousMap.id X).prodMk (.const X t))
  -- Pulling back along `x ↦ (x, t)` and then along `fst` is literally pulling back along `id`, so
  -- `H` is also an isomorphism between the pullbacks of `E` and `F` to `X × [0, 1]`.
  refine ⟨H, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [sliceIso_hom, fiberMap_sliceHom]
    exact (hH x).1.trans (fiberMap_pullbackMap _ φ.hom x)
  · rw [sliceIso_hom, fiberMap_sliceHom]
    exact (hH x).2.trans (fiberMap_pullbackMap _ ψ.hom x)

/-- Let `φ` be an isomorphism over `X × T` between the pullbacks of two bundles `E` and `F` over
`X`, and let `b : Z → X`. Its pullbacks along `(b, c₀)` and `(b, c₁)`, two isomorphisms
`b* E ≅ b* F`, are homotopic through isomorphisms when the maps `c₀, c₁ : Z → T` are homotopic. -/
theorem finiteRankAtlasHomotopic_mapIso_prodMk
    (φ : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback ContinuousMap.fst)
    (b : C(Z, X)) {c₀ c₁ : C(Z, T)} (h : c₀.Homotopic c₁) :
    Iso.FiniteRankAtlasHomotopic (A := E.pullback b) (D := F.pullback b)
      ((pullbackFunctor 𝕜 (b.prodMk c₀)).mapIso φ)
      ((pullbackFunctor 𝕜 (b.prodMk c₁)).mapIso φ) := by
  obtain ⟨H⟩ := h
  let k : C(Z × unitInterval, X × T) :=
    (b.comp .fst).prodMk (H.toContinuousMap.comp ContinuousMap.prodSwap)
  -- The fibre of `E.pullback fst` over `(x, t)` is literally the fibre of `E` over `x`.
  let ρ (z : Z) (t : T) : E.Fiber (b z) →ₗ[𝕜] F.Fiber (b z) := φ.hom.fiberMap (b z, t)
  -- Since `fst ∘ k = b ∘ fst` by definition, pulling back along `fst` and then `k`, or along `b`
  -- and then `fst`, is literally pulling back along `b ∘ fst` (`pullback_comp`).
  refine ⟨(pullbackFunctor 𝕜 k).mapIso φ, fun z ↦ ⟨?_, ?_⟩⟩
  · exact (fiberMap_pullbackMap k φ.hom (z, 0)).trans <|
      (congrArg (ρ z) (H.apply_zero z)).trans (fiberMap_pullbackMap (b.prodMk c₀) φ.hom z).symm
  · exact (fiberMap_pullbackMap k φ.hom (z, 1)).trans <|
      (congrArg (ρ z) (H.apply_one z)).trans (fiberMap_pullbackMap (b.prodMk c₁) φ.hom z).symm

/-- Let `f` and `k` be automorphisms over `X × T` of the pullbacks of `E` and `F` that restrict to
the identity on the slice `X × {t}`. If `f` is homotopic to `a k b⁻¹` for isomorphisms
`a b : E ≅ F`, then it is homotopic to the conjugate `a k a⁻¹`. -/
theorem finiteRankAtlasHomotopic_conj_of_sliceIso_eq_refl
    {f : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ E.pullback ContinuousMap.fst}
    {k : F.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback ContinuousMap.fst} {t : T}
    (hf : sliceIso f t = Iso.refl _) (hk : sliceIso k t = Iso.refl _) {a b : E ≅ F}
    (h : f.FiniteRankAtlasHomotopic ((pullbackFunctor 𝕜 .fst).mapIso a ≪≫ k ≪≫
        ((pullbackFunctor 𝕜 .fst).mapIso b).symm)) :
    f.FiniteRankAtlasHomotopic ((pullbackFunctor 𝕜 .fst).mapIso a ≪≫ k ≪≫
        ((pullbackFunctor 𝕜 .fst).mapIso a).symm) := by
  -- We name the pullbacks of `a` and `b` as isomorphisms between the bundles `E.pullback fst` and
  -- `F.pullback fst`, which are the objects of `mapIso` only after unfolding `pullbackFunctor`.
  let u : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback .fst :=
    (pullbackFunctor 𝕜 .fst).mapIso a
  let w : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback .fst :=
    (pullbackFunctor 𝕜 .fst).mapIso b
  have hu : sliceIso u t = a := sliceIso_mapIso a t
  have hw : sliceIso w t = b := sliceIso_mapIso b t
  have h' : f.FiniteRankAtlasHomotopic (u ≪≫ k ≪≫ w.symm) := h
  change f.FiniteRankAtlasHomotopic (u ≪≫ k ≪≫ u.symm)
  -- Restricting the homotopy to the slice at `t` shows that `a` and `b` are homotopic.
  have hab : (Iso.refl E).FiniteRankAtlasHomotopic (a ≪≫ b.symm) := by
    simpa [hf, hk, hu, hw] using h'.sliceIso t
  have hba := hab.symm₂.pullback (ContinuousMap.fst : C(X × T, X))
  simp only [Iso.refl_symm, Functor.mapIso_refl, Iso.trans_symm, Iso.symm_symm_eq,
    Functor.mapIso_trans, Functor.mapIso_symm] at hba
  have hwu : (Iso.refl (E.pullback .fst)).FiniteRankAtlasHomotopic (w ≪≫ u.symm) := hba
  simpa using h'.hcomp hwu

end Slice

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  (A : FiniteRankAtlas 𝕜 Y) {f₀ f₁ : C(X, Y)}

variable [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜] [R1Space X] [ParacompactSpace X]

/-- On the locus where both pulled-back ranks are `n`, the pullbacks of the rank-`n` stratum core
of `A` along the two ends of a homotopy are isomorphic. -/
private theorem nonempty_stratumIso (H : f₀.Homotopy f₁) (n : ℕ) :
    Nonempty (((A.pullback f₀).stratumCore n).pullback
        (stratumPairFst (A.pullback f₀) (A.pullback f₁) n n) ≅
      ((A.pullback f₁).stratumCore n).pullback
        (stratumPairSnd (A.pullback f₀) (A.pullback f₁) n n)) := by
  have hS : IsClosed {x : X | (A.pullback f₀).rank x = n ∧ (A.pullback f₁).rank x = n} :=
    ((A.pullback f₀).rank.isLocallyConstant.isClopen_fiber n).isClosed.inter
      ((A.pullback f₁).rank.isLocallyConstant.isClopen_fiber n).isClosed
  have : ParacompactSpace (StratumPair (A.pullback f₀) (A.pullback f₁) n n) :=
    hS.isClosedEmbedding_subtypeVal.paracompactSpace
  -- The stratum cores of the two pullbacks are pullbacks of the stratum core of `A`
  -- (`stratumCore_pullback`), and a pullback of a pullback is literally the pullback along the
  -- composite (`FiniteRankBundleCore.pullback_comp`); both hold by `rfl`. On this locus, `H`
  -- runs inside the rank-`n` stratum of `Y`, so it restricts to a homotopy into that stratum.
  exact (A.stratumCore n).nonempty_pullback_iso_pullback_of_homotopic <|
    .codRestrict (A.rank.isLocallyConstant.isClopen_fiber n).pathComponent_subset
      (f₀ := (f₀.restrictPreimage _).comp (stratumPairFst (A.pullback f₀) (A.pullback f₁) n n))
      (f₁ := (f₁.restrictPreimage _).comp (stratumPairSnd (A.pullback f₀) (A.pullback f₁) n n))
      ⟨(H.compContinuousMap ⟨Subtype.val, continuous_subtypeVal⟩).cast
        (ContinuousMap.ext fun x ↦ congrArg (Subtype.val ∘ f₀.restrictPreimage {y | A.rank y = n})
          (stratumPairFst_apply (A.pullback f₀) (A.pullback f₁) n n x).symm)
        (ContinuousMap.ext fun x ↦ congrArg (Subtype.val ∘ f₁.restrictPreimage {y | A.rank y = n})
          (stratumPairSnd_apply (A.pullback f₀) (A.pullback f₁) n n x).symm)⟩

/-- The coordinate morphisms on the joint rank strata of the two pullbacks: the chosen
isomorphism on the diagonal strata, and zero on the others, which are empty. -/
private noncomputable def stratumHom (H : f₀.Homotopy f₁) (m n : ℕ) :
    StratumCoordinateHom (A.pullback f₀) (A.pullback f₁) m n :=
  if h : m = n then by subst h; exact (A.nonempty_stratumIso H m).some.hom else 0

/-- The coordinate morphisms `stratumHom` are bijective on every fibre: the joint rank strata off
the diagonal are empty, and on the diagonal they are isomorphisms. -/
private theorem bijective_fiberMap_stratumHom (H : f₀.Homotopy f₁) (m n : ℕ)
    (x : StratumPair (A.pullback f₀) (A.pullback f₁) m n) :
    Function.Bijective ((A.stratumHom H m n).fiberMap x) := by
  obtain rfl : m = n :=
    (ContinuousMap.Homotopic.apply_mem ⟨H⟩
      (A.rank.isLocallyConstant.isClopen_fiber m).pathComponent_subset
      x.property.1 : A.rank (f₁ x.val) = m).symm.trans x.property.2
  simp only [stratumHom, ↓reduceDIte]
  exact (FiniteRankBundleCore.isIso_iff_bijective _).1 inferInstance x

/-- **Homotopy invariance of variable-rank bundles.** Over a paracompact R₁ base, the pullbacks of
a variable-rank atlas along homotopic maps are isomorphic. -/
theorem nonempty_pullback_iso_pullback_of_homotopic (h : f₀.Homotopic f₁) :
    Nonempty (A.pullback f₀ ≅ A.pullback f₁) := by
  obtain ⟨H⟩ := h
  have := (isIso_iff_bijective (ofStratumCoordinateHom (A.stratumHom H))).2 fun x ↦ by
    rw [fiberMap_ofStratumCoordinateHom, ContinuousLinearMap.coe_coe]
    exact A.bijective_fiberMap_stratumHom H _ _ _
  exact ⟨asIso (ofStratumCoordinateHom (A.stratumHom H))⟩

/-- If `s ∘ p` is homotopic to the identity of the paracompact R₁ space `X`, for instance if `p` is
a homotopy equivalence with homotopy inverse `s`, then every bundle over `X` is a pullback along
`p`, up to isomorphism. -/
theorem essSurj_pullbackFunctor_of_homotopic_id {p : C(X, Y)} {s : C(Y, X)}
    (h : (s.comp p).Homotopic (.id X)) : (pullbackFunctor 𝕜 p).EssSurj where
  -- Pulling back along `s` and then `p` is literally pulling back along `s.comp p`
  -- (`pullback_comp`).
  mem_essImage A := ⟨A.pullback s, (A.nonempty_pullback_iso_pullback_of_homotopic h).map
    (· ≪≫ pullbackIdIso A)⟩

omit [R1Space X] [ParacompactSpace X] in
/-- If `T` is contractible and `X × T` is paracompact and R₁, every bundle over `X × T` is pulled
back from `X`, up to isomorphism. -/
theorem essSurj_pullbackFunctor_fst {T : Type*} [TopologicalSpace T] [ContractibleSpace T]
    [R1Space (X × T)] [ParacompactSpace (X × T)] :
    (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × T, X))).EssSurj := by
  rw [← ContinuousMap.HomotopyEquiv.prodContractible_toFun]
  exact essSurj_pullbackFunctor_of_homotopic_id
    (ContinuousMap.HomotopyEquiv.prodContractible X T).left_inv

omit [CompleteSpace 𝕜] in
/-- **Bundles over a contractible space are trivial.** Over a contractible paracompact R₁ space,
every bundle atlas is isomorphic to the trivial atlas of its rank. -/
theorem nonempty_iso_trivial_of_contractibleSpace {X : Type*} [TopologicalSpace X] [R1Space X]
    [ParacompactSpace X] [ContractibleSpace X] (A : FiniteRankAtlas 𝕜 X) :
    Nonempty (A ≅ trivial 𝕜 X A.rank) := by
  have : CompleteSpace 𝕜 := NormedAlgebra.Real.completeSpace 𝕜
  obtain ⟨x₀, h⟩ := id_nullhomotopic X
  obtain ⟨e⟩ := A.nonempty_pullback_iso_pullback_of_homotopic h
  -- The constant map factors through a point, over which every atlas is trivial, and a trivial
  -- atlas pulls back literally to a trivial atlas (`pullback_trivial`).
  let c : C(X, Unit) := .const X ()
  let a : A.pullback (.const X x₀) ≅ trivial 𝕜 X (.const X (A.rank x₀)) :=
    (pullbackFunctor 𝕜 c).mapIso (isoTrivialOfSubsingleton (A.pullback (.const Unit x₀)))
  rw [A.rank.eq_const x₀]
  exact ⟨(pullbackIdIso A).symm ≪≫ e ≪≫ a⟩

end TauCeti.FiniteRankAtlas
